//! The little of Unicorn's C API this tool needs, loaded at run time.

use std::ffi::{CString, c_char, c_int, c_void};

unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
}

pub const X0: c_int = 199;
pub const X29: c_int = 1;
pub const LR: c_int = 2;
pub const SP: c_int = 4;
pub const PC: c_int = 260;
const CPACR_EL1: c_int = 261;
const TPIDR_EL0: c_int = 262;
const Q0: c_int = 104;

const HOOK_BLOCK: c_int = 8;
const HOOK_MEM_WRITE: c_int = 2048;
const PROT_ALL: u32 = 7;

type Handle = *mut c_void;

struct Api {
    open: unsafe extern "C" fn(c_int, c_int, *mut Handle) -> c_int,
    map_ptr: unsafe extern "C" fn(Handle, u64, u64, u32, *mut c_void) -> c_int,
    reg_read: unsafe extern "C" fn(Handle, c_int, *mut c_void) -> c_int,
    reg_write: unsafe extern "C" fn(Handle, c_int, *const c_void) -> c_int,
    start: unsafe extern "C" fn(Handle, u64, u64, u64, usize) -> c_int,
    stop: unsafe extern "C" fn(Handle) -> c_int,
    hook_add: unsafe extern "C" fn(
        Handle,
        *mut usize,
        c_int,
        *const c_void,
        *mut c_void,
        u64,
        u64,
    ) -> c_int,
}

/// What the hooks see while code runs.
#[derive(Default)]
pub struct Watch {
    /// Code that runs without stopping: (start, end).
    pub allowed: Vec<(u64, u64)>,
    /// The tested method's first address: reaching it again is a call.
    pub entry: u64,
    /// Whether the next block may be `entry` (it has just been started).
    pub starting: bool,
    pub stopped_at: Option<u64>,
    pub blocks: u64,
    /// Every write: its address, size and what was there.
    pub writes: Vec<(u64, u32, [u8; 16])>,
    /// Mapped memory whose old bytes are kept: (address, bytes, size).
    pub kept: Vec<(u64, *const u8, u64)>,
}

pub struct Uc {
    api: Api,
    handle: Handle,
    pub watch: Box<(Watch, Handle, unsafe extern "C" fn(Handle) -> c_int)>,
}

pub const BLOCK_LIMIT: u64 = 30_000;

extern "C" fn on_block(uc: Handle, address: u64, _size: u32, user: *mut c_void) {
    let w = unsafe { &mut *(user as *mut (Watch, Handle, unsafe extern "C" fn(Handle) -> c_int)) };
    let watch = &mut w.0;
    watch.blocks += 1;
    let starting = std::mem::take(&mut watch.starting);
    let inside = watch
        .allowed
        .iter()
        .any(|&(s, e)| (s..e).contains(&address));
    if !inside || (address == watch.entry && !starting) || watch.blocks > BLOCK_LIMIT {
        watch.stopped_at = Some(address);
        unsafe { (w.2)(uc) };
    }
}

extern "C" fn on_write(
    _uc: Handle,
    _kind: c_int,
    address: u64,
    size: c_int,
    _value: i64,
    user: *mut c_void,
) {
    let w = unsafe { &mut *(user as *mut (Watch, Handle, unsafe extern "C" fn(Handle) -> c_int)) };
    let watch = &mut w.0;
    for &(base, bytes, length) in &watch.kept {
        if let Some(o) = address.checked_sub(base)
            && o + 16 <= length
        {
            // The hook runs before the write does.
            let mut old = [0u8; 16];
            unsafe {
                std::ptr::copy_nonoverlapping(bytes.add(o as usize), old.as_mut_ptr(), 16);
            }
            watch.writes.push((address, size as u32, old));
            return;
        }
    }
}

impl Uc {
    pub fn new() -> Result<Self, String> {
        let path = std::env::var("UNICORN_LIB")
            .map_err(|_| "set UNICORN_LIB to libunicorn (pip install unicorn ships one)")?;
        let c = CString::new(path.clone()).map_err(|e| e.to_string())?;
        let library = unsafe { dlopen(c.as_ptr(), 2) };
        if library.is_null() {
            return Err(format!("cannot load {path}"));
        }
        let find = |name: &str| -> Result<*mut c_void, String> {
            let c = CString::new(name).expect("name");
            let p = unsafe { dlsym(library, c.as_ptr()) };
            if p.is_null() {
                Err(format!("no {name} in {path}"))
            } else {
                Ok(p)
            }
        };
        let api = unsafe {
            Api {
                open: std::mem::transmute(find("uc_open")?),
                map_ptr: std::mem::transmute(find("uc_mem_map_ptr")?),
                reg_read: std::mem::transmute(find("uc_reg_read")?),
                reg_write: std::mem::transmute(find("uc_reg_write")?),
                start: std::mem::transmute(find("uc_emu_start")?),
                stop: std::mem::transmute(find("uc_emu_stop")?),
                hook_add: std::mem::transmute(find("uc_hook_add")?),
            }
        };
        let mut handle: Handle = std::ptr::null_mut();
        // UC_ARCH_ARM64, little endian.
        if unsafe { (api.open)(2, 0, &mut handle) } != 0 {
            return Err("uc_open failed".into());
        }
        let watch = Box::new((Watch::default(), handle, api.stop));
        let mut uc = Self { api, handle, watch };
        uc.set(CPACR_EL1, 3 << 20);
        let user = &mut *uc.watch as *mut _ as *mut c_void;
        for (kind, f) in [
            (HOOK_BLOCK, on_block as *const c_void),
            (HOOK_MEM_WRITE, on_write as *const c_void),
        ] {
            let mut hook = 0usize;
            // begin > end: everywhere.
            if unsafe { (uc.api.hook_add)(handle, &mut hook, kind, f, user, 1, 0) } != 0 {
                return Err("uc_hook_add failed".into());
            }
        }
        Ok(uc)
    }

    /// Maps `bytes` (page aligned, whole pages) at `address`.
    pub fn map(&mut self, address: u64, bytes: *mut u8, size: u64) -> Result<(), String> {
        let e = unsafe {
            (self.api.map_ptr)(self.handle, address, size, PROT_ALL, bytes as *mut c_void)
        };
        (e == 0)
            .then_some(())
            .ok_or_else(|| format!("map {address:#x}+{size:#x}: error {e}"))
    }

    pub fn get(&self, reg: c_int) -> u64 {
        let mut v = 0u64;
        unsafe { (self.api.reg_read)(self.handle, reg, &mut v as *mut _ as *mut c_void) };
        v
    }

    pub fn set(&mut self, reg: c_int, v: u64) {
        unsafe { (self.api.reg_write)(self.handle, reg, &v as *const _ as *const c_void) };
    }

    pub fn x(&self, n: u32) -> u64 {
        self.get(X0 + n as c_int)
    }

    pub fn set_x(&mut self, n: u32, v: u64) {
        self.set(X0 + n as c_int, v);
    }

    pub fn q(&self, n: u32) -> u128 {
        let mut v = 0u128;
        unsafe {
            (self.api.reg_read)(
                self.handle,
                Q0 + n as c_int,
                &mut v as *mut _ as *mut c_void,
            )
        };
        v
    }

    pub fn set_q(&mut self, n: u32, v: u128) {
        unsafe {
            (self.api.reg_write)(
                self.handle,
                Q0 + n as c_int,
                &v as *const _ as *const c_void,
            )
        };
    }

    pub fn set_tls(&mut self, address: u64) {
        self.set(TPIDR_EL0, address);
    }

    /// Runs from `pc` until a hook stops it: where, or Unicorn's error.
    pub fn run(&mut self, pc: u64) -> Result<u64, String> {
        self.watch.0.stopped_at = None;
        self.watch.0.starting = true;
        let e = unsafe { (self.api.start)(self.handle, pc, u64::MAX, 0, 0) };
        if e != 0 {
            return Err(format!("error {e} at {:#x}", self.get(PC)));
        }
        self.watch
            .0
            .stopped_at
            .ok_or_else(|| "stopped without a reason".to_string())
    }
}
