use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, SyncSender};
use std::thread;
use std::time::{Duration, Instant};

use crate::inspect::Result;

const GIB: u64 = 1024 * 1024 * 1024;
const MAX_WORKERS: usize = 8;
const WORKER_LIMIT: u64 = 4 * GIB;
const AGGREGATE_LIMIT: u64 = 16 * GIB;
/// How long one method may take, in seconds (30 unless a caller asks for
/// more, see [`set_method_timeout`]).
static METHOD_TIMEOUT_SECONDS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(30);

/// Lets each method take up to `seconds`. The limit is wall-clock time, so
/// whether a long method makes it depends on the machine's load: a caller
/// that must give the same output on every run asks for a generous one.
pub(crate) fn set_method_timeout(seconds: u64) {
    METHOD_TIMEOUT_SECONDS.store(seconds.max(1), std::sync::atomic::Ordering::Relaxed);
}

fn method_timeout() -> Duration {
    // FATHOM_PSEUDOCODE_SECONDS: to see how long the slow ones take.
    if let Some(seconds) = std::env::var("FATHOM_PSEUDOCODE_SECONDS")
        .ok()
        .and_then(|seconds| seconds.parse().ok())
    {
        return Duration::from_secs(seconds);
    }
    Duration::from_secs(METHOD_TIMEOUT_SECONDS.load(std::sync::atomic::Ordering::Relaxed))
}

fn method_limit_message() -> String {
    format!(
        "decompile worker exceeded the {}-second method limit",
        method_timeout().as_secs()
    )
}
const STARTUP_TIMEOUT: Duration = Duration::from_secs(60);
const CHECK_PERIOD: Duration = Duration::from_millis(100);
const OUTPUT_WINDOW: usize = 512;
const OUTPUT_WATERMARK: usize = 64 * 1024 * 1024;
const MAX_ROW_BYTES: usize = 4 * 1024 * 1024;
pub(crate) const RECYCLE_AFTER_ROW: u8 = b'!';

enum State {
    Starting(Instant),
    Idle,
    Running { ordinal: usize, started: Instant },
}

type Response = std::result::Result<Vec<u8>, String>;
type Message = (usize, Instant, Response);

struct Worker {
    child: Child,
    input: ChildStdin,
    state: State,
}

impl Worker {
    fn spawn(
        binary: &Path,
        map: &Path,
        metadata: Option<&Path>,
        precomputed: Option<&Path>,
        id: usize,
        sender: SyncSender<Message>,
    ) -> Result<Self> {
        let mut command = Command::new(std::env::current_exe()?);
        command.arg("--decompile-worker").arg(binary).arg(map);
        if let Some(metadata) = metadata {
            command.arg("--il2cpp-metadata").arg(metadata);
        }
        if let Some(precomputed) = precomputed {
            command.arg("--precomputed").arg(precomputed);
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let input = child.stdin.take().expect("piped worker stdin");
        let output = child.stdout.take().expect("piped worker stdout");
        let worker = Self {
            child,
            input,
            state: State::Starting(Instant::now()),
        };
        thread::Builder::new()
            .name("decompile-worker-output".into())
            .spawn(move || {
                let mut reader = BufReader::new(output);
                loop {
                    let response = read_response(&mut reader);
                    let failed = response.is_err();
                    if sender.send((id, Instant::now(), response)).is_err() || failed {
                        break;
                    }
                }
            })?;
        Ok(worker)
    }

    fn dispatch(&mut self, ordinal: usize) -> std::io::Result<()> {
        self.state = State::Running {
            ordinal,
            started: Instant::now(),
        };
        writeln!(self.input, "{ordinal}")
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        // Also runs on interrupted writes and startup/protocol failures.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Ends this worker when the process that started it goes away without
/// [`Worker`]'s `Drop` (killed, say). Reading a request notices that, but a
/// worker deep in a long method would go on for minutes with nobody to
/// read its answer.
pub(crate) fn exit_with_parent() -> Result<()> {
    #[cfg(unix)]
    {
        let parent = std::os::unix::process::parent_id();
        thread::Builder::new()
            .name("decompile-worker-parent".into())
            .spawn(move || {
                while std::os::unix::process::parent_id() == parent {
                    thread::sleep(Duration::from_millis(500));
                }
                std::process::exit(1);
            })?;
    }
    Ok(())
}

fn read_response(reader: &mut impl BufRead) -> Response {
    let mut row = Vec::new();
    match reader
        .take((MAX_ROW_BYTES + 1) as u64)
        .read_until(b'\n', &mut row)
    {
        Ok(0) => Err("decompile worker closed its output".into()),
        Ok(_) if row.len() > MAX_ROW_BYTES => Err("decompile worker response exceeds 4 MiB".into()),
        Ok(_) if !row.ends_with(b"\n") => {
            Err("decompile worker returned an incomplete response".into())
        }
        Ok(_) => Ok(row),
        Err(error) => Err(format!("could not read decompile worker output: {error}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keeps_later_rows_until_a_missing_method_is_reported() {
        let mut output = OrderedOutput {
            pending: BTreeMap::new(),
            bytes: 0,
            next: 0,
        };
        let mut written = Vec::new();
        output.add(2, b"two\n".to_vec(), &mut written).unwrap();
        output.add(0, b"zero\n".to_vec(), &mut written).unwrap();
        assert_eq!(written, b"zero\n");
        assert_eq!(output.bytes, 4);

        output
            .add(1, b"one failed\n".to_vec(), &mut written)
            .unwrap();
        assert_eq!(written, b"zero\none failed\ntwo\n");
        assert_eq!(output.bytes, 0);
        assert!(output.add(1, b"again\n".to_vec(), &mut written).is_err());
    }

    #[test]
    fn rejects_a_worker_exit_mid_record() {
        assert_eq!(read_response(&mut &b"READY\n"[..]).unwrap(), b"READY\n");
        assert!(read_response(&mut &b"{\"code\":"[..]).is_err());
    }
}

struct OrderedOutput {
    pending: BTreeMap<usize, Vec<u8>>,
    bytes: usize,
    next: usize,
}

impl OrderedOutput {
    fn add(&mut self, ordinal: usize, row: Vec<u8>, out: &mut impl Write) -> Result<()> {
        if ordinal < self.next || self.pending.contains_key(&ordinal) {
            return Err("decompile worker returned a duplicate result".into());
        }
        self.bytes += row.len();
        self.pending.insert(ordinal, row);
        while let Some(row) = self.pending.remove(&self.next) {
            out.write_all(&row)?;
            self.bytes -= row.len();
            self.next += 1;
        }
        Ok(())
    }
}

fn retire(
    workers: &mut BTreeMap<usize, Worker>,
    id: usize,
    reason: &str,
    ordered: &mut OrderedOutput,
    failure: &impl Fn(usize, &str) -> Result<Vec<u8>>,
    out: &mut impl Write,
) -> Result<()> {
    let Some(mut worker) = workers.remove(&id) else {
        // The reader can send a final response after supervision reaped the process.
        return Ok(());
    };
    let status = worker.child.try_wait().ok().flatten();
    let message = match status {
        Some(status) => format!("{reason} ({status})"),
        None => reason.to_owned(),
    };
    let ordinal = match worker.state {
        State::Starting(_) => {
            return Err(format!("could not initialize a decompile worker: {message}").into());
        }
        State::Idle => return Ok(()),
        State::Running { ordinal, .. } => ordinal,
    };
    drop(worker);
    ordered.add(ordinal, failure(ordinal, &message)?, out)
}

pub(crate) fn run(
    binary: &Path,
    map: &Path,
    metadata: Option<&Path>,
    precomputed: Option<&Path>,
    count: usize,
    file_size: usize,
    out: &mut impl Write,
    failure: impl Fn(usize, &str) -> Result<Vec<u8>>,
) -> Result<()> {
    let _signals = cancellation::Handlers::install()?;
    let memory_observable = memory::footprint(std::process::id()).is_some();
    let total_budget = (memory::host_bytes().unwrap_or(8 * GIB) / 3 * 2).min(AGGREGATE_LIMIT);
    let typical_worker = 512 * 1024 * 1024 + file_size as u64 * 4;
    let capacity = thread::available_parallelism()
        .map_or(1, std::num::NonZeroUsize::get)
        .min(MAX_WORKERS)
        .min((total_budget / typical_worker).max(1) as usize)
        .min(if memory_observable { MAX_WORKERS } else { 1 });
    let worker_budget = WORKER_LIMIT.min(total_budget);
    let (sender, receiver) = mpsc::sync_channel(capacity * 2);
    let mut workers = BTreeMap::new();
    let mut ordered = OrderedOutput {
        pending: BTreeMap::new(),
        bytes: 0,
        next: 0,
    };
    let mut next_id = 0;
    let mut next_job = 0;
    let mut check_at = Instant::now();
    let mut capacity = capacity;

    while ordered.next < count {
        if cancellation::requested() {
            return Err("decompile interrupted".into());
        }
        // Limit bootstrapping to workers with a possible assignment.
        let ready = workers
            .values()
            .filter(|worker: &&Worker| !matches!(worker.state, State::Running { .. }))
            .count();
        let to_spawn = capacity
            .saturating_sub(workers.len())
            .min(count.saturating_sub(next_job + ready));
        for _ in 0..to_spawn {
            let worker =
                Worker::spawn(binary, map, metadata, precomputed, next_id, sender.clone())?;
            workers.insert(next_id, worker);
            next_id += 1;
        }

        let mut broken_writes = Vec::new();
        for (&id, worker) in &mut workers {
            if next_job >= count
                || next_job - ordered.next >= OUTPUT_WINDOW
                || ordered.bytes >= OUTPUT_WATERMARK
            {
                break;
            }
            if matches!(worker.state, State::Idle) {
                if let Err(error) = worker.dispatch(next_job) {
                    broken_writes.push((id, error));
                }
                next_job += 1;
            }
        }
        for (id, error) in broken_writes {
            retire(
                &mut workers,
                id,
                &format!("could not send method to decompile worker: {error}"),
                &mut ordered,
                &failure,
                out,
            )?;
        }

        if ordered.next == count {
            break;
        }
        let message = receiver.recv_timeout(check_at.saturating_duration_since(Instant::now()));
        if let Ok((id, arrived, response)) = message
            && let Some(worker) = workers.get_mut(&id)
        {
            match (&worker.state, response) {
                (State::Starting(_), Ok(row)) if row == b"READY\n" => {
                    worker.state = State::Idle;
                }
                (State::Running { ordinal, started }, Ok(mut row)) => {
                    let ordinal = *ordinal;
                    let overdue = arrived.saturating_duration_since(*started) >= method_timeout();
                    let requested_recycle = row.first() == Some(&RECYCLE_AFTER_ROW);
                    if requested_recycle {
                        row.remove(0);
                    }
                    let needs_recycle = memory::footprint(worker.child.id())
                        .is_some_and(|bytes| bytes >= worker_budget / 4 * 3);
                    if overdue || requested_recycle || needs_recycle {
                        // A successful large method can leave allocator arenas resident.
                        // Recycle while idle so the next method gets a fresh budget.
                        workers.remove(&id);
                    } else {
                        worker.state = State::Idle;
                    }
                    let row = if overdue {
                        failure(ordinal, &method_limit_message())?
                    } else {
                        row
                    };
                    ordered.add(ordinal, row, out)?;
                }
                (_, response) => {
                    let reason = response
                        .err()
                        .unwrap_or_else(|| "unexpected decompile worker response".into());
                    retire(&mut workers, id, &reason, &mut ordered, &failure, out)?;
                }
            }
        }

        let now = Instant::now();
        if now >= check_at {
            check_at = now + CHECK_PERIOD;
            let mut footprints = Vec::with_capacity(workers.len());
            let mut exceeded = Vec::new();
            for (&id, worker) in &workers {
                let footprint = memory::footprint(worker.child.id()).unwrap_or(0);
                if footprint > worker_budget {
                    exceeded.push((
                        id,
                        format!("decompile worker exceeded its memory budget ({footprint} bytes)"),
                    ));
                } else if matches!(worker.state, State::Running { started, .. } if now.duration_since(started) >= method_timeout())
                {
                    exceeded.push((id, method_limit_message()));
                } else if matches!(worker.state, State::Starting(started) if now.duration_since(started) >= STARTUP_TIMEOUT)
                {
                    exceeded.push((
                        id,
                        "decompile worker exceeded the 60-second startup limit".into(),
                    ));
                } else {
                    let idle = matches!(worker.state, State::Idle);
                    footprints.push((idle, footprint, id));
                }
            }
            let mut total: u64 = footprints.iter().map(|(_, bytes, _)| bytes).sum();
            if total > total_budget {
                // Retire idle children first. If all are working, reclaim the heaviest.
                footprints.sort_unstable_by(|a, b| b.cmp(a));
                for (_, bytes, id) in footprints {
                    if total <= total_budget {
                        break;
                    }
                    total = total.saturating_sub(bytes);
                    capacity = capacity.saturating_sub(1).max(1);
                    exceeded.push((id, format!("decompile pool exceeded its aggregate memory budget ({total_budget} bytes)")));
                }
            }
            for (id, reason) in exceeded {
                retire(&mut workers, id, &reason, &mut ordered, &failure, out)?;
            }
        }
    }
    Ok(())
}

#[cfg(target_os = "macos")]
mod memory {
    use std::ffi::{c_char, c_int, c_void};

    #[repr(C)]
    struct ResourceUsageV2 {
        uuid: [u8; 16],
        preceding_fields: [u64; 7],
        physical_footprint: u64,
        trailing_fields: [u64; 10],
    }

    #[link(name = "proc")]
    unsafe extern "C" {
        fn proc_pid_rusage(pid: c_int, flavor: c_int, out: *mut ResourceUsageV2) -> c_int;
    }

    unsafe extern "C" {
        fn sysctlbyname(
            name: *const c_char,
            out: *mut c_void,
            len: *mut usize,
            input: *mut c_void,
            input_len: usize,
        ) -> c_int;
    }

    pub fn footprint(pid: u32) -> Option<u64> {
        let mut usage = ResourceUsageV2 {
            uuid: [0; 16],
            preceding_fields: [0; 7],
            physical_footprint: 0,
            trailing_fields: [0; 10],
        };
        // SAFETY: the buffer has the Darwin V2 layout requested by flavor 2.
        (unsafe { proc_pid_rusage(pid.try_into().ok()?, 2, &mut usage) } == 0)
            .then_some(usage.physical_footprint)
    }

    pub fn host_bytes() -> Option<u64> {
        let mut value = 0u64;
        let mut size = size_of::<u64>();
        // SAFETY: hw.memsize returns a u64 and the input and output live for the call.
        let status = unsafe {
            sysctlbyname(
                c"hw.memsize".as_ptr(),
                (&mut value as *mut u64).cast(),
                &mut size,
                std::ptr::null_mut(),
                0,
            )
        };
        (status == 0 && size == size_of::<u64>() && value > 0).then_some(value)
    }
}

#[cfg(target_os = "linux")]
mod memory {
    fn kib_field(contents: &str, name: &str) -> Option<u64> {
        contents
            .lines()
            .find_map(|line| line.strip_prefix(name))?
            .split_ascii_whitespace()
            .next()?
            .parse::<u64>()
            .ok()?
            .checked_mul(1024)
    }

    pub fn footprint(pid: u32) -> Option<u64> {
        let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
        kib_field(&status, "VmRSS:")?.checked_add(kib_field(&status, "VmSwap:").unwrap_or(0))
    }

    pub fn host_bytes() -> Option<u64> {
        let info = std::fs::read_to_string("/proc/meminfo").ok()?;
        kib_field(&info, "MemTotal:")
    }
}

#[cfg(target_os = "windows")]
mod memory {
    use std::ffi::c_void;

    const PROCESS_QUERY_LIMITED_INFORMATION: u32 = 0x1000;

    #[repr(C)]
    struct MemoryStatusEx {
        dw_length: u32,
        dw_memory_load: u32,
        ull_total_phys: u64,
        ull_avail_phys: u64,
        ull_total_page_file: u64,
        ull_avail_page_file: u64,
        ull_total_virtual: u64,
        ull_avail_virtual: u64,
        ull_avail_extended_virtual: u64,
    }

    #[repr(C)]
    struct ProcessMemoryCounters {
        cb: u32,
        page_fault_count: u32,
        peak_working_set_size: usize,
        working_set_size: usize,
        quota_peak_paged_pool_usage: usize,
        quota_paged_pool_usage: usize,
        quota_peak_non_paged_pool_usage: usize,
        quota_non_paged_pool_usage: usize,
        pagefile_usage: usize,
        peak_pagefile_usage: usize,
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GlobalMemoryStatusEx(buffer: *mut MemoryStatusEx) -> i32;
        fn OpenProcess(desired_access: u32, inherit_handle: i32, process_id: u32) -> *mut c_void;
        fn CloseHandle(handle: *mut c_void) -> i32;
        fn K32GetProcessMemoryInfo(
            process: *mut c_void,
            counters: *mut ProcessMemoryCounters,
            cb: u32,
        ) -> i32;
    }

    pub fn footprint(pid: u32) -> Option<u64> {
        // SAFETY: OpenProcess returns null on failure and we always close a non-null handle.
        let handle = unsafe { OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid) };
        if handle.is_null() {
            return None;
        }
        let mut counters = ProcessMemoryCounters {
            cb: size_of::<ProcessMemoryCounters>() as u32,
            page_fault_count: 0,
            peak_working_set_size: 0,
            working_set_size: 0,
            quota_peak_paged_pool_usage: 0,
            quota_paged_pool_usage: 0,
            quota_peak_non_paged_pool_usage: 0,
            quota_non_paged_pool_usage: 0,
            pagefile_usage: 0,
            peak_pagefile_usage: 0,
        };
        // SAFETY: counters is valid for ProcessMemoryCounters and handle is open.
        let ok = unsafe { K32GetProcessMemoryInfo(handle, &mut counters, counters.cb) };
        unsafe { CloseHandle(handle) };
        (ok != 0).then_some(counters.working_set_size.max(counters.pagefile_usage) as u64)
    }

    pub fn host_bytes() -> Option<u64> {
        let mut status = MemoryStatusEx {
            dw_length: size_of::<MemoryStatusEx>() as u32,
            dw_memory_load: 0,
            ull_total_phys: 0,
            ull_avail_phys: 0,
            ull_total_page_file: 0,
            ull_avail_page_file: 0,
            ull_total_virtual: 0,
            ull_avail_virtual: 0,
            ull_avail_extended_virtual: 0,
        };
        // SAFETY: dw_length is set to size_of::<MemoryStatusEx>() as required by Win32.
        let ok = unsafe { GlobalMemoryStatusEx(&mut status) };
        (ok != 0 && status.ull_total_phys > 0).then_some(status.ull_total_phys)
    }
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
mod memory {
    pub fn footprint(_: u32) -> Option<u64> {
        None
    }

    pub fn host_bytes() -> Option<u64> {
        None
    }
}

#[cfg(unix)]
mod cancellation {
    use std::ffi::c_int;
    use std::sync::atomic::{AtomicBool, Ordering};

    const SIGINT: c_int = 2;
    const SIGTERM: c_int = 15;
    const SIG_ERR: usize = usize::MAX;
    static CANCELLED: AtomicBool = AtomicBool::new(false);

    unsafe extern "C" {
        // Handler values can be the platform's distinguished SIG_DFL or SIG_IGN.
        fn signal(signum: c_int, handler: usize) -> usize;
    }

    extern "C" fn mark(_: c_int) {
        CANCELLED.store(true, Ordering::Relaxed);
    }

    pub fn requested() -> bool {
        CANCELLED.load(Ordering::Relaxed)
    }

    pub struct Handlers {
        interrupt: usize,
        terminate: usize,
    }

    impl Handlers {
        pub fn install() -> std::io::Result<Self> {
            CANCELLED.store(false, Ordering::Relaxed);
            // SAFETY: mark has the POSIX signal callback ABI and only sets an atomic flag.
            let interrupt = unsafe { signal(SIGINT, mark as *const () as usize) };
            if interrupt == SIG_ERR {
                return Err(std::io::Error::last_os_error());
            }
            let terminate = unsafe { signal(SIGTERM, mark as *const () as usize) };
            if terminate == SIG_ERR {
                let error = std::io::Error::last_os_error();
                unsafe { signal(SIGINT, interrupt) };
                return Err(error);
            }
            Ok(Self {
                interrupt,
                terminate,
            })
        }
    }

    impl Drop for Handlers {
        fn drop(&mut self) {
            // SAFETY: both values came from signal calls for these same signals.
            unsafe {
                signal(SIGTERM, self.terminate);
                signal(SIGINT, self.interrupt);
            }
        }
    }
}

#[cfg(target_os = "windows")]
mod cancellation {
    use std::sync::atomic::{AtomicBool, Ordering};

    type HandlerRoutine = unsafe extern "system" fn(u32) -> i32;

    static CANCELLED: AtomicBool = AtomicBool::new(false);

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn SetConsoleCtrlHandler(handler: Option<HandlerRoutine>, add: i32) -> i32;
    }

    unsafe extern "system" fn mark(ctrl_type: u32) -> i32 {
        match ctrl_type {
            0 | 1 | 2 | 6 => {
                CANCELLED.store(true, Ordering::Relaxed);
                1
            }
            _ => 0,
        }
    }

    pub fn requested() -> bool {
        CANCELLED.load(Ordering::Relaxed)
    }

    pub struct Handlers;

    impl Handlers {
        pub fn install() -> std::io::Result<Self> {
            CANCELLED.store(false, Ordering::Relaxed);
            // SAFETY: mark matches the Win32 HandlerRoutine ABI and only stores an atomic bool.
            if unsafe { SetConsoleCtrlHandler(Some(mark), 1) } == 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(Self)
        }
    }

    impl Drop for Handlers {
        fn drop(&mut self) {
            // SAFETY: unregisters the exact handler registered in install().
            unsafe {
                SetConsoleCtrlHandler(Some(mark), 0);
            }
        }
    }
}

#[cfg(not(any(unix, target_os = "windows")))]
mod cancellation {
    pub fn requested() -> bool {
        false
    }

    pub struct Handlers;

    impl Handlers {
        pub fn install() -> std::io::Result<Self> {
            Ok(Self)
        }
    }
}
