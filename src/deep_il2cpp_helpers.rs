use std::collections::{BTreeMap, BTreeSet};

use object::{Object, ObjectSection, SectionFlags};

use crate::deep_flow::direct_branch_target;
use crate::deep_il2cpp_dispatch::{is_metadata_initializer, is_metadata_usage_thunk, slow_path};

const MAX_THUNK_HOPS: usize = 2;

/// Recognize stock Unity/IL2CPP ARM64 runtime helpers strictly from verified
/// machine-code patterns, PLT references, and read-only exception strings.
pub(crate) fn recognize_helpers(
    file: &object::File<'_>,
    candidates: impl IntoIterator<Item = u64>,
    plt_stubs: &BTreeMap<u64, String>,
) -> BTreeMap<u64, &'static str> {
    if file.architecture() != object::Architecture::Aarch64 {
        return BTreeMap::new();
    }
    let unique: BTreeSet<u64> = candidates.into_iter().collect();
    let mut helpers = BTreeMap::new();
    for address in unique {
        if plt_stubs.contains_key(&address) {
            continue;
        }
        if let Some(name) = identify(file, address, plt_stubs) {
            helpers.insert(address, name);
        }
    }
    helpers
}

/// The names of the runtime helpers among `candidates` that the C# lifter
/// recognizes, or none when it cannot read the build.
pub(crate) fn lifter_helpers(
    library: &[u8],
    metadata: &[u8],
    candidates: impl IntoIterator<Item = u64>,
) -> BTreeMap<u64, String> {
    use fathom_il2cpp::{image::Image, lift::runtime::Runtime, metadata::Metadata};
    let Ok(image) = Image::parse(library) else {
        return BTreeMap::new();
    };
    let Ok(metadata) = Metadata::parse(metadata) else {
        return BTreeMap::new();
    };
    let Ok(registration) = fathom_il2cpp::registration::Registration::find(&image, &metadata)
    else {
        return BTreeMap::new();
    };
    let runtime = Runtime::new(&image, &metadata, &registration);
    candidates
        .into_iter()
        .filter_map(|address| Some((address, lifter_helper_name(runtime.helper(address)?)?)))
        .collect()
}

fn lifter_helper_name(helper: fathom_il2cpp::lift::runtime::Helper) -> Option<String> {
    use fathom_il2cpp::lift::runtime::Helper;
    let name = match helper {
        Helper::ObjectNew => "object_new",
        Helper::Box => "box",
        Helper::Unbox => "unbox",
        Helper::NewArray => "array_new",
        Helper::ClassInit | Helper::ClassInitReturn => "runtime_class_init",
        Helper::Raise => "raise_exception",
        Helper::WriteBarrier => "write_barrier",
        Helper::IsInst => "is_inst",
        Helper::MetadataInit => "initialize_runtime_metadata",
        Helper::MetadataInitInline => "initialize_runtime_metadata_inline",
        Helper::MethodRgctxInit => "initialize_method_rgctx",
        Helper::GetGenericVirtualMethod => "get_generic_virtual_method",
        Helper::InterfaceInvokeSlowPath => "get_interface_method",
        Helper::NullCheck => "null_check",
        Helper::MemoryBarrier => "memory_barrier",
        Helper::CompareExchange64 => "atomic_compare_exchange_pointer",
        Helper::IsAssignableFrom => "class_is_assignable_from",
        Helper::ArrayElementTypeCheck => "array_element_type_check",
        Helper::ArraySetAt => "array_set_at",
        Helper::RaiseNamed(exception) => {
            // NullReferenceException -> raise_null_reference_exception
            let mut name = "il2cpp_codegen_raise".to_owned();
            for c in exception.chars() {
                if c.is_ascii_uppercase() {
                    name.push('_');
                }
                name.push(c.to_ascii_lowercase());
            }
            return Some(name);
        }
        // Imports, which the stub table names.
        _ => return None,
    };
    Some(format!("il2cpp_codegen_{name}"))
}

fn identify(
    file: &object::File<'_>,
    address: u64,
    plt_stubs: &BTreeMap<u64, String>,
) -> Option<&'static str> {
    if is_metadata_initializer(file, address) {
        return Some("il2cpp_codegen_initialize_runtime_metadata");
    }
    if slow_path(file, address) {
        return Some("il2cpp_codegen_get_interface_method");
    }
    if let Some(first) = executable_word(file, address)
        && first & 0xfc00_0000 == 0x1400_0000
        && let Some(target) = direct_branch_target(first, address)
        && is_metadata_usage_thunk(file, target)
    {
        return Some("il2cpp_codegen_initialize_runtime_metadata_inline");
    }
    if let Some(name) = identify_raise_helper(file, address, plt_stubs) {
        return Some(name);
    }

    let target = unwrap_thunks(file, address);
    if is_write_barrier(file, target) {
        return Some("il2cpp_codegen_write_barrier");
    }
    if is_runtime_class_init(file, target) {
        return Some("il2cpp_codegen_runtime_class_init");
    }
    if is_object_new(file, target) {
        return Some("il2cpp_codegen_object_new");
    }
    if is_is_inst(file, target) {
        return Some("il2cpp_codegen_is_inst");
    }
    if is_box(file, target) {
        return Some("il2cpp_codegen_box");
    }
    None
}

fn unwrap_thunks(file: &object::File<'_>, mut address: u64) -> u64 {
    for _ in 0..MAX_THUNK_HOPS {
        let Some(word) = executable_word(file, address) else {
            break;
        };
        if word & 0xfc00_0000 != 0x1400_0000 {
            break;
        }
        let Some(next) = direct_branch_target(word, address) else {
            break;
        };
        if next == address {
            break;
        }
        address = next;
    }
    address
}

fn identify_raise_helper(
    file: &object::File<'_>,
    address: u64,
    plt_stubs: &BTreeMap<u64, String>,
) -> Option<&'static str> {
    let words = executable_words(file, address, 2)?;
    // Stock raise wrapper: str x30, [sp, #-0x10]! ; bl <impl>
    if words[0] != 0xf81f_0ffe || words[1] & 0xfc00_0000 != 0x9400_0000 {
        return None;
    }
    let impl_addr = direct_branch_target(words[1], address + 4)?;
    if is_cxa_throw_wrapper(file, impl_addr, plt_stubs) {
        return Some("il2cpp_codegen_raise_exception");
    }
    let mut visited = BTreeSet::new();
    match find_exception_name(file, impl_addr, 0, &mut visited).as_deref() {
        Some("NullReferenceException") => Some("il2cpp_codegen_raise_null_reference_exception"),
        Some("IndexOutOfRangeException") => {
            Some("il2cpp_codegen_raise_index_out_of_range_exception")
        }
        Some("InvalidCastException") => Some("il2cpp_codegen_raise_invalid_cast_exception"),
        Some("DivideByZeroException") => Some("il2cpp_codegen_raise_divide_by_zero_exception"),
        Some("OverflowException") => Some("il2cpp_codegen_raise_overflow_exception"),
        _ => None,
    }
}

fn is_cxa_throw_wrapper(
    file: &object::File<'_>,
    address: u64,
    plt_stubs: &BTreeMap<u64, String>,
) -> bool {
    let Some(words) = executable_words(file, address, 9) else {
        return false;
    };
    // stp x30, x19, [sp, #-0x10]!; mov x19, x0; mov w0, #8; bl __cxa_allocate_exception@plt;
    // adrp x1, ...; add x1, x1, ...; mov x2, xzr; str x19, [x0]; bl __cxa_throw@plt
    words[0] == 0xa9bf_4ffe
        && words[1] == 0xaa00_03f3
        && words[2] == 0x5280_0100
        && words[3] & 0xfc00_0000 == 0x9400_0000
        && direct_branch_target(words[3], address + 12)
            .and_then(|t| plt_stubs.get(&t))
            .is_some_and(|name| name == "__cxa_allocate_exception@plt")
        && words[6] == 0xaa1f_03e2
        && words[7] == 0xf900_0013
        && words[8] & 0xfc00_0000 == 0x9400_0000
        && direct_branch_target(words[8], address + 32)
            .and_then(|t| plt_stubs.get(&t))
            .is_some_and(|name| name == "__cxa_throw@plt")
}

/// Follow a small straight-line call chain inside an exception factory looking
/// for `adrp x1 / add x1 -> "System"` and `adrp x2 / add x2 -> "<ExceptionName>"`.
fn find_exception_name(
    file: &object::File<'_>,
    address: u64,
    depth: usize,
    visited: &mut BTreeSet<u64>,
) -> Option<String> {
    if depth > 3 || !visited.insert(address) {
        return None;
    }
    let words = executable_words(file, address, 16)?;
    let mut adrp_pages: [Option<u64>; 32] = [None; 32];
    let mut x1_str: Option<String> = None;
    let mut x2_str: Option<String> = None;
    let mut callees = Vec::new();
    for (index, &word) in words.iter().enumerate() {
        let pc = address + index as u64 * 4;
        if word & 0x9f00_0000 == 0x9000_0000 {
            let rd = (word & 31) as usize;
            let imm = i64::from(((word >> 5) & 0x7ffff) << 2 | ((word >> 29) & 3));
            let pages = (imm << 43) >> 43;
            adrp_pages[rd] = (pc & !0xfff).checked_add_signed(pages * 4096);
        } else if word & 0xffc0_0000 == 0x9100_0000 {
            let rd = (word & 31) as usize;
            let rn = ((word >> 5) & 31) as usize;
            let imm = u64::from((word >> 10) & 0xfff);
            if let Some(base) = adrp_pages[rn]
                && let Some(ptr) = base.checked_add(imm)
                && let Some(text) = read_rodata_cstr(file, ptr)
            {
                if rd == 1 {
                    x1_str = Some(text);
                } else if rd == 2 {
                    x2_str = Some(text);
                }
            }
        } else if word & 0xfc00_0000 == 0x9400_0000 {
            if let Some(target) = direct_branch_target(word, pc) {
                callees.push(target);
            }
        } else if word & 0xfc00_0000 == 0x1400_0000 {
            if let Some(target) = direct_branch_target(word, pc) {
                callees.push(target);
            }
            break;
        } else if word & 0xffff_fc1f == 0xd65f_0000 {
            break;
        }
    }
    if x1_str.as_deref() == Some("System")
        && let Some(name) = x2_str
        && name.ends_with("Exception")
    {
        return Some(name);
    }
    for callee in callees {
        if let Some(name) = find_exception_name(file, callee, depth + 1, visited) {
            return Some(name);
        }
    }
    None
}

/// BoehmGC incremental card-table write barrier (`GC_write_barrier` / `il2cpp_codegen_write_barrier`).
fn is_write_barrier(file: &object::File<'_>, address: u64) -> bool {
    let Some(w) = executable_words(file, address, 16) else {
        return false;
    };
    w[0] & 0x9f00_001f == 0x9000_0008 // adrp x8, ...
        && w[1] & 0xffc0_03ff == 0xb940_0108 // ldr w8, [x8, #imm]
        && w[2] == 0x3400_01a8 // cbz w8, +0x34 (ret)
        && w[3] == 0xf81f_0ffe // str x30, [sp, #-0x10]!
        && w[4] == 0xd352_8009 // ubfx x9, x0, #18, #15
        && w[5] & 0x9f00_001f == 0x9000_000a // adrp x10, ...
        && w[6] & 0xffc0_03ff == 0x9100_014a // add x10, x10, #imm
        && w[7] == 0xd34c_fc08 // lsr x8, x0, #12
        && w[8] == 0x5280_002b // mov w11, #1
        && w[9] == 0x8b09_0d49 // add x9, x10, x9, lsl #3
        && w[10] == 0x9ac8_2160 // lsl x0, x11, x8
        && w[11] & 0xff80_03ff == 0x9100_0128 // add x8, x9, #imm
        && w[12] & 0xffc0_03ff == 0x9100_0101 // add x1, x8, #imm
        && w[13] & 0xfc00_0000 == 0x9400_0000 // bl atomic_or
        && w[14] == 0xf841_07fe // ldr x30, [sp], #0x10
        && w[15] == 0xd65f_03c0 // ret
}

fn is_runtime_class_init(file: &object::File<'_>, address: u64) -> bool {
    const PROFILE: [u32; 12] = [
        0xd101_c3ff,
        0xa904_5ffe,
        0xa905_57f6,
        0xa906_4ff4,
        0xb940_e408,
        0x3400_00c8,
        0xa946_4ff4,
        0xa945_57f6,
        0xa944_5ffe,
        0x9101_c3ff,
        0xd65f_03c0,
        0xaa00_03f3,
    ];
    executable_words(file, address, PROFILE.len()).is_some_and(|w| w == PROFILE)
}

fn is_object_new(file: &object::File<'_>, address: u64) -> bool {
    const PROFILE: [u32; 16] = [
        0xa9be_57fe,
        0xa901_4ff4,
        0xaa00_03f3,
        0x9400_0000, // bl init
        0xf940_3268,
        0xb400_00a8,
        0x9104_d668,
        0x7940_0108,
        0x3618_0048,
        0xf940_2273,
        0x9104_d675,
        0x7940_02a8,
        0x3728_00a8,
        0xaa13_03e0,
        0x9400_0000, // bl slow alloc
        0xaa00_03f4,
    ];
    executable_words(file, address, PROFILE.len()).is_some_and(|w| {
        w.iter().zip(PROFILE).all(|(&word, expected)| {
            if expected == 0x9400_0000 {
                word & 0xfc00_0000 == 0x9400_0000
            } else {
                word == expected
            }
        })
    })
}

fn is_is_inst(file: &object::File<'_>, address: u64) -> bool {
    const PROFILE: [u32; 12] = [
        0xd100_c3ff,
        0xa901_57fe,
        0xa902_4ff4,
        0xaa00_03f3,
        0xb400_06c0,
        0xf940_0275,
        0xaa01_03f4,
        0xaa01_03e0,
        0xaa15_03e1,
        0x9400_0000, // bl IsAssignableFrom
        0x3700_0600,
        0x9104_d6a8,
    ];
    executable_words(file, address, PROFILE.len()).is_some_and(|w| {
        w.iter().zip(PROFILE).all(|(&word, expected)| {
            if expected == 0x9400_0000 {
                word & 0xfc00_0000 == 0x9400_0000
            } else {
                word == expected
            }
        })
    })
}

fn is_box(file: &object::File<'_>, address: u64) -> bool {
    const PROFILE: [u32; 12] = [
        0xa9bd_5ffe,
        0xa901_57f6,
        0xa902_4ff4,
        0xb940_2808,
        0xaa01_03f3,
        0x37f8_0068,
        0xf940_0274,
        0x1400_0020,
        0xf940_3008,
        0xaa00_03f5,
        0xb400_0088,
        0x9104_d6a8,
    ];
    executable_words(file, address, PROFILE.len()).is_some_and(|w| w == PROFILE)
}

fn executable_word(file: &object::File<'_>, address: u64) -> Option<u32> {
    Some(executable_words(file, address, 1)?[0])
}

fn executable_words(file: &object::File<'_>, address: u64, count: usize) -> Option<Vec<u32>> {
    if !address.is_multiple_of(4) {
        return None;
    }
    for section in file.sections() {
        if !crate::inspect::is_executable(section.flags()) {
            continue;
        }
        if let Ok(Some(bytes)) = section.data_range(address, (count * 4) as u64)
            && bytes.len() == count * 4
        {
            return Some(
                bytes
                    .chunks_exact(4)
                    .map(|chunk| u32::from_le_bytes(chunk.try_into().expect("word")))
                    .collect(),
            );
        }
    }
    None
}

fn read_rodata_cstr(file: &object::File<'_>, address: u64) -> Option<String> {
    for section in file.sections() {
        let read_only = match section.flags() {
            SectionFlags::Elf { sh_flags, .. } => {
                sh_flags.contains(object::elf::SHF_ALLOC)
                    && !sh_flags.contains(object::elf::SHF_WRITE)
                    && !sh_flags.contains(object::elf::SHF_EXECINSTR)
            }
            SectionFlags::MachO { flags, .. } => {
                section.segment_name().ok().flatten() == Some("__TEXT")
                    && !crate::inspect::is_executable(section.flags())
                    && !matches!(flags.0 & 0xff, 0x01 | 0x0c)
            }
            _ => false,
        };
        if !read_only {
            continue;
        }
        let start = section.address();
        let size = section.size();
        let Some(offset) = address.checked_sub(start) else {
            continue;
        };
        if offset >= size {
            continue;
        }
        let data = section.data().ok()?;
        let slice = data.get(offset as usize..)?;
        let len = slice.iter().take(64).position(|&b| b == 0)?;
        return std::str::from_utf8(&slice[..len]).ok().map(str::to_owned);
    }
    None
}
