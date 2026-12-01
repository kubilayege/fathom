//! Names what is at code addresses of an IL2CPP build: the runtime helper
//! the lifter takes it for, and the managed methods or generic instances
//! compiled there.
//!
//!   helpers LIBIL2CPP.so GLOBAL-METADATA.dat ADDRESS...
//!
//! An argument `rgctx:IMAGE:Type.Method` prints that method's runtime
//! generic context entries instead, and `fields:Type` the offsets of a
//! type's fields, `method:Type.Method` the code addresses of the methods
//! so named. `layouts` lays out every type definition the way
//! generic instances are laid out and counts where that differs from the
//! registration.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let library = std::fs::read(&args[0]).unwrap();
    let metadata_bytes = std::fs::read(&args[1]).unwrap();
    let image = fathom_il2cpp::image::Image::parse(&library).unwrap();
    let metadata = fathom_il2cpp::metadata::Metadata::parse(&metadata_bytes).unwrap();
    let registration = fathom_il2cpp::registration::Registration::find(&image, &metadata).unwrap();
    let rt = fathom_il2cpp::lift::runtime::Runtime::new(&image, &metadata, &registration);
    for a in &args[2..] {
        if let Some(value) = a.strip_prefix("refs:") {
            let value = u64::from_str_radix(value.trim_start_matches("0x"), 16).unwrap();
            let g = registration.generic_method_pointers;
            for at in image.pointers_to(value) {
                let index = at.checked_sub(g.0).map(|d| d / 8).filter(|&i| i < g.1);
                println!("{value:#x} stored at {at:#x} (generic method pointer {index:?})");
            }
            continue;
        }
        if let Some(at) = a.strip_prefix("array:") {
            // The array of pointers around an address, and what points at
            // its start.
            let at = u64::from_str_radix(at.trim_start_matches("0x"), 16).unwrap();
            let mut start = at;
            while image.pointer(start - 8).is_some_and(|p| p < 0x4000000)
                && image.pointers_to(start).is_empty()
            {
                start -= 8;
            }
            let mut end = at;
            while image.pointer(end).is_some_and(|p| p != 0 && p < 0x4000000) {
                end += 8;
            }
            println!(
                "array {start:#x}..{end:#x}: {} entries, index {}",
                (end - start) / 8,
                (at - start) / 8
            );
            for r in image.pointers_to(start) {
                println!(
                    "  start stored at {r:#x}; words before it: {:?}",
                    (1..=4).map(|k| image.u64_at(r - 8 * k)).collect::<Vec<_>>()
                );
            }
            let g = registration.generic_method_pointers;
            println!("  generic method pointers: {:#x} count {}", g.0, g.1);
            continue;
        }
        if a == "layouts" {
            check_layouts(&metadata, &registration);
            continue;
        }
        if let Some(type_name) = a.strip_prefix("fields:") {
            for t in 0..metadata.type_count() {
                let Some(d) = metadata.type_def(t) else {
                    continue;
                };
                if d.name != type_name {
                    continue;
                }
                for i in 0..u32::from(d.field_count) {
                    let f = metadata.field(d.field_start + i).unwrap();
                    println!(
                        "{type_name}.{} at {:?}",
                        f.name,
                        registration.field_offset(t, i)
                    );
                }
            }
            continue;
        }
        if let Some(qualified) = a.strip_prefix("method:") {
            // The code addresses of every method named Type.Method.
            let (type_name, method_name) = qualified.rsplit_once('.').unwrap();
            for t in 0..metadata.type_count() {
                let Some(d) = metadata.type_def(t) else {
                    continue;
                };
                if d.name != type_name {
                    continue;
                }
                for m in d.method_start..d.method_start + u32::from(d.method_count) {
                    let Some(method) = metadata.method(m) else {
                        continue;
                    };
                    if method.name == method_name {
                        println!(
                            "{}.{qualified} (method {m}): {:?}",
                            d.namespace,
                            rt.method_addresses.get(&m).map(|a| format!("{a:#x}"))
                        );
                    }
                }
            }
            continue;
        }
        if let Some(rest) = a.strip_prefix("rgctx:") {
            let (image_name, qualified) = rest.split_once(':').unwrap();
            let (type_name, method_name) = qualified.rsplit_once('.').unwrap();
            for t in 0..metadata.type_count() {
                let Some(d) = metadata.type_def(t) else {
                    continue;
                };
                if d.name != type_name {
                    continue;
                }
                for m in d.method_start..d.method_start + u32::from(d.method_count) {
                    let Some(method) = metadata.method(m) else {
                        continue;
                    };
                    if method.name == method_name {
                        println!(
                            "{qualified} {:#x}: {:?}",
                            method.token,
                            registration.rgctx(image_name, method.token)
                        );
                    }
                }
            }
            continue;
        }
        let address = u64::from_str_radix(a.trim_start_matches("0x"), 16).unwrap();
        let names: Vec<String> = rt
            .methods
            .get(&address)
            .into_iter()
            .flatten()
            .map(|&m| {
                let method = metadata.method(m).unwrap();
                let owner = metadata.type_def(method.declaring_type).unwrap();
                format!(
                    "{}.{}.{} (type def {}, byval type {})",
                    owner.namespace,
                    owner.name,
                    method.name,
                    method.declaring_type,
                    owner.byval_type
                )
            })
            .collect();
        let specs: Vec<String> = rt
            .specs
            .get(&address)
            .into_iter()
            .flatten()
            .filter_map(|&s| registration.method_spec(s))
            .map(|s| metadata.method(s.method).unwrap().name.to_string())
            .collect();
        println!(
            "{a}: helper {:?} methods {:?} specs {:?}",
            rt.helper(address),
            names,
            specs
        );
    }
}

fn check_layouts(
    metadata: &fathom_il2cpp::metadata::Metadata,
    registration: &fathom_il2cpp::registration::Registration,
) {
    let layouts = fathom_il2cpp::lift::layout::Layouts::new(metadata, registration);
    let (mut same, mut differ, mut unknown) = (0, 0, 0);
    for t in 0..metadata.type_count() {
        let d = metadata.type_def(t).unwrap();
        if d.flags & 0x20 != 0 || d.name == "<Module>" {
            continue;
        }
        let Some(computed) = layouts.computed(t) else {
            unknown += 1;
            if std::env::var_os("SHOW_UNKNOWN").is_some() && d.generic_container == u32::MAX {
                println!("unknown {}.{}", d.namespace, d.name);
            }
            continue;
        };
        let Some((instance, ..)) = registration.type_size(t) else {
            unknown += 1;
            continue;
        };
        let size = if d.is_value_type() {
            instance - 0x10
        } else {
            instance
        };
        let mut bad = Vec::new();
        if size != computed.size {
            bad.push(format!("size {size} computed {}", computed.size));
        }
        for (i, offset, _) in &computed.fields {
            let real = registration.field_offset(t, *i);
            if real != Some(*offset as i32) {
                let name = metadata.field(d.field_start + i).map_or("?", |f| f.name);
                bad.push(format!("{name} at {real:?} computed {offset}"));
            }
        }
        if bad.is_empty() {
            same += 1;
        } else {
            differ += 1;
            if differ <= 400 {
                println!("{}.{}: {}", d.namespace, d.name, bad.join(", "));
            }
        }
    }
    println!("layouts: {same} same, {differ} differ, {unknown} not computed");
}
