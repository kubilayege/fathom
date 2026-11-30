//! Names what is at code addresses of an IL2CPP build: the runtime helper
//! the lifter takes it for, and the managed methods or generic instances
//! compiled there.
//!
//!   helpers LIBIL2CPP.so GLOBAL-METADATA.dat ADDRESS...
//!
//! An argument `rgctx:IMAGE:Type.Method` prints that method's runtime
//! generic context entries instead, and `fields:Type` the offsets of a
//! type's fields.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let library = std::fs::read(&args[0]).unwrap();
    let metadata_bytes = std::fs::read(&args[1]).unwrap();
    let image = fathom_il2cpp::image::Image::parse(&library).unwrap();
    let metadata = fathom_il2cpp::metadata::Metadata::parse(&metadata_bytes).unwrap();
    let registration = fathom_il2cpp::registration::Registration::find(&image, &metadata).unwrap();
    let rt = fathom_il2cpp::lift::runtime::Runtime::new(&image, &metadata, &registration);
    for a in &args[2..] {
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
            .map(|&m| metadata.method(m).unwrap().name.to_string())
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
