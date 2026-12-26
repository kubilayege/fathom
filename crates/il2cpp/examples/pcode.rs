//! Prints Ghidra's p-code for managed methods of an IL2CPP build.
//!
//!   pcode LIBIL2CPP.so GLOBAL-METADATA.dat Type.Method [0xADDR]

use fathom_il2cpp::lift::ghidra::{Proto, Session, Slot};
use fathom_il2cpp::registration::{Registration, Ty, kind};

fn slot(
    registration: &Registration,
    metadata: &fathom_il2cpp::metadata::Metadata,
    index: u32,
) -> Slot {
    let t = registration.type_use(index);
    if t.by_ref {
        return Slot::Pointer;
    }
    match t.ty {
        Ty::Primitive(kind::VOID) => Slot::Void,
        Ty::Primitive(kind::BOOLEAN | kind::I1 | kind::U1) => Slot::Int(1),
        Ty::Primitive(kind::CHAR | kind::I2 | kind::U2) => Slot::Int(2),
        Ty::Primitive(kind::I4 | kind::U4) => Slot::Int(4),
        Ty::Primitive(kind::I8 | kind::U8) => Slot::Int(8),
        Ty::Primitive(kind::R4) => Slot::Float(4),
        Ty::Primitive(kind::R8) => Slot::Float(8),
        Ty::Def {
            def,
            value_type: true,
        } if metadata.type_def(def).is_some_and(|d| d.is_enum()) => Slot::Int(4),
        _ => Slot::Pointer,
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let library = std::fs::read(&args[0]).unwrap();
    let metadata_bytes = std::fs::read(&args[1]).unwrap();
    let image = fathom_il2cpp::image::Image::parse(&library).unwrap();
    let metadata = fathom_il2cpp::metadata::Metadata::parse(&metadata_bytes).unwrap();
    let registration = Registration::find(&image, &metadata).unwrap();
    let (type_name, method_name) = args[2]
        .split_once(':')
        .or_else(|| args[2].rsplit_once('.'))
        .unwrap();
    let mut session = Session::new(library.clone()).unwrap();
    for i in 0..metadata.image_count() {
        let im = metadata.image(i).unwrap();
        for t in im.type_start..im.type_start + im.type_count {
            let d = metadata.type_def(t).unwrap();
            if d.name != type_name {
                continue;
            }
            for m in d.method_start..d.method_start + u32::from(d.method_count) {
                let method = metadata.method(m).unwrap();
                if method.name != method_name {
                    continue;
                }
                let Some(address) = registration.method_pointer(im.name, method.token) else {
                    continue;
                };
                // An optional `0xADDR` argument analyses that code (an
                // outlined copy) with this method's prototype instead.
                let address = args
                    .get(3)
                    .and_then(|a| u64::from_str_radix(a.trim_start_matches("0x"), 16).ok())
                    .unwrap_or(address);
                let mut params = Vec::new();
                if method.flags & 0x10 == 0 {
                    params.push(Slot::Pointer);
                }
                for p in 0..u32::from(method.parameter_count) {
                    params.push(slot(
                        &registration,
                        &metadata,
                        metadata
                            .parameter(method.parameter_start + p)
                            .unwrap()
                            .type_index,
                    ));
                }
                params.push(Slot::Pointer);
                let proto = Proto {
                    ret: slot(&registration, &metadata, method.return_type),
                    params,
                };
                session.define(address, method_name, Some(&proto)).unwrap();
                let runtime =
                    fathom_il2cpp::lift::runtime::Runtime::new(&image, &metadata, &registration);
                let (targets, tails) = runtime.calls(address);
                for t in targets {
                    session.define(t, &format!("f_{t:x}"), None).unwrap();
                    if runtime.is_noreturn(t) {
                        session.set_no_return(t).unwrap();
                    }
                }
                let length = runtime.extent(address);
                let eh_sites = image.eh_info(address).map(|e| e.sites).unwrap_or_default();
                let thumb = runtime.is_thumb(address);
                let text = session
                    .analyze(
                        address,
                        length,
                        thumb,
                        &tails,
                        &eh_sites,
                        &Default::default(),
                        |f, a, _| fathom_il2cpp::lift::dump::function(f, a),
                    )
                    .unwrap();
                println!("== {type_name}.{method_name} at {address:#x}\n{text}");
            }
        }
    }
}
