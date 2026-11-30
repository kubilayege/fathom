//! Names what is at code addresses of an IL2CPP build: the runtime helper
//! the lifter takes it for, and the managed methods or generic instances
//! compiled there.
//!
//!   helpers LIBIL2CPP.so GLOBAL-METADATA.dat ADDRESS...

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let library = std::fs::read(&args[0]).unwrap();
    let metadata_bytes = std::fs::read(&args[1]).unwrap();
    let image = fathom_il2cpp::image::Image::parse(&library).unwrap();
    let metadata = fathom_il2cpp::metadata::Metadata::parse(&metadata_bytes).unwrap();
    let registration = fathom_il2cpp::registration::Registration::find(&image, &metadata).unwrap();
    let rt = fathom_il2cpp::lift::runtime::Runtime::new(&image, &metadata, &registration);
    for a in &args[2..] {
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
