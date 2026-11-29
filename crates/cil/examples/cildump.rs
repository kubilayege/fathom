//! Prints everything fathom-cil reads from an assembly in a canonical text form
//! (see `fathom_cil::dump`).
//!
//!   cildump FILE              print one assembly to stdout
//!   cildump --list LIST OUT   dump every path in LIST to OUT/<line number>.txt

use std::io::Write as _;

fn dump_path(path: &str) -> String {
    match std::fs::read(path) {
        Ok(data) => fathom_cil::dump::dump(&data),
        Err(_) => "unreadable\n".into(),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [flag, list, out] if flag == "--list" => {
            let list = std::fs::read_to_string(list).expect("read list");
            std::fs::create_dir_all(out).expect("create output folder");
            for (index, path) in list.lines().enumerate() {
                let text = dump_path(path);
                std::fs::write(format!("{out}/{index}.txt"), text).expect("write dump");
            }
        }
        [path] => {
            std::io::stdout()
                .write_all(dump_path(path).as_bytes())
                .expect("write stdout");
        }
        _ => {
            eprintln!("usage: cildump FILE | cildump --list LIST OUT");
            std::process::exit(2);
        }
    }
}
