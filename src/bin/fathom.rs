use std::process::ExitCode;

fn main() -> ExitCode {
    binary_inspector::run_cli(env!("CARGO_BIN_NAME"))
}
