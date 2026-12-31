//! A Buf check plugin for the authorization declarations of RPCs. See README.md.

mod check;
mod image;
mod protocol;
mod review;

use std::io;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = if protocol::is_call(&args) {
        protocol::serve(&args, io::stdin().lock(), io::stdout().lock())
    } else if let Some(("review", args)) = args.split_first().map(|(name, args)| (&name[..], args))
    {
        review::run(args)
    } else {
        Err(io::Error::other(review::USAGE))
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("buf-plugin-authz: {error}");
            ExitCode::FAILURE
        }
    }
}
