#![cfg_attr(any(feature = "libfuzzer", feature = "libafl"), no_main)]
authz_fuzz::target!("request_binary");
