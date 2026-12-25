//! Make an input that fails smaller, by any means that keep it failing.

/// Drop ever smaller pieces, then clear single bytes, while `fails` holds.
pub fn shrink(mut input: Vec<u8>, mut fails: impl FnMut(&[u8]) -> bool) -> Vec<u8> {
    loop {
        let before = input.clone();
        let mut size = input.len().div_ceil(2);
        while size > 0 {
            let mut at = 0;
            while at < input.len() {
                let mut shorter = input.clone();
                shorter.drain(at..(at + size).min(input.len()));
                if fails(&shorter) {
                    input = shorter;
                } else {
                    at += size;
                }
            }
            size /= 2;
        }
        for at in 0..input.len() {
            if input[at] != 0 {
                let old = std::mem::replace(&mut input[at], 0);
                if !fails(&input) {
                    input[at] = old;
                }
            }
        }
        if input == before {
            return input;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::shrink;

    #[test]
    fn keeps_only_what_the_failure_needs() {
        let input: Vec<u8> = (0..=255).collect();
        let fails = |input: &[u8]| input.contains(&7) && input.contains(&200);
        assert_eq!(shrink(input, fails), [7, 200]);
    }
}
