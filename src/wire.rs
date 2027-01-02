//! Protobuf framing shared by reflection, request decoding and contexts.
//! Preserve order, repetitions and group tags until the schema is known.

use alloc::vec::Vec;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DecodeError {
    TooLarge,
    TooManyItems,
    Malformed,
    InvalidUtf8,
    InvalidMask,
    UnknownType,
}

#[derive(Clone)]
pub(crate) struct Field {
    pub number: u32,
    pub value: Value,
}

#[derive(Clone)]
pub(crate) enum Value {
    Varint(u64),
    Fixed64(u64),
    Bytes(Vec<u8>),
    Start,
    End,
    Fixed32(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Error {
    TooLarge,
    Truncated,
    Overflow,
    InvalidTag,
    InvalidGroup,
}

#[derive(Clone, Copy)]
pub(crate) enum Frame {
    Descriptor,
    Message,
}

// Unlike the outer envelope of some transports, protobuf permits redundant
// zero digits. Only the low bit of the tenth byte belongs to a uint64.
pub(crate) fn varint(input: &[u8]) -> Result<(usize, u64), Error> {
    let mut width = 0;
    let mut place = 1_u64;
    let mut value = 0;
    while width < input.len() {
        let byte = input[width];
        if width == 9 && byte > 1 {
            return Err(Error::Overflow);
        }
        value += (byte % 128) as u64 * place;
        width += 1;
        if byte < 128 {
            return Ok((width, value));
        }
        place *= 128;
    }
    Err(Error::Truncated)
}

/// Append the shortest spelling of `value`.
pub(crate) fn put_varint(out: &mut Vec<u8>, mut value: u64) {
    let mut steps = 0usize;
    while value >= 128 && steps < 12 {
        out.push((value % 128) as u8 + 128);
        value /= 128;
        steps += 1;
    }
    out.push(value as u8);
}

pub(crate) fn fixed(input: &[u8], width: usize) -> Result<u64, Error> {
    if width > input.len() {
        return Err(Error::Truncated);
    }
    // A reversed fold needs neither shifts nor a multiplier past bit 63.
    let mut i = 0;
    let mut value = 0_u64;
    while i < width {
        i += 1;
        value = value * 256 + input[width - i] as u64;
    }
    Ok(value)
}

pub(crate) fn tag(input: &[u8]) -> Result<(usize, u64), Error> {
    let (head, tag) = varint(input)?;
    if head > 5 || tag < 8 || tag > u32::MAX as u64 {
        return Err(Error::InvalidTag);
    }
    Ok((head, tag))
}

/// Length prefixes count bytes, not items. Check against this enclosing
/// message before narrowing the length or forming an absolute end position.
pub(crate) fn length(input: &[u8]) -> Result<(usize, usize), Error> {
    let (n, size) = varint(input)?;
    if size > (input.len() - n) as u64 {
        return Err(Error::Truncated);
    }
    Ok((n, size as usize))
}

fn field(input: &[u8]) -> Result<(usize, Field), Error> {
    let (head, tag) = tag(input)?;
    let number = (tag / 8) as u32;
    let (_, rest) = input.split_at(head);
    let (width, value) = match tag % 8 {
        0 => {
            let (n, value) = varint(rest)?;
            (n, Value::Varint(value))
        }
        1 => (8, Value::Fixed64(fixed(rest, 8)?)),
        2 => {
            let (n, size) = length(rest)?;
            let (_, body) = rest.split_at(n);
            let (bytes, _) = body.split_at(size);
            (n + bytes.len(), Value::Bytes(bytes.to_vec()))
        }
        3 => (0, Value::Start),
        4 => (0, Value::End),
        5 => (4, Value::Fixed32(fixed(rest, 4)? as u32)),
        _ => return Err(Error::InvalidTag),
    };
    Ok((head + width, Field { number, value }))
}

/// Decode one complete frame, without deciding which fields are known to
/// the schema. In Editions, a delimiter closes only the most recent opening
/// of the same number. Descriptor files cannot use this encoding at all.
pub(crate) fn decode(input: &[u8], frame: Frame) -> Result<Vec<Field>, Error> {
    let limit = match frame {
        Frame::Descriptor => 16_777_216,
        Frame::Message => 4_194_304,
    };
    if input.len() > limit {
        return Err(Error::TooLarge);
    }
    let mut offset = 0;
    let mut fields = Vec::new();
    let mut groups = Vec::new();
    while offset < input.len() {
        let (_, rest) = input.split_at(offset);
        let (width, next) = field(rest)?;
        match next.value {
            Value::Start => match frame {
                Frame::Descriptor => return Err(Error::InvalidGroup),
                Frame::Message => groups.push(next.number),
            },
            Value::End => match groups.pop() {
                Some(open) if open == next.number => {}
                _ => return Err(Error::InvalidGroup),
            },
            _ => {}
        }
        offset += width;
        fields.push(next);
    }
    if !groups.is_empty() {
        return Err(Error::InvalidGroup);
    }
    Ok(fields)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uint64_is_not_a_host_word() {
        assert_eq!(varint(&[]), Err(Error::Truncated));
        assert_eq!(varint(&[0x80; 9]), Err(Error::Truncated));
        assert_eq!(varint(&[0x80; 10]), Err(Error::Overflow));
        assert_eq!(varint(&[0x80, 0, 5]), Ok((2, 0)));
        assert_eq!(varint(&[0xac, 2, 0]), Ok((2, 300)));
        let mut full = [255; 10];
        full[9] = 1;
        assert_eq!(varint(&full), Ok((10, u64::MAX)));
        full[9] = 2;
        assert_eq!(varint(&full), Err(Error::Overflow));
    }

    #[test]
    fn order_width_and_exact_consumption() {
        let input = [
            0x88, 0, 0xac, 2, 17, 1, 2, 3, 4, 5, 6, 7, 8, 10, 0x82, 0, 0, 0xff, 29, 9, 10, 11, 12,
        ];
        let fields = decode(&input, Frame::Descriptor).unwrap();
        assert_eq!(fields.len(), 4);
        assert_eq!(
            fields.iter().map(|f| f.number).collect::<Vec<_>>(),
            [1, 2, 1, 3]
        );
        assert!(matches!(fields[0].value, Value::Varint(300)));
        assert!(matches!(
            fields[1].value,
            Value::Fixed64(0x0807060504030201)
        ));
        assert!(matches!(&fields[2].value, Value::Bytes(data) if data == &[0, 255]));
        assert!(matches!(fields[3].value, Value::Fixed32(0x0c0b0a09)));
        for end in 1..input.len() {
            let complete = matches!(end, 4 | 13 | 18);
            assert_eq!(decode(&input[..end], Frame::Descriptor).is_ok(), complete);
        }
    }

    #[test]
    fn malformed_tags_and_delimiters() {
        for input in [
            &[0][..],
            &[14],
            &[15],
            &[0x88, 0x80, 0x80, 0x80, 0x80, 0, 0],
        ] {
            assert!(matches!(
                decode(input, Frame::Message),
                Err(Error::InvalidTag)
            ));
        }
        for input in [&[11][..], &[12], &[11, 20], &[11, 19, 12, 20]] {
            assert!(matches!(
                decode(input, Frame::Message),
                Err(Error::InvalidGroup)
            ));
        }
        let paired = &[11, 19, 8, 1, 20, 12];
        assert!(matches!(
            decode(paired, Frame::Descriptor),
            Err(Error::InvalidGroup)
        ));
        assert_eq!(decode(paired, Frame::Message).unwrap().len(), 5);
    }

    #[test]
    fn limit_precedes_framing() {
        for (frame, limit) in [(Frame::Descriptor, 16_777_216), (Frame::Message, 4_194_304)] {
            for size in [limit - 1, limit, limit + 1] {
                // Under Miri it takes too long to fill one byte by byte.
                let mut input = vec![0; size];
                let mut length = size - 5;
                input[0] = 10;
                for digit in &mut input[1..4] {
                    *digit = (length % 128) as u8 + 128;
                    length /= 128;
                }
                input[4] = length as u8;
                if size <= limit {
                    assert_eq!(decode(&input, frame).unwrap().len(), 1);
                } else {
                    input[0] = 0;
                    assert!(matches!(decode(&input, frame), Err(Error::TooLarge)));
                }
            }
        }
    }
}
