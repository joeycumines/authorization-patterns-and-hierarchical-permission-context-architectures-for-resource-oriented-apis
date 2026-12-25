//! The text form of a call: a tree of numbers, bytes, lists, constructors and
//! numbered objects. `proof/Replay/Codec.lean` reads and writes the same form.

use std::fmt::{self, Write};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Val {
    Num(i128),
    Bytes(Vec<u8>),
    /// The contents of a file in `tests/fixtures`, by name.
    File(&'static str),
    List(Vec<Val>),
    /// A constructor, or, if the name contains `::`, a call whose value is
    /// the argument.
    Con(String, Vec<Val>),
    Slot(usize),
    /// An object that the call updates in place.
    Update(usize),
}

pub fn con(name: &str, args: impl Into<Vec<Val>>) -> Val {
    Val::Con(name.into(), args.into())
}

pub fn text(value: &str) -> Val {
    Val::Bytes(value.as_bytes().to_vec())
}

impl Val {
    /// The arguments of a constructor, if this is one of that name.
    pub fn args(&self, name: &str) -> Option<&[Val]> {
        match self {
            Val::Con(found, args) if found == name => Some(args),
            _ => None,
        }
    }

    /// The same value with every object in slot zero, to compare two calls.
    pub fn without_slots(&self) -> Val {
        let all = |items: &[Val]| items.iter().map(Val::without_slots).collect();
        match self {
            Val::Slot(_) => Val::Slot(0),
            Val::Con(name, items) => Val::Con(name.clone(), all(items)),
            Val::List(items) => Val::List(all(items)),
            other => other.clone(),
        }
    }

    /// What a call came to: `Ok`, a kind of step, a status code or an error.
    pub fn outcome(&self) -> &str {
        match (self.args("Ok"), self.args("Err")) {
            (_, Some([error])) => error.reason(),
            (Some([Val::Con(step, _)]), _) if step == "Ready" || step == "Pending" => step,
            _ => "Ok",
        }
    }

    fn reason(&self) -> &str {
        match self {
            Val::Con(name, parts) => match (name.as_str(), parts.as_slice()) {
                ("Status" | "QueryError", [kind, ..]) => kind.reason(),
                ("new", [_, shown]) => shown.reason(),
                _ => name,
            },
            _ => "Err",
        }
    }

    /// Require two results to be the same, apart from the numbers of objects.
    #[track_caller]
    pub fn assert_same(&self, other: &Val, reason: impl fmt::Display) {
        let (one, two) = (self.without_slots(), other.without_slots());
        assert!(one == two, "{reason}\n  {one}\n  {two}");
    }

    /// The object that a call created, wherever it is in the result.
    pub fn slot(&self) -> Option<usize> {
        match self {
            Val::Slot(slot) => Some(*slot),
            Val::Con(_, items) | Val::List(items) => items.iter().find_map(Val::slot),
            _ => None,
        }
    }
}

impl fmt::Display for Val {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut items = |open: &str, items: &[Val], close: char| {
            f.write_str(open)?;
            for (index, item) in items.iter().enumerate() {
                if index > 0 || open != "[" {
                    f.write_char(' ')?;
                }
                item.fmt(f)?;
            }
            f.write_char(close)
        };
        match self {
            Val::Num(value) => write!(f, "{value}"),
            Val::File(name) => write!(f, "@\"{name}\""),
            Val::Slot(slot) => write!(f, "#{slot}"),
            Val::Update(slot) => write!(f, "!{slot}"),
            Val::List(values) => items("[", values, ']'),
            Val::Con(name, args) if args.is_empty() => f.write_str(name),
            Val::Con(name, args) => items(&format!("({name}"), args, ')'),
            Val::Bytes(bytes) => {
                f.write_char('"')?;
                for &byte in bytes {
                    match byte {
                        b'"' | b'\\' => write!(f, "\\{}", char::from(byte))?,
                        b' '..=b'~' => f.write_char(char::from(byte))?,
                        _ => write!(f, "\\x{byte:02x}")?,
                    }
                }
                f.write_char('"')
            }
        }
    }
}

/// Files a trace can name instead of repeating their bytes.
macro_rules! fixtures {
    ($($name:literal),* $(,)?) => {
        &[$(($name, include_bytes!(concat!("../../fixtures/", $name)))),*]
    };
}

pub const FIXTURES: &[(&str, &[u8])] = fixtures![
    "archetypes.pb",
    "archetypes_batch_admin.pb",
    "archetypes_core.pb",
    "archetypes_custom.pb",
    "archetypes_ops.pb",
    "delegation.pb",
    "edition.pb",
    "get.pb",
    "partials.pb",
    "prelude.pb",
    "suite.pb",
    "walkthrough.pb",
    "wellknown.pb",
    "widgets.pb",
];

pub fn fixture(name: &str) -> Option<&'static (&'static str, &'static [u8])> {
    FIXTURES.iter().find(|(known, _)| *known == name)
}

/// Read the values of one line.
pub fn parse(line: &str) -> Result<Vec<Val>, String> {
    let mut reader = Reader {
        rest: line.as_bytes(),
    };
    let mut values = Vec::new();
    while reader.peek().is_some() {
        values.push(reader.value()?);
    }
    Ok(values)
}

struct Reader<'a> {
    rest: &'a [u8],
}

impl Reader<'_> {
    /// The next byte that is not a space.
    fn peek(&mut self) -> Option<u8> {
        while let [b' ', rest @ ..] = self.rest {
            self.rest = rest;
        }
        self.rest.first().copied()
    }

    fn byte(&mut self) -> Result<u8, String> {
        let (&byte, rest) = self.rest.split_first().ok_or("unexpected end of line")?;
        self.rest = rest;
        Ok(byte)
    }

    fn word(&mut self) -> Result<String, String> {
        let stop = |byte: &u8| matches!(byte, b' ' | b'(' | b')' | b'[' | b']' | b'"');
        let length = self.rest.iter().position(stop).unwrap_or(self.rest.len());
        let (word, rest) = self.rest.split_at(length);
        self.rest = rest;
        String::from_utf8(word.to_vec()).map_err(|error| error.to_string())
    }

    fn items(&mut self, close: u8) -> Result<Vec<Val>, String> {
        let mut items = Vec::new();
        loop {
            match self.peek() {
                None => return Err("unterminated list".into()),
                Some(byte) if byte == close => {
                    self.byte()?;
                    return Ok(items);
                }
                Some(_) => items.push(self.value()?),
            }
        }
    }

    fn quoted(&mut self) -> Result<Vec<u8>, String> {
        let digit = |byte: u8| char::from(byte).to_digit(16).ok_or("invalid escape");
        let mut out = Vec::new();
        loop {
            match self.byte()? {
                b'"' => return Ok(out),
                b'\\' => match self.byte()? {
                    b'x' => out.push((digit(self.byte()?)? * 16 + digit(self.byte()?)?) as u8),
                    byte => out.push(byte),
                },
                byte => out.push(byte),
            }
        }
    }

    fn value(&mut self) -> Result<Val, String> {
        match self.peek().ok_or("unexpected end of line")? {
            b'"' => {
                self.byte()?;
                Ok(Val::Bytes(self.quoted()?))
            }
            b'@' => {
                self.byte()?;
                self.byte()?;
                let name = String::from_utf8(self.quoted()?).map_err(|error| error.to_string())?;
                let (name, _) = fixture(&name).ok_or(format!("unknown fixture {name}"))?;
                Ok(Val::File(name))
            }
            b'[' => {
                self.byte()?;
                Ok(Val::List(self.items(b']')?))
            }
            b'(' => {
                self.byte()?;
                let name = self.word()?;
                Ok(Val::Con(name, self.items(b')')?))
            }
            b')' | b']' => Err("unexpected bracket".into()),
            _ => {
                let word = self.word()?;
                let slot =
                    |digits: &str| digits.parse().map_err(|_| format!("invalid slot {word}"));
                if let Some(digits) = word.strip_prefix('#') {
                    Ok(Val::Slot(slot(digits)?))
                } else if let Some(digits) = word.strip_prefix('!') {
                    Ok(Val::Update(slot(digits)?))
                } else if let Ok(number) = word.parse() {
                    Ok(Val::Num(number))
                } else {
                    Ok(Val::Con(word, Vec::new()))
                }
            }
        }
    }
}
