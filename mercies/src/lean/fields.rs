//! Field-by-field reading of a TOML table. Each key is read once, by type;
//! the keys never read are reported, so no document is half-read.

use toml::{Table, Value};

/// A table under reading, named by where it sits in its document. Its
/// messages name that place as the caller gave it, which must be printable,
/// and a key the document supplies only quoted.
pub struct Fields<'a> {
    at: String,
    table: &'a Table,
    read: Vec<&'static str>,
}

impl<'a> Fields<'a> {
    pub fn new(at: impl Into<String>, table: &'a Table) -> Self {
        Self {
            at: at.into(),
            table,
            read: Vec::new(),
        }
    }

    fn take(&mut self, key: &'static str) -> Option<&'a Value> {
        self.read.push(key);
        self.table.get(key)
    }

    fn wrong(&self, key: &str, expected: &str) -> String {
        format!("{}: {key} must be {expected}", self.at)
    }

    /// Marks `key` read without looking at it: a key that cannot move what
    /// the reader decides.
    pub fn skip(&mut self, key: &'static str) {
        self.read.push(key);
    }

    pub fn string(&mut self, key: &'static str) -> Result<Option<&'a str>, String> {
        match self.take(key) {
            None => Ok(None),
            Some(Value::String(text)) => Ok(Some(text)),
            Some(_) => Err(self.wrong(key, "a string")),
        }
    }

    pub fn required(&mut self, key: &'static str) -> Result<&'a str, String> {
        self.string(key)?
            .ok_or_else(|| format!("{}: {key} is required", self.at))
    }

    pub fn strings(&mut self, key: &'static str) -> Result<Option<Vec<&'a str>>, String> {
        let Some(value) = self.take(key) else {
            return Ok(None);
        };
        value
            .as_array()
            .and_then(|items| items.iter().map(Value::as_str).collect::<Option<Vec<_>>>())
            .map(Some)
            .ok_or_else(|| self.wrong(key, "an array of strings"))
    }

    /// An array of tables; absent reads as empty.
    pub fn tables(&mut self, key: &'static str) -> Result<Vec<&'a Table>, String> {
        let Some(value) = self.take(key) else {
            return Ok(Vec::new());
        };
        value
            .as_array()
            .and_then(|items| {
                items
                    .iter()
                    .map(Value::as_table)
                    .collect::<Option<Vec<_>>>()
            })
            .ok_or_else(|| self.wrong(key, "an array of tables"))
    }

    /// The first key never read, in key order.
    pub fn unread(&self) -> Option<&'a str> {
        self.table
            .keys()
            .map(String::as_str)
            .find(|key| !self.read.contains(key))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn table(text: &str) -> Table {
        text.parse().unwrap()
    }

    #[test]
    fn every_key_is_read_or_reported() {
        let doc = table("a = \"x\"\nb = [\"y\", \"z\"]\n[[e]]\n[[e]]\n");
        let mut fields = Fields::new("doc", &doc);
        assert_eq!(fields.string("a"), Ok(Some("x")));
        assert_eq!(fields.unread(), Some("b"));
        assert_eq!(fields.strings("b"), Ok(Some(vec!["y", "z"])));
        assert_eq!(fields.unread(), Some("e"));
        assert_eq!(fields.tables("e").unwrap().len(), 2);
        assert_eq!(fields.string("absent"), Ok(None));
        assert_eq!(fields.unread(), None);
    }

    #[test]
    fn a_wrong_type_or_a_stray_key_is_refused() {
        let doc = table("a = 1\nb = [1]\nstray = true\n");
        let mut fields = Fields::new("doc", &doc);
        assert_eq!(
            fields.string("a"),
            Err("doc: a must be a string".to_owned())
        );
        assert!(fields.strings("b").is_err());
        assert!(fields.required("absent").is_err());
        assert_eq!(fields.unread(), Some("stray"));
    }
}
