//! What the C# compiler sees of the assemblies Unity code compiles against
//! (netstandard 2.1 and Unity 6000.0's engine modules), which IL2CPP strips
//! from a game's metadata: a game's `UnityEngine.Object` may have lost its
//! `operator ==` and `operator bool`, `Delegate` its `operator ==`, a base
//! class the overloads a call could also bind to, and the C# compiles
//! against the full assemblies all the same. A decision the C# writer
//! makes from the metadata (that no operator, conversion or other
//! overload exists) takes these lists into account for those types.

use fathom_cil::det::{HashMap, HashSet};
use std::sync::OnceLock;

/// The public top-level types of those assemblies (`examples/typenames.rs`),
/// by namespace.
pub(crate) const TYPES: &str = include_str!("framework_types.txt");

/// Their operators and overridable methods (`examples/frameworkmembers.rs`).
const MEMBERS: &str = include_str!("framework_members.txt");

/// What a framework type declares, as the full assemblies have it.
#[derive(Default)]
pub struct Members {
    /// `operator ==` or `operator !=`.
    pub equality: bool,
    /// An implicit conversion.
    pub implicit: bool,
    /// What its implicit conversions from itself convert to: a primitive's
    /// IL name (`bool`, `i4`), `*` for any other type.
    pub implicit_to: Vec<String>,
    /// The public and protected methods of a class that is not sealed (a
    /// game's class may derive from it), accessors aside, and every type's
    /// constructors (`.ctor`): for each name, how many arguments each
    /// overload takes (at least, and at most when it has no `params`
    /// array).
    pub methods: HashMap<String, Vec<(usize, Option<usize>)>>,
}

/// Whether `namespace.name` (a top-level type) is one of those assemblies'.
pub fn is_framework(namespace: &str, name: &str) -> bool {
    static SET: OnceLock<HashSet<(String, String)>> = OnceLock::new();
    SET.get_or_init(|| {
        let mut set = HashSet::default();
        for line in TYPES.lines() {
            let (namespace, names) = line.split_once('\t').unwrap_or(("", line));
            for name in names.split(' ').filter(|name| !name.is_empty()) {
                set.insert((namespace.to_string(), name.to_string()));
            }
        }
        set
    })
    .contains(&(namespace.to_string(), name.to_string()))
}

/// What a framework type (`namespace`, its names outermost first joined by
/// `/`, with their arity suffixes) declares; `None` for one that declares
/// none of it.
pub fn members(namespace: &str, names: &str) -> Option<&'static Members> {
    static MAP: OnceLock<HashMap<(String, String), Members>> = OnceLock::new();
    MAP.get_or_init(|| {
        let mut map = HashMap::default();
        for line in MEMBERS.lines() {
            let mut fields = line.split('\t');
            let (Some(namespace), Some(names), Some(flags)) =
                (fields.next(), fields.next(), fields.next())
            else {
                continue;
            };
            let mut methods: HashMap<String, Vec<(usize, Option<usize>)>> = HashMap::default();
            for overload in fields
                .next()
                .unwrap_or("")
                .split(' ')
                .filter(|n| !n.is_empty())
            {
                let mut parts = overload.split('/');
                let (Some(name), Some(min), Some(max)) = (parts.next(), parts.next(), parts.next())
                else {
                    continue;
                };
                methods
                    .entry(name.to_string())
                    .or_default()
                    .push((min.parse().unwrap_or(0), max.parse().ok()));
            }
            let (flags, targets) = flags.split_once(':').unwrap_or((flags, ""));
            map.insert(
                (namespace.to_string(), names.to_string()),
                Members {
                    equality: flags.contains('='),
                    implicit: flags.contains('i'),
                    implicit_to: targets
                        .split(',')
                        .filter(|t| !t.is_empty())
                        .map(str::to_string)
                        .collect(),
                    methods,
                },
            );
        }
        map
    })
    .get(&(namespace.to_string(), names.to_string()))
}

impl Members {
    /// How many methods named `name` it declares.
    pub fn count(&self, name: &str) -> usize {
        self.methods.get(name).map_or(0, Vec::len)
    }

    /// How many of them can take `arguments` arguments.
    pub fn taking(&self, name: &str, arguments: usize) -> usize {
        self.methods.get(name).map_or(0, |overloads| {
            overloads
                .iter()
                .filter(|&&(min, max)| min <= arguments && max.is_none_or(|max| arguments <= max))
                .count()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stripped_members_are_known() {
        assert!(is_framework("UnityEngine", "Object"));
        assert!(!is_framework("Game", "Object"));
        let object = members("UnityEngine", "Object").expect("listed");
        assert!(object.equality && object.implicit);
        assert_eq!(object.implicit_to, ["bool"]);
        assert!(members("System", "Delegate").is_some_and(|d| d.equality));
        assert!(
            members("UnityEngine", "MonoBehaviour")
                .is_some_and(|m| m.count("StartCoroutine") == 3 && m.taking("Invoke", 2) == 1)
        );
    }
}
