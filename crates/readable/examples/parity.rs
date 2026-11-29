//! Renders every method of a fixture set and compares the result with what the Swift
//! formatter produced for the same inputs.
//!
//! ```text
//! cargo run --release -p fathom-readable --example parity -- FACTS.jsonl CONTEXTS.jsonl READABLE.jsonl [SHOWN]
//! ```
//!
//! The three files hold one JSON row per method in the same order: the engine's facts, the
//! method-map context Swift supplied, and Swift's rendering. `SHOWN` is how many mismatches
//! to print as diffs (default 5). Exits non-zero on any mismatch.

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use serde::Deserialize;
use fathom_readable::{CodeAnchor, Field, Input, Rendered, ResolvedCall, ResolvedSwitch, render};

const SHOWN_MISMATCHES: usize = 5;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Facts {
    name: String,
    file_offset: String,
    code: Option<String>,
    #[serde(default)]
    integer_parameters: BTreeMap<String, String>,
    #[serde(default)]
    float_parameters: BTreeMap<String, String>,
    #[serde(default)]
    resolved_calls: Vec<ResolvedCall>,
    resolved_switch: Option<ResolvedSwitch>,
    #[serde(default)]
    code_anchors: Vec<CodeAnchor>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Context {
    type_name: Option<String>,
    signature: Option<String>,
    #[serde(default)]
    fields: Vec<ContextField>,
    #[serde(default)]
    argument_names: BTreeMap<String, String>,
    switch_supported: Option<bool>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ContextField {
    offset: u64,
    name: String,
    #[serde(rename = "type")]
    ty: String,
    byte_width: usize,
    #[serde(default)]
    enum_values: BTreeMap<String, String>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Expected {
    readable_code: Option<String>,
    #[serde(default)]
    inline_flow: Vec<CodeAnchor>,
    has_switch: bool,
}

/// One method with everything the formatter receives for it.
struct Row {
    facts: Facts,
    signature: Option<String>,
    fields: BTreeMap<u64, Field>,
    argument_names: BTreeMap<String, String>,
    switch_supported: bool,
    expected: Expected,
}

impl Row {
    /// What the batch renderer does with one row: a blank body is not rendered at all.
    fn render(&self) -> Option<Rendered> {
        let raw = self.facts.code.as_deref().filter(|code| !is_blank(code))?;
        Some(render(&Input {
            raw,
            signature: self.signature.as_deref(),
            integer_parameters: &self.facts.integer_parameters,
            float_parameters: &self.facts.float_parameters,
            fields: &self.fields,
            argument_names: &self.argument_names,
            resolved_calls: &self.facts.resolved_calls,
            resolved_switch: self.facts.resolved_switch.as_ref().filter(|_| self.switch_supported),
            anchors: &self.facts.code_anchors,
        }))
    }
}

/// Foundation's `whitespacesAndNewlines`, which the batch renderer trims with.
fn is_blank(code: &str) -> bool {
    code.chars().all(|c| c.is_whitespace() || c == '\u{200B}')
}

fn rows<T: for<'de> Deserialize<'de>>(path: &str) -> Result<Vec<T>, Box<dyn Error>> {
    let text = fs::read_to_string(path).map_err(|error| format!("{path}: {error}"))?;
    let lines = text.lines().enumerate().filter(|(_, line)| !line.is_empty());
    lines
        .map(|(index, line)| serde_json::from_str(line).map_err(|error| format!("{path}:{}: {error}", index + 1).into()))
        .collect()
}

fn load(facts: &str, contexts: &str, readable: &str) -> Result<Vec<Row>, Box<dyn Error>> {
    let (facts, contexts, expected) = (rows::<Facts>(facts)?, rows::<Context>(contexts)?, rows::<Expected>(readable)?);
    if facts.len() != contexts.len() || facts.len() != expected.len() {
        return Err(format!("row counts differ: {} facts, {} contexts, {} readable", facts.len(), contexts.len(), expected.len()).into());
    }
    let mut loaded = Vec::with_capacity(facts.len());
    for ((facts, context), expected) in facts.into_iter().zip(contexts).zip(expected) {
        // Without a method-map match Swift renders from the engine's facts alone.
        let matched = context.type_name.is_some();
        let mut fields = BTreeMap::new();
        for field in context.fields.into_iter().filter(|_| matched) {
            let mut enum_values = BTreeMap::new();
            for (value, label) in field.enum_values {
                enum_values.insert(value.parse::<i64>().map_err(|error| format!("enum value {value}: {error}"))?, label);
            }
            fields.insert(field.offset, Field { name: field.name, ty: field.ty, byte_width: field.byte_width, enum_values });
        }
        loaded.push(Row {
            facts,
            signature: context.signature.filter(|_| matched),
            fields,
            argument_names: if matched { context.argument_names } else { BTreeMap::new() },
            switch_supported: matched && context.switch_supported == Some(true),
            expected,
        });
    }
    Ok(loaded)
}

/// The changed middle of two texts with two lines of context, in unified-diff spirit.
fn diff(expected: &str, actual: &str) -> String {
    let (old, new): (Vec<&str>, Vec<&str>) = (expected.split('\n').collect(), actual.split('\n').collect());
    let prefix = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
    let suffix = old[prefix..].iter().rev().zip(new[prefix..].iter().rev()).take_while(|(a, b)| a == b).count();
    let mut out = format!("@@ line {} @@\n", prefix + 1);
    for line in &old[prefix.saturating_sub(2)..prefix] {
        out += &format!("  {line:?}\n");
    }
    for line in &old[prefix..old.len() - suffix] {
        out += &format!("- {line:?}\n");
    }
    for line in &new[prefix..new.len() - suffix] {
        out += &format!("+ {line:?}\n");
    }
    for line in old[old.len() - suffix..].iter().take(2) {
        out += &format!("  {line:?}\n");
    }
    out
}

fn anchors_text(anchors: &[CodeAnchor]) -> String {
    anchors.iter().map(|anchor| format!("{} {}", anchor.line, anchor.addresses.join(" "))).collect::<Vec<_>>().join("\n")
}

fn run(paths: &[String]) -> Result<bool, Box<dyn Error>> {
    let (facts, contexts, readable, shown_limit) = match paths {
        [facts, contexts, readable] => (facts, contexts, readable, SHOWN_MISMATCHES),
        [facts, contexts, readable, shown] => (facts, contexts, readable, shown.parse()?),
        _ => return Err("usage: parity FACTS.jsonl CONTEXTS.jsonl READABLE.jsonl [SHOWN]".into()),
    };
    let rows = load(facts, contexts, readable)?;

    let started = Instant::now();
    let rendered: Vec<Option<Rendered>> = rows.iter().map(Row::render).collect();
    let elapsed = started.elapsed();

    // The same work split over threads, to show `render` is safe to share and what it costs.
    let workers = std::thread::available_parallelism().map_or(1, usize::from).min(8);
    let started = Instant::now();
    let chunk = rows.len().div_ceil(workers).max(1);
    let parallel: Vec<Option<Rendered>> = std::thread::scope(|scope| {
        let handles: Vec<_> = rows.chunks(chunk).map(|part| scope.spawn(|| part.iter().map(Row::render).collect::<Vec<_>>())).collect();
        handles.into_iter().flat_map(|handle| handle.join().expect("render does not panic")).collect()
    });
    let parallel_elapsed = started.elapsed();
    let threads_agree = parallel == rendered;

    let (mut same_code, mut same_anchors, mut same_switch, mut shown) = (0, 0, 0, 0);
    for (index, (row, rendered)) in rows.iter().zip(&rendered).enumerate() {
        let code = rendered.as_ref().map(|rendered| rendered.code.as_str());
        let anchors = rendered.as_ref().map_or(&[][..], |rendered| &rendered.anchors);
        let switch = rendered.as_ref().is_some_and(|rendered| rendered.structured_switch);
        let code_matches = code == row.expected.readable_code.as_deref();
        let anchors_match = anchors == row.expected.inline_flow;
        let switch_matches = switch == row.expected.has_switch;
        same_code += usize::from(code_matches);
        same_anchors += usize::from(anchors_match);
        same_switch += usize::from(switch_matches);
        if (code_matches && anchors_match && switch_matches) || shown == shown_limit {
            continue;
        }
        shown += 1;
        println!("--- row {} {} {} (swift)\n+++ rust", index + 1, row.facts.file_offset, row.facts.name);
        if !code_matches {
            print!("code {}", diff(row.expected.readable_code.as_deref().unwrap_or(""), code.unwrap_or("")));
        }
        if !anchors_match {
            print!("anchors {}", diff(&anchors_text(&row.expected.inline_flow), &anchors_text(anchors)));
        }
        if !switch_matches {
            println!("switch flag: swift {}, rust {switch}", row.expected.has_switch);
        }
        println!();
    }

    let total = rows.len();
    let bytes: usize = rows.iter().filter_map(|row| row.facts.code.as_ref()).map(String::len).sum();
    println!("rows                  {total}");
    println!("identical code        {same_code}");
    println!("identical anchors     {same_anchors}");
    println!("identical switch flag {same_switch}");
    println!("render time           {} for {:.1} MiB of pseudocode on one thread", seconds(elapsed), bytes as f64 / 1_048_576.0);
    println!("                      {} on {workers} threads, results {}", seconds(parallel_elapsed), if threads_agree { "identical" } else { "DIFFER" });
    Ok(same_code == total && same_anchors == total && same_switch == total && threads_agree)
}

fn seconds(duration: Duration) -> String {
    format!("{:.3} s", duration.as_secs_f64())
}

fn main() -> ExitCode {
    match run(&std::env::args().skip(1).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("parity: {error}");
            ExitCode::from(2)
        }
    }
}
