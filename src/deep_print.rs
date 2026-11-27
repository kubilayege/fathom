use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

use ghidra_decompiler::address::Address;
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::error::Error;
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::op::PcodeOp;
use ghidra_decompiler::opcodes::OpCode;
use roxmltree::{Document, Node};
use serde::Serialize;

const MAX_MARKUP_BYTES: usize = 4 * 1024 * 1024;
const MAX_ANCHORS: usize = 2048;

pub(crate) struct PrintOutput {
    pub(crate) code: String,
    pub(crate) anchors: Vec<CodeAnchor>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub(crate) struct CodeAnchor {
    pub(crate) line: usize,
    pub(crate) addresses: Vec<String>,
}

/// Print the function in a single markup pass, reconstructing exact plain text
/// and instruction-to-line anchors simultaneously. Falls back to plain-text
/// printing with no anchors if markup generation or parsing fails.
pub(crate) fn print_with_anchors(
    function: &mut Funcdata,
    architecture: &mut Architecture,
    start: &Address,
    anchor_length: Option<u64>,
) -> ghidra_decompiler::error::Result<PrintOutput> {
    let Some(length) = anchor_length else {
        let (_, code) = architecture.with_printer(Some(function), |printer, context| {
            printer.doc_function(context)
        })?;
        return Ok(PrintOutput {
            code,
            anchors: Vec::new(),
        });
    };

    let operations = collect_operations(function, start, length);
    if operations.is_empty() {
        let (_, code) = architecture.with_printer(Some(function), |printer, context| {
            printer.doc_function(context)
        })?;
        return Ok(PrintOutput {
            code,
            anchors: Vec::new(),
        });
    }

    let markup = architecture.with_printer(Some(function), |printer, context| {
        printer.set_markup(true);
        printer.set_packed_output(false);
        let result = catch_unwind(AssertUnwindSafe(|| printer.doc_function(context)));
        if !matches!(&result, Ok(Ok(()))) {
            printer.clear();
        }
        printer.set_markup(false);
        result.unwrap_or_else(|_| {
            Err(Error::Lowlevel(
                "Could not capture printer provenance".into(),
            ))
        })
    });
    if let Ok(((), markup)) = markup
        && markup.len() <= MAX_MARKUP_BYTES
        && let Some(output) = output_from_markup(&markup, &operations)
    {
        return Ok(output);
    }
    let (_, code) = architecture.with_printer(Some(function), |printer, context| {
        printer.doc_function(context)
    })?;
    Ok(PrintOutput {
        code,
        anchors: Vec::new(),
    })
}

fn collect_operations(function: &Funcdata, start: &Address, length: u64) -> BTreeMap<u32, u64> {
    let Some(end) = start.get_offset().checked_add(length) else {
        return BTreeMap::new();
    };
    let mut operations = BTreeMap::new();
    let mut id = function.begin_op_alive();
    while let Some(op_id) = id {
        let op = function.op(op_id);
        let addr = op.get_addr();
        if matches!(
            op.code(),
            OpCode::Call
                | OpCode::Callind
                | OpCode::Branch
                | OpCode::Cbranch
                | OpCode::Branchind
                | OpCode::Return
        ) && addr
            .get_space()
            .zip(start.get_space())
            .is_some_and(|(lhs, rhs)| Arc::ptr_eq(lhs, rhs))
            && (start.get_offset()..end).contains(&addr.get_offset())
        {
            operations.insert(op.get_time(), addr.get_offset());
        }
        id = function.obank.next_in_list(op_id, PcodeOp::INSERT_LIST);
    }
    operations
}

fn printed_token<'a>(node: Node<'a, '_>) -> Option<&'a str> {
    if node.is_element() && !node.children().any(|child| child.is_element()) {
        node.text()
    } else {
        None
    }
}

fn output_from_markup(markup: &str, operations: &BTreeMap<u32, u64>) -> Option<PrintOutput> {
    let doc = Document::parse(markup).ok()?;
    let mut reconstructed = String::with_capacity(markup.len() / 2);
    let mut line = 1usize;
    let mut marks = BTreeMap::<u64, (u8, usize)>::new();
    let mut statement_tokens = BTreeMap::new();
    for node in doc.descendants().filter(Node::is_element) {
        let kind = node.tag_name().name();
        if kind == "break" {
            let indent: i32 = node.attribute("indent")?.parse().ok()?;
            reconstructed.push('\n');
            reconstructed.extend(std::iter::repeat_n(' ', indent.clamp(0, 4096) as usize));
            line += 1;
            continue;
        }
        let operation = node
            .attribute("opref")
            .and_then(|value| u32::from_str_radix(value.strip_prefix("0x")?, 16).ok())
            .and_then(|reference| operations.get(&reference).copied());
        if kind == "statement"
            && let Some(reference) = operation
            && let Some(token) = node
                .descendants()
                .skip(1)
                .find(|child| printed_token(*child).is_some_and(|text| !text.trim().is_empty()))
        {
            statement_tokens.insert(token.id().get(), reference);
        }
        let Some(token) = printed_token(node) else {
            continue;
        };
        if !token.trim().is_empty() {
            if let Some(reference) = statement_tokens.get(&node.id().get()) {
                record_mark(&mut marks, *reference, 2, line);
            }
            if let Some(reference) = operation {
                let priority = if matches!(kind, "funcname" | "op") {
                    3
                } else {
                    1
                };
                record_mark(&mut marks, reference, priority, line);
            }
        }
        reconstructed.push_str(token);
        line += token.bytes().filter(|byte| *byte == b'\n').count();
    }
    let leading_lines = reconstructed[..reconstructed.len() - reconstructed.trim_start().len()]
        .bytes()
        .filter(|byte| *byte == b'\n')
        .count();
    let line_count = reconstructed.trim().lines().count();
    let mut by_line = BTreeMap::<usize, Vec<String>>::new();
    for (address, (_, line)) in marks {
        if let Some(line) = line
            .checked_sub(leading_lines)
            .filter(|line| (1..=line_count).contains(line))
        {
            by_line
                .entry(line)
                .or_default()
                .push(format!("{address:#x}"));
        }
    }
    let anchors = by_line
        .into_iter()
        .take(MAX_ANCHORS)
        .map(|(line, addresses)| CodeAnchor { line, addresses })
        .collect();
    Some(PrintOutput {
        code: reconstructed,
        anchors,
    })
}

#[cfg(test)]
fn anchors_from_markup(
    code: &str,
    markup: &str,
    operations: &BTreeMap<u32, u64>,
) -> Option<Vec<CodeAnchor>> {
    let output = output_from_markup(markup, operations)?;
    (output.code == code).then_some(output.anchors)
}

fn record_mark(marks: &mut BTreeMap<u64, (u8, usize)>, address: u64, priority: u8, line: usize) {
    let entry = marks.entry(address).or_insert((priority, line));
    if priority > entry.0 {
        *entry = (priority, line);
    }
}

#[cfg(test)]
mod tests {
    use super::{CodeAnchor, anchors_from_markup};
    use std::collections::BTreeMap;

    #[test]
    fn exact_tokens_anchor_to_trimmed_lines_and_reject_print_mismatches() {
        let code = "\nvoid f()\n{\n  if (x < 1) foo();\n  foo();\n}\n";
        let markup = r#"<function>
            <break indent="0"/><syntax>void f()</syntax>
            <break indent="0"/><syntax>{</syntax>
            <break indent="2"/><op opref="0x1">if</op><syntax> (x &lt; 1) </syntax>
            <statement opref="0x2"><funcname opref="0x2">foo</funcname><syntax>();</syntax></statement>
            <break indent="2"/><statement opref="0x3"><funcname opref="0x3">foo</funcname><syntax>();</syntax></statement>
            <break indent="0"/><syntax>}</syntax><break indent="0"/>
        </function>"#;
        let operations = BTreeMap::from([(1, 0x100), (2, 0x104), (3, 0x108)]);
        assert_eq!(
            anchors_from_markup(code, markup, &operations),
            Some(vec![
                CodeAnchor {
                    line: 3,
                    addresses: vec!["0x100".into(), "0x104".into()]
                },
                CodeAnchor {
                    line: 4,
                    addresses: vec!["0x108".into()]
                },
            ])
        );
        assert!(anchors_from_markup(&code.replace("foo", "bar"), markup, &operations).is_none());
    }
}
