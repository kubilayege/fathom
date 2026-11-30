//! A text form of an analysed function, for looking at what Ghidra makes
//! of IL2CPP code.

use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::op::PcodeOp;
use ghidra_decompiler::varnode::VarnodeId;
use std::collections::BTreeMap;
use std::fmt::Write;

/// Alive ops grouped by basic block index, in block order.
pub fn ops_by_block(function: &Funcdata) -> BTreeMap<i32, Vec<ghidra_decompiler::op::OpId>> {
    let mut by_block: BTreeMap<i32, Vec<_>> = BTreeMap::new();
    let mut id = function.begin_op_alive();
    while let Some(op) = id {
        if let Some(parent) = function.op(op).get_parent() {
            by_block
                .entry(function.block(parent).get_index())
                .or_default()
                .push(op);
        }
        id = function.obank.next_in_list(op, PcodeOp::INSERT_LIST);
    }
    for ops in by_block.values_mut() {
        ops.sort_by_key(|&o| function.op(o).get_seq_num().get_order());
    }
    by_block
}

pub fn varnode(function: &Funcdata, architecture: &Architecture, id: VarnodeId) -> String {
    let v = function.vn(id);
    let size = v.get_size();
    if v.is_constant() {
        return format!("#{:#x}:{size}", v.get_offset());
    }
    if v.get_space().is_some_and(|s| s.get_name() == "fspec") {
        let id = ghidra_decompiler::fspec::FuncCallSpecs::get_fspec_from_const(v.get_addr());
        return format!(
            "call<{:#x}>",
            function.call_spec(id).get_entry_address().get_offset()
        );
    }
    let space = v
        .get_space()
        .map_or("?".to_string(), |s| s.get_name().to_string());
    let name = match (
        space.as_str(),
        architecture.translate.as_ref(),
        v.get_space(),
    ) {
        ("register", Some(t), Some(s)) => t.get_register_name(s, v.get_offset(), size),
        _ => format!("{space}[{:#x}]", v.get_offset()),
    };
    format!("{name}:{size}#{}", id_number(id))
}

fn id_number(id: VarnodeId) -> String {
    format!("{id:?}")
        .chars()
        .filter(|c| c.is_ascii_digit())
        .collect()
}

pub fn function(function: &Funcdata, architecture: &Architecture) -> String {
    let mut out = String::new();
    let blocks = function.get_basic_blocks();
    for (index, ops) in ops_by_block(function) {
        let graph = function.block(blocks);
        let block = (0..graph.get_size())
            .map(|i| graph.get_block(i))
            .find(|&b| function.block(b).get_index() == index);
        let edges = block.map_or(String::new(), |b| {
            let fb = function.block(b);
            (0..fb.size_out())
                .map(|i| function.block(fb.get_out(i)).get_index().to_string())
                .collect::<Vec<_>>()
                .join(",")
        });
        let _ = writeln!(out, "b{index} -> [{edges}]");
        for op in ops {
            let o = function.op(op);
            let output = o
                .get_out()
                .map(|v| format!("{} = ", varnode(function, architecture, v)))
                .unwrap_or_default();
            let inputs: Vec<String> = (0..o.num_input())
                .map(|i| varnode(function, architecture, o.get_in(i)))
                .collect();
            let _ = writeln!(
                out,
                "  {:#x} {output}{:?} {}",
                o.get_addr().get_offset(),
                o.code(),
                inputs.join(", ")
            );
        }
    }
    out
}
