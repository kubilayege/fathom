use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::block::{BlockKind, FlowBlock};
use ghidra_decompiler::error::Result;
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::op::PcodeOpBank;
use ghidra_decompiler::varnode::VarnodeBank;

pub(crate) fn reclaim(function: &mut Funcdata, architecture: &mut Architecture) -> Result<()> {
    let translator = architecture.translator()?;
    architecture.clear_analysis(function);

    // Upstream arenas leave tombstones on clear. Drop the method's transient
    // banks so cached function symbols do not retain every method's peak allocation.
    function.vbank = VarnodeBank::new(&architecture.manager, translator.as_ref());
    function.obank = PcodeOpBank::new();
    function.highs = Default::default();
    function.groups = Default::default();
    function.callspecs = Default::default();
    function.qlst = Vec::new();
    function.heritage = Default::default();
    function.covermerge = Default::default();
    if function.jumpvec.is_empty() {
        function.jumptables = Default::default();
    }

    // The basic and structured graphs are the only blocks kept after clearing.
    if function.blocks.capacity_ids() > 2 {
        function.blocks = Default::default();
        function.bblocks = function
            .blocks
            .alloc(FlowBlock::new_graph_kind(BlockKind::Graph));
        function.sblocks = function
            .blocks
            .alloc(FlowBlock::new_graph_kind(BlockKind::Graph));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ghidra_decompiler::address::Address;
    use ghidra_decompiler::program::Program;

    #[test]
    fn reclaim_releases_block_slots_and_preserves_reanalysis() {
        let entry = 0x1000;
        let code = 0xd65f_03c0_u32.to_le_bytes(); // ret
        let mut program =
            Program::from_raw_bytes(code.to_vec(), "AARCH64:LE:64:v8A:default", entry)
                .expect("construct ARM64 program");
        let before = program
            .decompile(entry)
            .expect("decompile retained function");

        let architecture = program.architecture();
        let space = architecture.manager.get_default_code_space().unwrap();
        let address = Address::new(space, entry);
        let symbols = architecture.symboltab_mut().unwrap();
        let scope = symbols.get_global_scope().unwrap();
        let symbol = symbols.scope_find_function(scope, &address).unwrap();
        architecture
            .with_function(symbol, |function, architecture| {
                for _ in 0..64 {
                    function
                        .blocks
                        .alloc(FlowBlock::new_graph_kind(BlockKind::Graph));
                }
                assert!(function.blocks.capacity_ids() > 64);
                let local_scope = function.localmap;
                let name = function.name.clone();
                let override_address = address.add(4);
                function
                    .localoverride
                    .insert_flow_override(&override_address, "callreturn")?;

                reclaim(function, architecture)?;

                assert_eq!(function.blocks.capacity_ids(), 2);
                assert_eq!(function.localmap, local_scope);
                assert_eq!(function.function_symbol, Some(symbol));
                assert_eq!(function.name, name);
                assert!(
                    function
                        .localoverride
                        .get_pcode_override(&override_address)
                        .is_some()
                );
                Ok(())
            })
            .unwrap();
        assert_eq!(program.decompile(entry).unwrap(), before);
    }
}
