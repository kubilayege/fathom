//! `finally` blocks clang left in a function of their own, put back where
//! they are called.
//!
//! IL2CPP writes a `finally` as the destructor of a stack object that holds
//! the exception in flight and the addresses of the method's locals:
//!
//! ```text
//! ~Finally(frame) { body, through frame->locals; if (frame->ex) raise(frame->ex); }
//! ```
//!
//! Where clang inlines it, the method holds the `finally` itself. Where it
//! does not, the method only passes the object's address to a function no
//! metadata names. [`plan`] finds those calls, and [`Spliced`] gives the
//! decompiler the method with the function's code in place of each call: the
//! call jumps to a copy of the code at addresses of its own, and the copy's
//! returns jump back. An exception that leaves a copy reaches the landing pad
//! around the call through a copy of the function's epilogue, which puts back
//! the registers the method keeps as the unwinder does. Each call gets its own copy, so that two of them do
//! not become one.

use super::runtime::{Helper, Runtime};
use crate::image::EhSite;
use fathom_cil::det::HashMap;
use ghidra_decompiler::address::Address;
use ghidra_decompiler::error::{Error, Result};
use ghidra_decompiler::opcodes::OpCode;
use ghidra_decompiler::pcoderaw::VarnodeData;
use ghidra_decompiler::space::AddrSpace;
use ghidra_decompiler::translate::{AssemblyEmit, PcodeEmit, Translate, TranslateBase};
use ghidra_decompiler::xml::DocumentStorage;
use std::collections::BTreeMap;
use std::sync::Arc;

/// Where the copies go: past any address of the library.
const COPIES: u64 = 0x10_0000_0000;
/// The longest function put in place of a call, in bytes.
const MAX_CODE: u64 = 8 * 1024;
/// The most calls replaced in one method.
const MAX_CALLS: usize = 32;

/// The code at `start..end`, copied to `at`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Copied {
    /// The call it replaces, unless it only unwinds the frame.
    call: Option<u64>,
    /// Where its returns lead.
    back: u64,
    start: u64,
    end: u64,
    at: u64,
}

/// The calls of one method replaced by the code they reach.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Splices {
    /// The method's own code.
    code: (u64, u64),
    copies: Vec<Copied>,
}

impl Splices {
    pub fn is_empty(&self) -> bool {
        self.copies.is_empty()
    }

    /// The end of the last copy.
    pub fn end(&self) -> u64 {
        self.copies.last().map_or(0, |c| c.at + (c.end - c.start))
    }

    fn holding(&self, address: u64) -> Option<&Copied> {
        self.copies
            .iter()
            .find(|c| (c.at..c.at + (c.end - c.start)).contains(&address))
    }

    /// Whether `address` is code of the method or of a copy.
    pub fn holds(&self, address: u64) -> bool {
        (self.code.0..self.code.1).contains(&address) || self.holding(address).is_some()
    }

    /// Where the instruction shown at `address` is in the library.
    pub fn origin(&self, address: u64) -> u64 {
        self.holding(address)
            .map_or(address, |c| c.start + (address - c.at))
    }

    /// Where a branch from the instruction shown at `from` to `target` in
    /// the library leads.
    pub fn target(&self, from: u64, target: u64) -> u64 {
        match self.holding(from) {
            Some(c) if (c.start..c.end).contains(&target) => c.at + (target - c.start),
            _ => target,
        }
    }

    /// Where the code that replaces the call at `address` is.
    fn replaced(&self, address: u64) -> Option<u64> {
        self.copies
            .iter()
            .find(|c| c.call == Some(address))
            .map(|c| c.at)
    }
}

/// What a method with calls to outlined `finally` functions is analysed
/// with.
pub struct Plan {
    pub splices: Splices,
    /// The method's call sites with those of the copies.
    pub sites: Vec<EhSite>,
    pub unwind_only: Vec<(u64, u64)>,
    /// The functions the copies call.
    pub targets: Vec<u64>,
}

/// The calls of outlined `finally` functions in the method at `address`,
/// `None` when it has none.
pub fn plan(
    rt: &Runtime,
    address: u64,
    length: u64,
    sites: &[EhSite],
    unwind_only: &[(u64, u64)],
) -> Option<Plan> {
    if !sites.iter().any(|s| s.action > 0) {
        return None;
    }
    let mut plan = Plan {
        splices: Splices {
            code: (address, address + length),
            copies: Vec::new(),
        },
        sites: Vec::new(),
        unwind_only: unwind_only.to_vec(),
        targets: Vec::new(),
    };
    let mut known: HashMap<u64, Option<Outlined>> = HashMap::default();
    let mut next = COPIES;
    // The calls to look at: (the address shown, the function called, the
    // functions around it).
    let mut calls: Vec<(u64, u64, Vec<u64>)> = rt
        .arch
        .call_sites(rt.image, address, address + length)
        .into_iter()
        .map(|(at, target)| (at, target, Vec::new()))
        .collect();
    let mut done = 0;
    // The sites of a copy go before the ones around its call, which cover
    // what they leave.
    let mut inner: Vec<Vec<EhSite>> = Vec::new();
    while let Some((call, start, around)) = calls.get(done).cloned() {
        done += 1;
        let end = *known
            .entry(start)
            .or_insert_with(|| outlined_finally(rt, start));
        let Some(Outlined { end, epilogue }) = end else {
            continue;
        };
        if around.contains(&start) || plan.splices.copies.len() >= 2 * MAX_CALLS {
            return None;
        }
        let at = next;
        next += (end - start).next_multiple_of(0x1000) + 0x1000;
        let unwind = next;
        next += (epilogue.1 - epilogue.0).next_multiple_of(0x1000) + 0x1000;
        let shown = |a: u64| a - start + at;
        let info = rt.image.eh_info(start)?;
        let mut own: Vec<EhSite> = info
            .sites
            .iter()
            .map(|s| EhSite {
                start: shown(s.start),
                end: shown(s.end),
                landing_pad: shown(s.landing_pad),
                ..*s
            })
            .collect();
        // What the code may throw past itself comes out of the call.
        let mut open: Vec<(u64, u64)> = info
            .unwind_only
            .iter()
            .map(|&(s, e)| (shown(s), shown(e)))
            .collect();
        if own.is_empty() && open.is_empty() {
            open.push((at, shown(end)));
        }
        let all: Vec<EhSite> = inner.iter().flatten().chain(sites).copied().collect();
        let outer = all
            .iter()
            .find(|s| s.action > 0 && (s.start..s.end).contains(&call));
        let landing_pad = outer.map(|s| s.landing_pad);
        if let Some(outer) = outer {
            let ranges: Vec<(u64, u64)> = own
                .iter()
                .map(|s| (s.start, s.end))
                .chain(open.iter().copied())
                .collect();
            own.extend(ranges.iter().map(|&(start, end)| EhSite {
                start,
                end,
                landing_pad: unwind,
                ..*outer
            }));
        } else {
            plan.unwind_only.extend(open);
        }
        inner.push(own);
        let mut around = around;
        around.push(start);
        for (site, target) in rt.arch.call_sites(rt.image, start, end) {
            plan.targets.push(target);
            calls.push((shown(site), target, around.clone()));
        }
        plan.splices.copies.push(Copied {
            call: Some(call),
            back: call + 4,
            start,
            end,
            at,
        });
        if let Some(back) = landing_pad {
            plan.splices.copies.push(Copied {
                call: None,
                back,
                start: epilogue.0,
                end: epilogue.1,
                at: unwind,
            });
        }
    }
    if plan.splices.is_empty() {
        return None;
    }
    plan.sites = inner
        .into_iter()
        .flatten()
        .chain(sites.iter().copied())
        .collect();
    Some(plan)
}

/// An outlined `finally`.
#[derive(Clone, Copy)]
struct Outlined {
    end: u64,
    epilogue: (u64, u64),
}

/// The function at `start` when it is an outlined `finally`: code no metadata
/// names, that raises the exception its argument starts with.
fn outlined_finally(rt: &Runtime, start: u64) -> Option<Outlined> {
    if rt.methods.contains_key(&start)
        || rt.specs.contains_key(&start)
        || rt.helper(start).is_some()
    {
        return None;
    }
    let info = rt.image.eh_info(start)?;
    if info.pc_begin != start || info.pc_end - start > MAX_CODE {
        return None;
    }
    let raises = rt
        .arch
        .call_sites(rt.image, start, info.pc_end)
        .iter()
        .any(|&(_, target)| rt.helper(target) == Some(Helper::Raise));
    let (_, tails) = rt.arch.calls(rt.image, start, info.pc_end);
    let epilogue = rt.arch.epilogue(rt.image, start, info.pc_end)?;
    (raises
        && tails.is_empty()
        && rt
            .arch
            .tests_first_word_of_argument(rt.image, start, info.pc_end))
    .then_some(Outlined {
        end: info.pc_end,
        epilogue,
    })
}

/// The library's code with the calls in `splices` replaced.
pub struct Spliced {
    pub code: Arc<dyn Translate>,
    pub splices: Splices,
}

struct Moved<'a> {
    emit: &'a mut dyn PcodeEmit,
    splices: &'a Splices,
    at: &'a Address,
}

impl PcodeEmit for Moved<'_> {
    fn dump(
        &mut self,
        _: &Address,
        opc: OpCode,
        outvar: Option<&VarnodeData>,
        vars: &[VarnodeData],
    ) -> Result<()> {
        let from = self.at.get_offset();
        let code = |offset: u64| VarnodeData {
            space: self.at.get_space().cloned(),
            offset,
            size: 8,
        };
        match opc {
            OpCode::Call => {
                if let Some(to) = self.splices.replaced(from) {
                    return self.emit.dump(self.at, OpCode::Branch, None, &[code(to)]);
                }
            }
            OpCode::Return => {
                if let Some(copy) = self.splices.holding(from) {
                    let back = code(copy.back);
                    return self.emit.dump(self.at, OpCode::Branch, None, &[back]);
                }
            }
            OpCode::Branch | OpCode::Cbranch => {
                let mut vars = vars.to_vec();
                if let Some(to) = vars.first_mut()
                    && to.space.as_ref().map(|s| s.get_index())
                        == self.at.get_space().map(|s| s.get_index())
                {
                    to.offset = self.splices.target(from, to.offset);
                }
                return self.emit.dump(self.at, opc, outvar, &vars);
            }
            _ => {}
        }
        self.emit.dump(self.at, opc, outvar, vars)
    }
}

impl Spliced {
    fn origin(&self, address: &Address) -> Result<Address> {
        let offset = address.get_offset();
        if !self.splices.holds(offset) {
            return Err(Error::Lowlevel(format!(
                "Function flow out of bounds: {offset:#x}"
            )));
        }
        let space = address
            .get_space()
            .cloned()
            .ok_or_else(|| Error::Lowlevel("an address of no space".into()))?;
        Ok(Address::new(space, self.splices.origin(offset)))
    }
}

impl Translate for Spliced {
    fn translate_base(&self) -> &TranslateBase {
        self.code.translate_base()
    }

    fn translate_base_mut(&mut self) -> &mut TranslateBase {
        unreachable!("the translator is set up before any method is analysed")
    }

    fn initialize(&mut self, _: &mut DocumentStorage) -> Result<()> {
        Ok(())
    }

    fn allow_context_set(&self, val: bool) {
        self.code.allow_context_set(val);
    }

    fn get_register(&self, nm: &str) -> Result<VarnodeData> {
        self.code.get_register(nm)
    }

    fn get_register_name(&self, base: &AddrSpace, off: u64, size: i32) -> String {
        self.code.get_register_name(base, off, size)
    }

    fn get_exact_register_name(&self, base: &AddrSpace, off: u64, size: i32) -> String {
        self.code.get_exact_register_name(base, off, size)
    }

    fn get_all_registers(&self, reglist: &mut BTreeMap<VarnodeData, String>) {
        self.code.get_all_registers(reglist);
    }

    fn get_user_op_names(&self, res: &mut Vec<String>) {
        self.code.get_user_op_names(res);
    }

    fn instruction_length(&self, baseaddr: &Address) -> Result<i32> {
        self.code.instruction_length(&self.origin(baseaddr)?)
    }

    fn one_instruction(&self, emit: &mut dyn PcodeEmit, baseaddr: &Address) -> Result<i32> {
        let origin = self.origin(baseaddr)?;
        let mut moved = Moved {
            emit,
            splices: &self.splices,
            at: baseaddr,
        };
        self.code.one_instruction(&mut moved, &origin)
    }

    fn print_assembly(&self, emit: &mut dyn AssemblyEmit, baseaddr: &Address) -> Result<i32> {
        self.code.print_assembly(emit, &self.origin(baseaddr)?)
    }

    fn as_sleigh(&self) -> Option<&ghidra_decompiler::sleigh::Sleigh> {
        self.code.as_sleigh()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_copy_shows_its_code_at_its_own_addresses() {
        let splices = Splices {
            code: (0x1000, 0x1100),
            copies: vec![
                Copied {
                    call: Some(0x1010),
                    back: 0x1014,
                    start: 0x5000,
                    end: 0x5040,
                    at: COPIES,
                },
                Copied {
                    call: None,
                    back: 0x10c0,
                    start: 0x5030,
                    end: 0x5040,
                    at: COPIES + 0x2000,
                },
            ],
        };
        assert_eq!(splices.replaced(0x1010), Some(COPIES));
        assert_eq!(splices.replaced(0x1014), None);
        assert_eq!(splices.origin(0x1020), 0x1020);
        assert_eq!(splices.origin(COPIES + 8), 0x5008);
        assert_eq!(splices.origin(COPIES + 0x2004), 0x5034);
        // A branch stays in its copy, a call keeps its target.
        assert_eq!(splices.target(COPIES + 8, 0x5020), COPIES + 0x20);
        assert_eq!(splices.target(COPIES + 8, 0x9000), 0x9000);
        assert_eq!(splices.target(0x1020, 0x5020), 0x5020);
        // The code after a copy is no code of the method.
        assert!(splices.holds(COPIES + 0x3c));
        assert!(!splices.holds(COPIES + 0x40));
        assert!(!splices.holds(0x1100));
        assert_eq!(splices.end(), COPIES + 0x2010);
    }
}
