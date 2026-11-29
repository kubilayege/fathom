//! The workbench's `tests/deep-readable` checks, plus the ICU and Foundation behaviour the
//! port reproduces. Expected values in the second group were taken from Swift on macOS.

use std::collections::BTreeMap;

use super::*;
use crate::fields::decode_float_hex_literal;

const RAW: &str = r#"void Bee__AdvancePhase(float4 param_1,int8 param_2,int8 *param_3)

{
  if (*(int4 *)(param_2 + 0x78) == 3) {
    *(xunknown4 *)(param_2 + 0x78) = 4;
    /* WARNING: Kept param_2 and *(int4 *)(param_2 + 0x78). */
    if (param_3 == (int8 *)0x0) FUN_29b025c();
    run(param_3,param_2,"param_3");
    *(xunknown4 *)(param_2 + 0x80) = lastValue;
  }
  finish(*(int4 *)(param_2 + 0x80),*(int8 *)(param_2 + 0x78),param_1);
}"#;

const RAW_DISPATCH: &str = r#"void Bee__AdvancePhase(int8 param_1,int8 *param_2)
{
  if (param_2 != (int8 *)0x0) {
code_r0x02cc6634:
    /* WARNING: Could not recover jumptable */
    (*(code *)*pxVar1)(param_2,param_1,pxVar1[1]);
    return;
  }
  if (param_2 == (int8 *)0x0) goto code_r0x02cc664c;
code_r0x02cc6608:
  xVar5 = (*(code *)*pxVar1)(param_2,pxVar1[1]);
  /* This mocked label is not part of the program.
code_r0x02cc6634:
   (*(code *)*notCode)(param_2); */
  *(xunknown4 *)(param_1 + 0x80) = xVar5;
code_r0x02cc664c:
  /* WARNING: Subroutine does not return */
  FUN_29b025c();
}"#;

const SIGNATURE: &str = "private void AdvancePhase(IBeeWorld world)";

const DISPATCH_JSON: &str = r#"[
  {"blockAddress":"0x2cc6634","address":"0x2cc6648","interfaceName":"Game.Colony.Simulation.IBeeWorld","methodName":"OnCubeDelivered","slot":5},
  {"blockAddress":"0x2cc6608","address":"0x2cc6610","interfaceName":"Game.Colony.Simulation.IBeeWorld","methodName":"get_PryDuration","slot":0}
]"#;

const SWITCH_JSON: &str = r#"{"fieldOffset":120,"nullHandler":"0x29b025c","cases":[
    {"value":3,"assignedValue":4,"callAddress":"0x2cc6648"},
    {"value":0,"assignedValue":1,"callAddress":"0x2cc6610","returnFieldOffset":128}
]}"#;

const STRUCTURED: &str = "private void AdvancePhase(IBeeWorld world)
{
    // IL2CPP metadata setup is shown in Raw.
    switch (Phase)
    {
        case BeePhase.FlyingToCube:
            Phase = BeePhase.Prying;
            if (world == null) FUN_29b025c();
            PhaseTimer = world.get_PryDuration();
            break;

        case BeePhase.CarryingToHole:
            Phase = BeePhase.Done;
            if (world == null) FUN_29b025c();
            world.OnCubeDelivered(this);
            break;
    }
}";

/// The arguments of one `render` call, owned so tests can vary them.
#[derive(Clone, Default)]
struct Case {
    raw: String,
    signature: Option<String>,
    integers: BTreeMap<String, String>,
    floats: BTreeMap<String, String>,
    fields: BTreeMap<u64, Field>,
    names: BTreeMap<String, String>,
    calls: Vec<ResolvedCall>,
    switch: Option<ResolvedSwitch>,
    anchors: Vec<CodeAnchor>,
}

impl Case {
    fn new(raw: &str, signature: Option<&str>) -> Self {
        Self { raw: raw.to_owned(), signature: signature.map(str::to_owned), ..Self::default() }
    }

    fn rendered(&self) -> Rendered {
        render(&Input {
            raw: &self.raw,
            signature: self.signature.as_deref(),
            integer_parameters: &self.integers,
            float_parameters: &self.floats,
            fields: &self.fields,
            argument_names: &self.names,
            resolved_calls: &self.calls,
            resolved_switch: self.switch.as_ref(),
            anchors: &self.anchors,
        })
    }

    fn code(&self) -> String {
        self.rendered().code
    }
}

fn map(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs.iter().map(|(key, value)| ((*key).to_owned(), (*value).to_owned())).collect()
}

fn field(name: &str, ty: &str, byte_width: usize, enum_values: &[(i64, &str)]) -> Field {
    let enum_values = enum_values.iter().map(|(value, label)| (*value, (*label).to_owned())).collect();
    Field { name: name.to_owned(), ty: ty.to_owned(), byte_width, enum_values }
}

fn bee_fields() -> BTreeMap<u64, Field> {
    let phases = [(0, "FlyingToCube"), (1, "Prying"), (3, "CarryingToHole"), (4, "Done")];
    BTreeMap::from([
        (0x78, field("Phase", "Game.Colony.Simulation.BeePhase", 4, &phases)),
        (0x80, field("PhaseTimer", "float", 4, &[])),
    ])
}

fn anchor(line: usize, address: &str) -> CodeAnchor {
    CodeAnchor { line, addresses: vec![address.to_owned()] }
}

fn calls() -> Vec<ResolvedCall> {
    serde_json::from_str(DISPATCH_JSON).unwrap()
}

/// The dispatch calls with native argument counts, which allows rewriting them.
fn direct_calls() -> Vec<ResolvedCall> {
    let json = DISPATCH_JSON
        .replace(r#""slot":5"#, r#""slot":5,"directArgumentCount":1"#)
        .replace(r#""slot":0"#, r#""slot":0,"directArgumentCount":0"#);
    serde_json::from_str(&json).unwrap()
}

/// The first Swift fixture: an instance method with named fields and one named argument.
fn bee(raw: &str) -> Case {
    Case {
        integers: map(&[("x0", "param_2"), ("x1", "param_3")]),
        fields: bee_fields(),
        ..Case::new(raw, Some(SIGNATURE))
    }
}

fn dispatch(raw: &str, calls: Vec<ResolvedCall>) -> Case {
    Case {
        integers: map(&[("x0", "param_1"), ("x1", "param_2")]),
        fields: bee_fields(),
        names: map(&[("x1", "world")]),
        calls,
        ..Case::new(raw, Some(SIGNATURE))
    }
}

fn proven_switch(raw: &str, flow_json: &str) -> Case {
    Case { switch: Some(serde_json::from_str(flow_json).unwrap()), ..dispatch(raw, direct_calls()) }
}

#[test]
fn names_fields_and_enums_from_register_and_width_evidence() {
    let readable = Case { names: map(&[("x1", "world")]), ..bee(RAW) }.code();
    assert!(readable.starts_with(&format!("// {SIGNATURE}")));
    assert!(readable.contains("float4 param_1, int8 this, int8 *world"));
    assert!(readable.contains("if (this->Phase == BeePhase.CarryingToHole)"));
    assert!(readable.contains("this->Phase = BeePhase.Done;"));
    assert!(readable.contains("this->PhaseTimer = lastValue;"));
    assert!(readable.contains("/* WARNING: Kept param_2 and *(int4 *)(param_2 + 0x78). */"));
    assert!(readable.contains("if (world == (int8 *)0x0) FUN_29b025c();"));
    assert!(readable.contains("run(world, this,\"param_3\");"));
    assert!(readable.contains("*(int4 *)(this + 0x80), *(int8 *)(this + 0x78), param_1"));
}

#[test]
fn keeps_ambiguous_accesses_native() {
    let static_output = Case { signature: Some("private static void Run(IBeeWorld world)".to_owned()), ..bee(RAW) }.code();
    assert!(!static_output.contains("this->"));
    assert!(static_output.contains("int8 param_2"));

    let no_registers = Case { integers: BTreeMap::new(), ..bee(RAW) }.code();
    assert!(!no_registers.contains("this->"));

    let pointer_output = bee(&RAW.replace("int8 param_2", "int8 *param_2")).code();
    assert!(pointer_output.contains("*(int4 *)(this + 0x78)"));
    assert!(!pointer_output.contains("this->Phase"));

    let redefined_output = bee(&RAW.replace("  if (", "  param_2 = other;\n  if (")).code();
    assert!(!redefined_output.contains("this->"));
    assert!(redefined_output.contains("param_2 = other"));
}

#[test]
fn formats_symbol_only_methods_and_preserves_comments() {
    let symbol_only = Case::new(&format!("\n{RAW}\n"), None).code();
    assert!(symbol_only.starts_with("void Bee__AdvancePhase(float4 param_1, int8 param_2, int8 *param_3)\n{"));
    assert!(symbol_only.contains("/* WARNING: Kept param_2 and *(int4 *)(param_2 + 0x78). */"));
}

#[test]
fn annotates_unique_entry_calls_for_exact_labels() {
    let named = dispatch(RAW_DISPATCH, calls()).code();
    assert!(named.contains(concat!(
        "    /* WARNING: Could not recover jumptable */\n",
        "    /* Game.Colony.Simulation.IBeeWorld.OnCubeDelivered */\n",
        "    (*(code *)*pxVar1)(world, this, pxVar1[1]);",
    )));
    assert!(named.contains(concat!(
        "  /* Game.Colony.Simulation.IBeeWorld.get_PryDuration */\n",
        "  xVar5 = (*(code *)*pxVar1)(world, pxVar1[1]);",
    )));
    assert!(named.contains("/* WARNING: Subroutine does not return */"));
    assert!(named.contains("(*(code *)*notCode)(param_2); */"));
}

#[test]
fn leaves_calls_without_unique_evidence_unnamed() {
    let symbol_only = |raw: &str, calls: Vec<ResolvedCall>| Case { calls, ..Case::new(raw, None) }.code();

    let ambiguous = RAW_DISPATCH.replace("    return;", "    (*(code *)*pxVar2)(param_2);\n    return;");
    let ambiguous = symbol_only(&ambiguous, calls());
    assert!(!ambiguous.contains("OnCubeDelivered") && ambiguous.contains("get_PryDuration"));

    let duplicated = symbol_only(RAW_DISPATCH, vec![calls()[0].clone(), calls()[0].clone()]);
    assert!(!duplicated.contains("OnCubeDelivered"));

    let invalid_name = ResolvedCall { interface_name: "IBeeWorld*/void".to_owned(), ..calls()[1].clone() };
    assert!(!symbol_only(RAW_DISPATCH, vec![invalid_name]).contains("get_PryDuration"));

    let moved = symbol_only(&RAW_DISPATCH.replace("code_r0x02cc6608:", "code_r0x02cc6608:\n  other();"), calls());
    assert!(moved.contains("OnCubeDelivered") && !moved.contains("get_PryDuration"));
}

#[test]
fn rewrites_proven_direct_calls() {
    let direct = dispatch(RAW_DISPATCH, direct_calls()).code();
    assert!(direct.contains(concat!(
        "    /* WARNING: Could not recover jumptable */\n",
        "    world.OnCubeDelivered(this);\n",
        "    return;",
    )));
    assert!(direct.contains("xVar5 = world.get_PryDuration();"));
    assert!(direct.contains("(*(code *)*notCode)(param_2); */"));
    assert!(!direct.contains("pxVar1[1]"));

    let returned = RAW_DISPATCH.replace("xVar5 = (*(code *)*pxVar1)", "return (*(code *)*pxVar1)");
    assert!(dispatch(&returned, direct_calls()).code().contains("return world.get_PryDuration();"));
}

#[test]
fn comments_direct_calls_with_unsupported_arguments() {
    let unsupported = [
        "param_2,param_1,pxVar2[1]", // The final argument comes from another temporary.
        "param_2,pxVar1[1]",         // The printed argument count disagrees with the native evidence.
        "param_2,getBee(),pxVar1[1]", // No argument expression with effects can be rewritten.
        "param_2,param_1/* keep comment */,pxVar1[1]",
        "param_2,param_1,pxVar1[1] /* keep comment */",
    ];
    for arguments in unsupported {
        let fallback = dispatch(&RAW_DISPATCH.replace("param_2,param_1,pxVar1[1]", arguments), direct_calls()).code();
        assert!(fallback.contains("/* Game.Colony.Simulation.IBeeWorld.OnCubeDelivered */"), "{arguments}");
        assert!(!fallback.contains("world.OnCubeDelivered("), "{arguments}");
    }
}

#[test]
fn renders_the_compact_switch_only_with_matching_evidence() {
    let structured = proven_switch(RAW_DISPATCH, SWITCH_JSON).rendered();
    assert_eq!(structured.code, STRUCTURED);
    assert!(structured.structured_switch);

    let direct = dispatch(RAW_DISPATCH, direct_calls()).code();
    let no_bound_call = RAW_DISPATCH.replace("param_2,param_1,pxVar1[1]", "param_2,other(),pxVar1[1]");
    assert_eq!(proven_switch(&no_bound_call, SWITCH_JSON).code(), dispatch(&no_bound_call, direct_calls()).code());

    let unknown_field = SWITCH_JSON.replace(r#""returnFieldOffset":128"#, r#""returnFieldOffset":132"#);
    assert_eq!(proven_switch(RAW_DISPATCH, &unknown_field).code(), direct);

    let differing_null = SWITCH_JSON.replace("0x29b025c", "0x29b0260");
    assert_eq!(proven_switch(RAW_DISPATCH, &differing_null).code(), direct);

    let mut colliding = proven_switch(RAW_DISPATCH, SWITCH_JSON);
    colliding.fields.insert(0x80, field("Phase", "float", 4, &[]));
    assert!(!colliding.code().contains("switch (Phase)"));
}

#[test]
fn switch_uses_the_named_null_handler() {
    let raw = RAW_DISPATCH.replace("FUN_29b025c();", "il2cpp_codegen_raise_null_reference_exception();");
    let named = proven_switch(&raw, SWITCH_JSON).code();
    assert!(named.contains("if (world == null) il2cpp_codegen_raise_null_reference_exception();"));
}

#[test]
fn anchors_survive_formatting_and_comments() {
    let anchored_raw = RAW_DISPATCH.replace("\n{", "\n\n{");
    let delivery_line =
        anchored_raw.split('\n').position(|line| line.contains("(*(code *)*pxVar1)(param_2,param_1")).unwrap() + 1;
    let anchored = Case {
        fields: BTreeMap::new(),
        anchors: vec![anchor(delivery_line, "0x2cc6648")],
        ..dispatch(&anchored_raw, calls())
    }
    .rendered();
    assert!(!anchored.structured_switch);
    assert_eq!(anchored.anchors.len(), 1);
    let mapped: Vec<&str> = anchored.code.split('\n').collect();
    let mapped_delivery_line = anchored.anchors[0].line;
    assert!(mapped[mapped_delivery_line - 2].contains("IBeeWorld.OnCubeDelivered"));
    assert!(mapped[mapped_delivery_line - 1].contains("(world, this, pxVar1[1])"));
}

#[test]
fn anchors_inside_a_collapsed_field_access_are_dropped() {
    let multiline_field = "void Bee__Read(int8 param_1)\n{\n  *(int4 *)(param_1 +\n      0x78) = 4;\n  finish();\n}";
    let collapsed = Case {
        integers: map(&[("x0", "param_1")]),
        fields: bee_fields(),
        anchors: vec![anchor(4, "0x1004"), anchor(5, "0x1008")],
        ..Case::new(multiline_field, Some("private void Read()"))
    }
    .rendered();
    assert_eq!(collapsed.anchors.len(), 1);
    assert_eq!(collapsed.anchors[0].addresses, ["0x1008"]);
    assert!(collapsed.code.split('\n').nth(collapsed.anchors[0].line - 1).unwrap().contains("finish();"));
}

#[test]
fn structured_switch_binds_both_calls() {
    let anchored = Case { anchors: vec![anchor(3, "0x1000")], ..proven_switch(RAW_DISPATCH, SWITCH_JSON) }.rendered();
    assert_eq!(anchored.code, STRUCTURED);
    assert!(anchored.structured_switch);
    let switch_lines: Vec<&str> = anchored.code.split('\n').collect();
    let addresses: Vec<&[String]> = anchored.anchors.iter().map(|anchor| &anchor.addresses[..]).collect();
    assert_eq!(addresses, [["0x2cc6610"], ["0x2cc6648"]]);
    assert!(switch_lines[anchored.anchors[0].line - 1].contains("world.get_PryDuration()"));
    assert!(switch_lines[anchored.anchors[1].line - 1].contains("world.OnCubeDelivered(this)"));
}

#[test]
fn names_integer_and_float_parameters_and_float_literals() {
    let multi_raw = "void Bee__Configure(float4 param_1,int8 param_2,int4 param_3,int8 param_4)
{
  *(xunknown4 *)(param_2 + 0x80) = 0x3ec28f5c;
  *(int4 *)(param_2 + 0x18) = param_3;
  use(param_4, param_1);
}";
    let rendered = Case {
        integers: map(&[("x0", "param_2"), ("w1", "param_3"), ("x2", "param_4")]),
        floats: map(&[("s0", "param_1")]),
        fields: BTreeMap::from([(0x18, field("BaseId", "int", 4, &[])), (0x80, field("PhaseTimer", "float", 4, &[]))]),
        names: map(&[("w1", "id"), ("s0", "speed"), ("x2", "world")]),
        ..Case::new(multi_raw, Some("public void Configure(int id, float speed, IBeeWorld world)"))
    }
    .code();
    assert!(rendered.contains("float4 speed, int8 this, int4 id, int8 world"));
    assert!(rendered.contains("this->PhaseTimer = 0.38f;"));
    assert!(rendered.contains("this->BaseId = id;"));
    assert!(rendered.contains("use(world, speed);"));
}

#[test]
fn rewrites_multi_argument_interface_calls() {
    let raw = "void Caller(int8 param_1,int8 param_2,int8 param_3)
{
code_r0x02cc6634:
  (*(code *)*pxVar1)(param_1,param_2,param_3,pxVar1[1]);
}";
    let call = ResolvedCall {
        block_address: "0x2cc6634".to_owned(),
        address: "0x2cc6648".to_owned(),
        interface_name: "Game.IBeeWorld".to_owned(),
        method_name: "Move".to_owned(),
        slot: 2,
        direct_argument_count: Some(2),
    };
    assert!(Case { calls: vec![call], ..Case::new(raw, None) }.code().contains("param_1.Move(param_2, param_3);"));
}

#[test]
fn float_literals_print_as_swift_describes_them() {
    let decoded = |literal| decode_float_hex_literal(literal);
    assert_eq!(decoded("0x3ec28f5c").as_deref(), Some("0.38f"));
    assert_eq!(decoded("0x42200000").as_deref(), Some("40.0f"));
    assert_eq!(decoded("0X38d1b717").as_deref(), Some("0.0001f"));
    assert_eq!(decoded("0xbf19999a").as_deref(), Some("-0.6f"));
    assert_eq!(decoded("0x4b800000").as_deref(), Some("16777216.0f"));
    // Exactly 3.45703125 and 0.20703125: Swift breaks the tie towards the even digit.
    assert_eq!(decoded("0x405d4000").as_deref(), Some("3.4570312f"));
    assert_eq!(decoded("0xbe540000").as_deref(), Some("-0.20703125f"));
    assert_eq!(decoded("0x41a55000").as_deref(), Some("20.664062f"));
    // Swift prints 16777218 as 1.6777218e+07 and 1e9 as 1e+09, which the formatter rejects.
    assert_eq!(decoded("0x4b800001"), None);
    assert_eq!(decoded("0x4e6e6b28"), None);
    assert_eq!(decoded("0x38d1b716"), None);
    assert_eq!(decoded("0x0"), None);
    assert_eq!(decoded("1052266988"), None);
    assert_eq!(decoded("-0x3ec28f5c"), None);
}

#[test]
fn identifiers_follow_icu_dollar() {
    for name in ["a", "_a1", "a\n", "a\r\n", "a\r", "a\u{0B}", "a\u{85}", "a\u{2028}"] {
        assert!(icu::is_identifier(name), "{name:?}");
    }
    for name in ["", "1a", "a b", "a\n\n", "a\n\r", "\n", "é", "a\u{301}"] {
        assert!(!icu::is_identifier(name), "{name:?}");
    }
}

#[test]
fn protected_text_follows_icu_dollar() {
    let ranges = |text| icu::protected_ranges(text).into_iter().map(|range| (range.start, range.end)).collect::<Vec<_>>();
    assert_eq!(ranges("x /* abc\n"), [(2, 8)]);
    assert_eq!(ranges("x /* abc\r\n"), [(2, 8)]);
    assert_eq!(ranges("x /* abc\n\n"), [(2, 9)]);
    assert_eq!(ranges("x /*/ abc\ny"), [(2, 11)]);
    assert_eq!(ranges("a /* b */ \"c\\\"d\" 'e' // f\ng \"open"), [(2, 9), (10, 16), (17, 20), (21, 25)]);
}

#[test]
fn word_boundaries_follow_icu() {
    // Offsets are UTF-8 here; Swift reports the same matches at UTF-16 offsets 2 and 15.
    let text = "-\u{301}x y\u{301}x x\u{301} x\u{200B} \u{200B}x x\u{AD}";
    assert_eq!(icu::token_starts(text, "x"), [3, 22]);
    assert!(!icu::has_token("code\u{200B}", "code") && icu::has_token("code(", "code"));
    assert!(icu::has_token("a param_1,b", "param_1") && !icu::has_token("a param_12", "param_1"));
}

#[test]
fn detects_modified_parameters() {
    for code in ["p = 1", "p\t+= 1", "p <<= 2", "p >>= 2", "p++", "p --", "++p", "-- p", "f(&p)", "a & p", "p|=1"] {
        assert!(icu::is_modified("p", code), "{code}");
    }
    for code in ["p == 1", "q = p", "a && p", "p <= 1", "p >= 1", "p != 1", "pp = 1", "p < < = 1", "*p"] {
        assert!(!icu::is_modified("p", code), "{code}");
    }
}

#[test]
fn trims_like_foundation() {
    assert_eq!(icu::trim("\u{200B}\u{3000}\r\n a\u{200B}b \u{85}\u{2029}\t"), "a\u{200B}b");
}

#[test]
fn renders_non_ascii_text_without_splitting_characters() {
    let raw = "void Ünïcode(int8 param_1,int8 param_2)\n\n{\n  log(\"héllo, wörld 🎉\",param_2); // ünïcode, 日本語  \n  \
               *(int4 *)(param_1 + 0x78) = 4; /* 🎉,x */\ncode_r0x02cc6634:\n  (*(code *)*pxVar1)(param_2,pxVar1[1]);\n}";
    let call = ResolvedCall { direct_argument_count: Some(0), ..calls()[0].clone() };
    let rendered = Case {
        integers: map(&[("x0", "param_1"), ("x1", "param_2")]),
        fields: bee_fields(),
        names: map(&[("x1", "wörld")]),
        calls: vec![call],
        anchors: vec![anchor(4, "0x10"), anchor(7, "0x2cc6648")],
        ..Case::new(raw, Some("public void Ünïcode(Wörld wörld)"))
    }
    .rendered();
    assert_eq!(
        rendered.code,
        "// public void Ünïcode(Wörld wörld)\n\nvoid Ünïcode(int8 this, int8 param_2)\n{\n  log(\"héllo, wörld 🎉\", param_2); \
         // ünïcode, 日本語  \n  this->Phase = BeePhase.Done; /* 🎉,x */\ncode_r0x02cc6634:\n  param_2.OnCubeDelivered();\n}"
    );
    assert_eq!(rendered.anchors, [anchor(5, "0x10"), anchor(8, "0x2cc6648")]);
}

/// Every bit pattern in and just around the accepted range, with both signs, formatted and
/// hashed in the order a Swift program running the original `decodeFloatHexLiteral` used:
/// FNV-1a over the result (nothing for `nil`) and a line feed per pattern, in chunks of
/// 2^22 patterns, then FNV-1a over the chunk hashes as little-endian bytes.
#[test]
#[ignore = "formats 725 million floats; run with `--release -- --ignored`"]
fn float_literals_match_swift_over_the_whole_range() {
    const SWIFT_HASH: u64 = 0xde39_f0a9_4dea_798d;
    const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const LOW: u32 = 0x38d1_b700;
    const HIGH: u32 = 0x4e6e_6b40;
    const STEP: u32 = 1 << 22;
    fn fnv(hash: u64, bytes: &[u8]) -> u64 {
        bytes.iter().fold(hash, |hash, byte| (hash ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3))
    }
    let chunk = |start: u32| {
        let (sign, first) = (start & 0x8000_0000, start & 0x7fff_ffff);
        (first..=HIGH.min(first + (STEP - 1))).fold(FNV_OFFSET, |hash, bits| {
            let text = decode_float_hex_literal(&format!("0x{:x}", sign | bits)).unwrap_or_default();
            fnv(fnv(hash, text.as_bytes()), b"\n")
        })
    };
    let starts: Vec<u32> =
        [0, 0x8000_0000].iter().flat_map(|sign| (LOW..=HIGH).step_by(STEP as usize).map(move |first| sign | first)).collect();
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let hashes: Vec<u64> = std::thread::scope(|scope| {
        let parts: Vec<_> = starts
            .chunks(starts.len().div_ceil(workers))
            .map(|part| scope.spawn(move || part.iter().map(|start| chunk(*start)).collect::<Vec<_>>()))
            .collect();
        parts.into_iter().flat_map(|part| part.join().unwrap()).collect()
    });
    let total = hashes.iter().fold(FNV_OFFSET, |hash, part| fnv(hash, &part.to_le_bytes()));
    assert_eq!(total, SWIFT_HASH);
}
