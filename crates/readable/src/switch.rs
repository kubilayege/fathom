//! The compact `switch` listing for a proven two-case state dispatch.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::LazyLock;

use fancy_regex::Regex;

use crate::calls::{code_address, valid_interface_name};
use crate::fields::{is_float_type, last_component};
use crate::icu::{is_identifier, protected_ranges, regex};
use crate::{CodeAnchor, Field, Rendered, ResolvedCall, ResolvedSwitch};

/// `<modifiers> void Name(Type receiver)`. The tail stands for ICU's `$`, which also
/// matches before one final line terminator.
static SWITCH_SIGNATURE: LazyLock<Regex> = LazyLock::new(|| {
    let identifier = "[A-Za-z_][A-Za-z_0-9]*";
    regex(&format!(
        r"\A(?:(?:public|private|protected|internal|virtual|override|sealed|new) )+void {identifier}\(({identifier}(?:\.{identifier})*) ({identifier})\)(?:\r\n|[\n\x0B\x0C\r\x{{85}}\x{{2028}}\x{{2029}}])?\z"
    ))
});

pub(crate) fn render_switch(
    flow: &ResolvedSwitch,
    signature: &str,
    receiver: &str,
    fields: &BTreeMap<u64, Field>,
    calls: &[ResolvedCall],
    named_body: &str,
) -> Option<Rendered> {
    // The native proof accounts for the entire method. Metadata supplies names only
    // after both case effects can be represented with the managed receiver and fields.
    let [first, second] = flow.cases.as_slice() else { return None };
    if calls.len() != 2 || first.value == second.value {
        return None;
    }
    let declaration = SWITCH_SIGNATURE.captures(signature).ok().flatten()?;
    let receiver_type = declaration.get(1)?.as_str();
    if declaration.get(2)?.as_str() != receiver {
        return None;
    }
    let state = fields.get(&flow.field_offset)?;
    if state.byte_width != 4
        || !is_identifier(&state.name)
        || state.name == receiver
        || !valid_interface_name(&state.ty)
    {
        return None;
    }
    let enum_type = last_component(&state.ty)?;
    if enum_type == receiver || enum_type == state.name {
        return None;
    }
    let null_address = code_address(&flow.null_handler)?;

    let mut code = String::with_capacity(named_body.len());
    let mut cursor = 0;
    for range in protected_ranges(named_body) {
        code.push_str(&named_body[cursor..range.start]);
        code.push(' ');
        cursor = range.end;
    }
    code.push_str(&named_body[cursor..]);

    let default_helper = format!("FUN_{null_address:x}");
    let named_helper = "il2cpp_codegen_raise_null_reference_exception";
    let helper = if code.contains(&format!("{named_helper}();")) {
        named_helper
    } else if code.contains(&format!("{default_helper}();")) {
        &default_helper
    } else {
        return None;
    };

    let mut calls_by_address: HashMap<u64, Vec<&ResolvedCall>> = HashMap::new();
    for call in calls {
        if let Some(address) = code_address(&call.address) {
            calls_by_address.entry(address).or_default().push(call);
        }
    }
    let mut used_calls = HashSet::new();
    let mut has_return_field = false;
    let mut lines = vec![
        signature.to_owned(),
        "{".to_owned(),
        "    // IL2CPP metadata setup is shown in Raw.".to_owned(),
        format!("    switch ({})", state.name),
        "    {".to_owned(),
    ];
    let mut anchors = Vec::new();
    let ordered = if first.value < second.value { [first, second] } else { [second, first] };
    for (index, branch) in ordered.into_iter().enumerate() {
        let label = state.enum_values.get(&i64::from(branch.value)).filter(|label| is_identifier(label))?;
        let assigned = state.enum_values.get(&i64::from(branch.assigned_value)).filter(|label| is_identifier(label))?;
        let address = code_address(&branch.call_address).filter(|address| used_calls.insert(*address))?;
        let [call] = calls_by_address.get(&address)?.as_slice() else { return None };
        if !valid_interface_name(&call.interface_name)
            || !is_identifier(&call.method_name)
            || (receiver_type != call.interface_name && Some(receiver_type) != last_component(&call.interface_name))
        {
            return None;
        }

        let invocation;
        let effect;
        if let Some(offset) = branch.return_field_offset {
            if has_return_field || call.direct_argument_count != Some(0) {
                return None;
            }
            let field = fields.get(&offset)?;
            if field.byte_width != 4
                || !is_identifier(&field.name)
                || field.name == state.name
                || field.name == receiver
                || field.name == enum_type
                || !is_float_type(&field.ty)
            {
                return None;
            }
            has_return_field = true;
            invocation = format!("{receiver}.{}()", call.method_name);
            effect = format!("{} = {invocation};", field.name);
        } else {
            if call.direct_argument_count != Some(1) {
                return None;
            }
            invocation = format!("{receiver}.{}(this)", call.method_name);
            effect = format!("{invocation};");
        }
        if !code.contains(&format!("{invocation};")) {
            return None;
        }
        if index > 0 {
            lines.push(String::new());
        }
        anchors.push(CodeAnchor { line: lines.len() + 4, addresses: vec![call.address.clone()] });
        lines.extend([
            format!("        case {enum_type}.{label}:"),
            format!("            {} = {enum_type}.{assigned};", state.name),
            format!("            if ({receiver} == null) {helper}();"),
            format!("            {effect}"),
            "            break;".to_owned(),
        ]);
    }
    if !has_return_field {
        return None;
    }
    lines.extend(["    }".to_owned(), "}".to_owned()]);
    Some(Rendered { code: lines.join("\n"), anchors, structured_switch: true })
}
