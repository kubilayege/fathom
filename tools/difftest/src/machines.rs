//! Checks the iterators written as `yield`: the lifted `MoveNext` and the one
//! the compiler made from the C# run call after call from the first state, and
//! have to return the same, make the same calls and leave the same behind.
//! Their states and fields are their own, so only what others see counts.

use crate::il::{Interp, Stop};
use crate::native::{End, Event, Outcome};
use crate::resolve::Resolver;
use crate::world::*;
use fathom_il2cpp::metadata::Metadata;
use fathom_il2cpp::registration::TypeUse;

/// Times `MoveNext` is called: loops may never end.
const CALLS: usize = 12;

/// An iterator's class, its `MoveNext` and its `<>2__current`.
#[derive(Clone, Copy)]
pub struct Iterator {
    pub class: u32,
    pub move_next: u32,
    current: u32,
}

/// The iterator `class` is.
pub fn iterator(metadata: &Metadata, class: u32) -> Option<Iterator> {
    let d = metadata.type_def(class)?;
    if !d.name.starts_with('<') || !d.name.contains(">d") {
        return None;
    }
    let current = (0..u32::from(d.field_count)).find(|&f| {
        metadata
            .field(d.field_start + f)
            .is_some_and(|f| f.name == "<>2__current")
    })?;
    let move_next = (d.method_start..d.method_start + u32::from(d.method_count))
        .find(|&m| metadata.method(m).is_some_and(|m| m.name == "MoveNext"))?;
    Some(Iterator {
        class,
        move_next,
        current,
    })
}

/// The state machine as the iterator method leaves it.
fn start(w: &mut World, r: &Resolver, it: Iterator, seed: u64) -> Result<u64, String> {
    w.reset();
    let ty = r.def_ty(it.class);
    let d = w.metadata.type_def(it.class).ok_or("type")?;
    let l = w.layouts().of(&ty).ok_or("layout")?;
    let mut rng = Rng::new(&[seed, u64::from(it.move_next), 5]);
    let class = w.class(&ty);
    let mut values = Vec::new();
    for (f, offset, ty) in &l.fields {
        let name = w.metadata.field(d.field_start + f).map_or("", |f| f.name);
        // A local function's machine starts from its closure.
        if name == "<>4__this"
            && let Some((def, _)) = w.def_and_args(ty)
            && r.extra_size(def) > 0
        {
            return Err("its closure keeps other variables".into());
        }
        let value = match name {
            "<>4__this" => w
                .object_of(ty, 4, &mut rng, Arena::Test)
                .to_le_bytes()
                .to_vec(),
            // Its own: the state, `Current`, locals. All start as nothing.
            _ if name.starts_with('<') => continue,
            _ => w.make(ty, 3, &mut rng, Arena::Test),
        };
        values.push((u64::from(*offset), value));
    }
    w.record();
    // Room for what only the recompiled class keeps, in both runs.
    let size = u64::from(l.size).div_ceil(16) * 16 + r.extra_size(it.class);
    let o = w.allocate(size);
    w.write(o, &class.to_le_bytes());
    for (offset, value) in values {
        w.write(o + offset, &value);
    }
    match w.fault.take() {
        Some(f) => Err(f),
        None => Ok(o),
    }
}

/// Calls `MoveNext` until it says there is no more.
fn drive(i: &mut Interp, it: Iterator, o: u64) -> Result<(), Stop> {
    let l = i.w.layouts().of(&i.r.def_ty(it.class));
    let (offset, ty) = l
        .and_then(|l| {
            let f = l.fields.iter().find(|f| f.0 == it.current)?;
            Some((u64::from(f.1), f.2.clone()))
        })
        .ok_or_else(|| Stop::Unclear("no Current".into()))?;
    let u: TypeUse = plain(i.w.normal(&ty));
    let size = i.w.size(&u.ty).unwrap_or(8);
    let callee = Callee {
        method: it.move_next,
        class_args: Vec::new(),
        method_args: Vec::new(),
    };
    i.machine = Some(it.class);
    for _ in 0..CALLS {
        let more = i.run(&callee, vec![o.to_le_bytes().to_vec()])? != [0];
        let current = i.w.read(o + offset, size).unwrap_or(&[]).to_vec();
        i.moved(more, current, &u)?;
        if !more {
            break;
        }
    }
    Ok(())
}

/// Runs both on what `seed` makes; says how many calls and returns agreed.
pub fn trial<'a>(
    w: &mut World<'a>,
    lifted: &Resolver<'a>,
    recompiled: &Resolver<'a>,
    it: Iterator,
    seed: u64,
) -> Result<usize, Stop> {
    let nothing = Outcome {
        events: Vec::new(),
        end: End::Return,
        value: Vec::new(),
        state: Default::default(),
        allocated: Vec::new(),
    };
    // The recompiled class has room for the lifted one's fields too.
    let o = start(w, recompiled, it, seed).map_err(Stop::Unclear)?;
    // `--mutate` asks about the recompiled body alone.
    let watch = w.watch.take();
    let mut i = Interp::new(w, lifted, &nothing, seed);
    i.log = Some(Vec::new());
    let end = match drive(&mut i, it, o) {
        Ok(()) => End::Return,
        Err(Stop::End(e)) => e,
        Err(Stop::Unclear(why)) => End::Cut(why),
        Err(Stop::Wrong(why)) => End::Cut(format!("lifted, {why}")),
        Err(Stop::Hint(..)) => End::Cut("hint".into()),
    };
    let events: Vec<Event> = i.log.take().unwrap_or_default();
    let state = i.state();
    let there = Outcome {
        events,
        end,
        value: Vec::new(),
        state,
        allocated: w.allocated.clone(),
    };
    w.watch = watch;
    let o = start(w, recompiled, it, seed).map_err(Stop::Unclear)?;
    let mut i = Interp::new(w, recompiled, &there, seed);
    let ended = match drive(&mut i, it, o) {
        Ok(()) => End::Return,
        Err(Stop::End(e)) => e,
        Err(other) => return Err(other),
    };
    crate::same_end(&mut i, &ended)?;
    Ok(there.events.len())
}
