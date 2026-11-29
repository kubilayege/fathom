//! Keeps instruction anchors on the right line while the text above and around them changes.

use std::ops::Range;

use crate::CodeAnchor;
use crate::icu::line_breaks;

pub(crate) struct AnchorLines {
    pub(crate) anchors: Vec<CodeAnchor>,
}

impl AnchorLines {
    pub(crate) fn is_empty(&self) -> bool {
        self.anchors.is_empty()
    }

    /// Replaces `removing` lines starting at `line` with `adding` lines. Anchors on a
    /// removed line are dropped and later anchors shift.
    pub(crate) fn replace_at(&mut self, line: usize, removing: usize, adding: usize) {
        if self.anchors.is_empty() || (removing == 0 && adding == 0) {
            return;
        }
        self.anchors.retain_mut(|anchor| {
            if anchor.line < line {
                return true;
            }
            if anchor.line - line < removing {
                return false;
            }
            anchor.line = anchor.line + adding - removing;
            true
        });
    }

    /// Records that `range` of `original`, whose first line is `starting_at`, became
    /// `replacement`. Edits that stay on one line leave the anchors alone.
    pub(crate) fn replace_in(&mut self, original: &str, range: Range<usize>, replacement: &str, starting_at: usize) {
        if self.anchors.is_empty() {
            return;
        }
        let removed = line_breaks(&original[range.clone()]);
        let added = line_breaks(replacement);
        if removed != 0 || added != 0 {
            // A line-level anchor cannot locate its token inside a multiline replacement.
            self.replace_at(starting_at + line_breaks(&original[..range.start]), removed + 1, added + 1);
        }
    }
}
