/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Cert.Shard
public meta import CAS.Cert.Shard
public import NavierStokes.Nonuniqueness.Exact.Data.Layout
import CAS.Numerics.Tactic

/-!
# The array `p` of the profile of the November data

## Motivation

Which numbers, exactly, are the coefficients of the approximate self-similar profile `(Ū, P̄)` that
the computation of arXiv:2509.25116v3 reads from `UP.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/UP.mat", 2; domain="frequency")`
(`src/My_Vector.jl`), which is boundary set 2 of their loader. This module has its array `p`, 245000
binary64 numbers. Each array is kept as the words of its numbers: one text line of 16 hexadecimal
digits for the 64 bits of each number, row by row, in a file next to this module. `pinned_hex%` of
SymLean embeds a text as one literal for each row, and it fails unless the text has the length and
the SHA-256 digest that are written here. So the module names the bytes it was built from, nothing
is rounded and no decimal is read. A stored slot is the word with its top bit flipped; `word` of
`Layout.lean` flips it back.

## Main results

* Definitions and one kind of check (one example, the stored numbers of the authors).
* `p`: the rows of the table.
* `p_corners`: the kernel reads the four corner words of the table, and they are the words of the
  text file.

## Relations

`Layout.lean` says how a word is read from a row (`word`, `corners`). `Profile.lean` joins the four
arrays of the profile into `Profile.field`. `Profile/provenance.json` records the source file with
its SHA-256, the digests of the text files, the bases and the equations of the paper. `Samples.lean`
reads entries of these tables.

## What stays open

These are literals: no residual of the profile is bounded here. That the text files hold the numbers
of the authors' file is checked outside the build, by `Computation/Exact/check-data.py`, which also
compares the words that the kernel reads with the MAT file. The bases named in the docstrings are
how the authors' loader reads the arrays; no definition here uses them.

Written by `Computation/Exact/data-modules.py` from `provenance.json`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data.Profile

/-- The rows of `p` of `UP.mat`, 700 rows of 350 words: the pressure. Entry `(m, l)` is the
coefficient of `cos((2m+1) β)` times `cos(2l θ)`, as the authors' loader reads the file. In the
paper: Section 5.5, the pressure `P̂` of the compactified equations. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 350 245000 4165000
    "4d7e26b6bbcea777406b93dcfcd185b1664fdb9da1449147eac5c8f078430f78"
    (include_str "p.hex")

/-- The four corner words of `p`, read by the kernel, are those of the text file. -/
theorem p_corners : corners p 700 350 =
    [0x4007814dc947f846, 0xbc4fe2a0f4229b1a, 0xbdbf2739e0fa796f, 0x3c549eaddf3025a9] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.Profile
