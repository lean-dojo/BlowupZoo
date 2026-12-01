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
# The array `u3` of the profile of the November data

## Motivation

Which numbers, exactly, are the coefficients of the approximate self-similar profile `(Ū, P̄)` that
the computation of arXiv:2509.25116v3 reads from `UP.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/UP.mat", 2; domain="frequency")`
(`src/My_Vector.jl`), which is boundary set 2 of their loader. This module has its array `u3`,
245000 binary64 numbers. Each array is kept as the words of its numbers: one text line of 16
hexadecimal digits for the 64 bits of each number, row by row, in a file next to this module.
`pinned_hex%` of SymLean embeds a text as one literal for each row, and it fails unless the text has
the length and the SHA-256 digest that are written here. So the module names the bytes it was built
from, nothing is rounded and no decimal is read. A stored slot is the word with its top bit flipped;
`word` of `Layout.lean` flips it back.

## Main results

* Definitions and one kind of check (one example, the stored numbers of the authors).
* `u3`: the rows of the table.
* `u3_corners`: the kernel reads the four corner words of the table, and they are the words of the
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

/-- The rows of `u3` of `UP.mat`, 700 rows of 350 words: the azimuthal component of the velocity,
the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of `sin((2m+1) β)`
times `sin((2l+1) θ)`, as the authors' loader reads the file. In the paper: (5.15), which expands
the azimuthal component in `Z_1`, `Z_3` and so on; the table has the sine basis of the same span. -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 350 245000 4165000
    "84eafd4b2310076faef2e7ba154ec97b2d82fbd5445965bdaee77f7165cd1a2b"
    (include_str "u3.hex")

/-- The four corner words of `u3`, read by the kernel, are those of the text file. -/
theorem u3_corners : corners u3 700 350 =
    [0x4021822647c4d3b2, 0xbbc2fea2572733df, 0xbc9b59b3c79e84f2, 0xbb7daccf9c7b1d18] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.Profile
