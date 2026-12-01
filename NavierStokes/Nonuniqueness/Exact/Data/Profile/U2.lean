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
# The array `u2` of the profile of the November data

## Motivation

Which numbers, exactly, are the coefficients of the approximate self-similar profile `(Ū, P̄)` that
the computation of arXiv:2509.25116v3 reads from `UP.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/UP.mat", 2; domain="frequency")`
(`src/My_Vector.jl`), which is boundary set 2 of their loader. This module has its array `u2`,
245350 binary64 numbers. Each array is kept as the words of its numbers: one text line of 16
hexadecimal digits for the 64 bits of each number, row by row, in a file next to this module.
`pinned_hex%` of SymLean embeds a text as one literal for each row, and it fails unless the text has
the length and the SHA-256 digest that are written here. So the module names the bytes it was built
from, nothing is rounded and no decimal is read. A stored slot is the word with its top bit flipped;
`word` of `Layout.lean` flips it back.

## Main results

* Definitions and one kind of check (one example, the stored numbers of the authors).
* `u2`: the rows of the table.
* `u2_corners`: the kernel reads the four corner words of the table, and they are the words of the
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

/-- The rows of `u2` of `UP.mat`, 701 rows of 350 words: the polar component of the velocity, on the
family X with the angular factor `-S_l'`. Entry `(m, l)` is the coefficient of `sin((2m+1) β)` times
`-d/dθ P_{2l+2}(cos θ)`, as the authors' loader reads the file. The loader replaces these stored
coefficients by the divergence-free ones that it computes from `u1` (`set_div_free!`); every
notebook loads the file that way, so the computation of the paper does not read the stored `u2`
coefficients. In the paper: (5.15), (5.17) and (5.18), where entry `(m, l)` is `-B^{U,X}_{m+1,l+1}`,
the coefficient of `X_{2l+2}` with the other sign, and `M + 1` rows are needed. -/
def u2 : ℕ → ℕ :=
  pinned_hex% 64 350 245350 4170950
    "4b1d141a384efd3b48746573df2bd50af65ac3abc65b9d7c79e000441105ebe2"
    (include_str "u2.hex")

/-- The four corner words of `u2`, read by the kernel, are those of the text file. -/
theorem u2_corners : corners u2 701 350 =
    [0x40084b317f80aed9, 0xbbe64413b3be8c1e, 0x3d744917552722bf, 0xbc036da1dfe9d431] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.Profile
