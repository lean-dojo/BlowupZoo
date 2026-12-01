/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Data.Profile.U1
public import NavierStokes.Nonuniqueness.Exact.Data.Profile.U2
public import NavierStokes.Nonuniqueness.Exact.Data.Profile.U3
public import NavierStokes.Nonuniqueness.Exact.Data.Profile.P
import CAS.Numerics.Tactic

/-!
# The profile of the November data

## Motivation

Which numbers, exactly, are the coefficients of the approximate self-similar profile `(Ū, P̄)` that
the computation of arXiv:2509.25116v3 reads from `UP.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/UP.mat", 2; domain="frequency")`
(`src/My_Vector.jl`), which is boundary set 2 of their loader. Its four arrays have 700 radial and
350 angular modes, 980350 binary64 numbers in all, too many for one module to embed in a minute. So
each array has a module of its own, and this module joins them into one `Field`, the form in which
the other fields of the data are stated.

## Main results

* Definitions and one check (one example, the stored numbers of the authors).
* `scale`: the word of `scl_fac`.
* `field`: the four tables with their sizes and the scale, as a `Field`.
* `field_corners`: the kernel reads the sixteen corner words of the four tables, and they are the
  words of the text files.

## Relations

`Profile/U1.lean`, `Profile/U2.lean`, `Profile/U3.lean` and `Profile/P.lean` embed the arrays as
`Profile.u1`, `Profile.u2`, `Profile.u3` and `Profile.p`, each with the corner words of its table;
`field_corners` is the same sixteen words read through the `Field`. `Profile/provenance.json`
records the source file with its SHA-256, the digests of the text files, the bases and the equations
of the paper. `Samples.lean` reads the scale.

## What stays open

These are literals: no residual of the profile is bounded here. That the text files hold the numbers
of the authors' file is checked outside the build, by `Computation/Exact/check-data.py`, which also
compares the words that the kernel reads with the MAT file. The bases named in the docstrings are
how the authors' loader reads the arrays; no definition here uses them.

Written by `Computation/Exact/data-modules.py` from `provenance.json`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data.Profile

/-- The binary64 word of `scl_fac` of `UP.mat`, the number `22.0`: the scale `κ` of the radius `κ
tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The profile of `UP.mat`: its four tables, with 700 radial and 350 angular modes and the scale of
the file. -/
def field : Field := ⟨700, 350, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the profile, read by the kernel through the `Field`, are those of
the text files. -/
theorem field_corners : field.corners =
    [0xc02e953a9918dfd8, 0x3d04db7bbae60d4c, 0xbd16419017352d70, 0x3caa999a2111a506,
    0x40084b317f80aed9, 0xbbe64413b3be8c1e, 0x3d744917552722bf, 0xbc036da1dfe9d431,
    0x4021822647c4d3b2, 0xbbc2fea2572733df, 0xbc9b59b3c79e84f2, 0xbb7daccf9c7b1d18,
    0x4007814dc947f846, 0xbc4fe2a0f4229b1a, 0xbdbf2739e0fa796f, 0x3c549eaddf3025a9] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.Profile
