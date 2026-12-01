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
# The auxiliary field of the November data

## Motivation

Which numbers, exactly, are the coefficients of the trial field `w̄` behind the bound on `M₅ᵛ` that
the computation of arXiv:2509.25116v3 reads from `up_w.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/up_w.mat", 1)` (`src/My_Vector.jl`),
which is boundary set 1 of their loader. This module has its arrays `u1`, `u2`, `u3`, `p`, 180150
binary64 numbers in all. Each array is kept as the words of its numbers: one text line of 16
hexadecimal digits for the 64 bits of each number, row by row, in a file next to this module.
`pinned_hex%` of SymLean embeds a text as one literal for each row, and it fails unless the text has
the length and the SHA-256 digest that are written here. So the module names the bytes it was built
from, nothing is rounded and no decimal is read. A stored slot is the word with its top bit flipped;
`word` of `Layout.lean` flips it back.

## Main results

* Definitions and one kind of check (one example, the stored numbers of the authors).
* `u1`, `u2`, `u3`, `p`: the rows of the tables.
* `scale`, `multiplier`, `eta`, `alpha`, `multiplierWeight`: the words of the scalars of the file.
* `field`: the four tables with their sizes and the scale, as a `Field`.
* `field_corners`: the kernel reads the sixteen corner words of the four tables, and they are the
  words of the text files.

## Relations

`Layout.lean` says how a word is read from a row (`word`, `corners`, `Field`).
`Auxiliary/provenance.json` records the source file with its SHA-256, the digests of the text files,
the bases and the equations of the paper. `Samples.lean` reads entries of these tables.

## What stays open

These are literals: neither the energy of the trial field nor its residual is bounded here. That the
text files hold the numbers of the authors' file is checked outside the build, by
`Computation/Exact/check-data.py`, which also compares the words that the kernel reads with the MAT
file. The bases named in the docstrings are how the authors' loader reads the arrays; no definition
here uses them.

Written by `Computation/Exact/data-modules.py` from `provenance.json`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data.Auxiliary

/-- The rows of `u1` of `up_w.mat`, 300 rows of 150 words: the radial component of the velocity, on
the family Y of the vector spherical harmonics. Entry `(m, l)` is the coefficient of `sin((2m+2) β)`
times `P_{2l+1}(cos θ)`, except in column `0`, where the radial factor is `cos((2m+1) β)`, as the
authors' loader reads the file. In the paper: (4.50) and (4.51), the trial `w̄` of the bound on
`M_5^v`, (4.87). -/
def u1 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "83da282ad839a8b59d422771671e89a12006c80eeb2b78254a6789a25c1515a1"
    (include_str "Auxiliary/u1.hex")

/-- The rows of `u2` of `up_w.mat`, 301 rows of 150 words: the polar component of the velocity, on
the family X with the angular factor `-S_l'`. Entry `(m, l)` is the coefficient of `sin((2m+2) β)`
times `-d/dθ P_{2l+1}(cos θ)`, except in column `0`, where the radial factor is `cos((2m+1) β)`, as
the authors' loader reads the file. The loader replaces these stored coefficients by the
divergence-free ones that it computes from `u1` (`set_div_free!`); every notebook loads the file
that way, so the computation of the paper does not read the stored `u2` coefficients. In the paper:
(4.50) and (4.51), the trial `w̄` of the bound on `M_5^v`, (4.87). -/
def u2 : ℕ → ℕ :=
  pinned_hex% 64 150 45150 767550
    "d110c4f0ec171efa87e37f78ea702ef545ff90c7c5c89dc869356211af813469"
    (include_str "Auxiliary/u2.hex")

/-- The rows of `u3` of `up_w.mat`, 300 rows of 150 words: the azimuthal component of the velocity,
the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of `sin((2m+2) β)`
times `sin((2l+2) θ)`, as the authors' loader reads the file. In the paper: (4.50) and (4.51), the
trial `w̄` of the bound on `M_5^v`, (4.87). -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "ed446bb7473c5250946ea2c7dd2b3e111283b46e50646e79b51f696a9b1b0e6a"
    (include_str "Auxiliary/u3.hex")

/-- The rows of `p` of `up_w.mat`, 300 rows of 150 words: the pressure. Entry `(m, l)` is the
coefficient of `sin((2m+2) β)` times `cos((2l+1) θ)`, as the authors' loader reads the file. In the
paper: (4.50), the pressure of the auxiliary trial. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "3261788e8dce5a16b94c36bc8b08570aee704eacaa77d0f483d73ceac78674bc"
    (include_str "Auxiliary/p.hex")

/-- The binary64 word of `scl_fac` of `up_w.mat`, the number `22.0`: the scale `κ` of the radius `κ
tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The binary64 word of `lambda` of `up_w.mat`, the number `-2.522211673781589`: the multiplier of
`v̄` in the residual (4.50); Step 7 reads it as the second value of `from_mat_file`. -/
def multiplier : ℕ := 0xc0042d7d5063d9cc

/-- The binary64 word of `eta` of `up_w.mat`, the number `0.2318679797057152`: the recorded mass
weight of the solve; Step 7 does not read it. -/
def eta : ℕ := 0x3fcdadd996e9ae86

/-- The binary64 word of `alpha` of `up_w.mat`, the number `-1.7027672233737017`: the recorded
multiplier of the solve; Step 7 does not read it. -/
def alpha : ℕ := 0xbffb3e88d81173d1

/-- The binary64 word of `lambda_eta` of `up_w.mat`, the number `0.23187`: the mass weight at which
the multiplier `lambda` was computed; Step 7 does not read it and sets its own weight `0.23187`. -/
def multiplierWeight : ℕ := 0x3fcdadea897635e7

/-- The field of `up_w.mat`: its four tables, with 300 radial and 150 angular modes and the scale of
the file. -/
def field : Field := ⟨300, 150, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the field, read by the kernel, are those of the text files: the
tables are embedded whole and in the order of the source. -/
theorem field_corners : field.corners =
    [0x3fdfdc8ea64ccf35, 0xbde79bf771574f12, 0x3db1ddb60704ab49, 0x3d8f861b0734c90d,
    0xbfd16fd4804d536d, 0x3ce5d060b7fe80ca, 0xbe14efd1503978ba, 0xbcfb0909a6e7531e,
    0xbf614c71396ba3fc, 0xbd7787ca0ab90c52, 0x3e3112e69af3d4f1, 0x3d36c0fd3e5ac211,
    0x3fc3bd3639a2a1df, 0x3df32f57214a7d96, 0xbe46be60e8ede15d, 0xbda528754de2ddab] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.Auxiliary
