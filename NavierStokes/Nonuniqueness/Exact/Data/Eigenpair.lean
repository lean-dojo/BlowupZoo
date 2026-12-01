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
# The eigenpair of the November data

## Motivation

Which numbers, exactly, are the coefficients of the approximate unstable eigenpair `(v̄, q̄, λ̄)`
that the computation of arXiv:2509.25116v3 reads from `up_eig.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/up_eig.mat", 1; domain="frequency")`
(`src/My_Vector.jl`), which is boundary set 1 of their loader. This module has its arrays `u1`,
`u2`, `u3`, `p`, 180150 binary64 numbers in all. Each array is kept as the words of its numbers: one
text line of 16 hexadecimal digits for the 64 bits of each number, row by row, in a file next to
this module. `pinned_hex%` of SymLean embeds a text as one literal for each row, and it fails unless
the text has the length and the SHA-256 digest that are written here. So the module names the bytes
it was built from, nothing is rounded and no decimal is read. A stored slot is the word with its top
bit flipped; `word` of `Layout.lean` flips it back.

## Main results

* Definitions and one kind of check (one example, the stored numbers of the authors).
* `u1`, `u2`, `u3`, `p`: the rows of the tables.
* `scale`, `eigenvalue`: the words of the scalars of the file.
* `field`: the four tables with their sizes and the scale, as a `Field`.
* `field_corners`: the kernel reads the sixteen corner words of the four tables, and they are the
  words of the text files.

## Relations

`Layout.lean` says how a word is read from a row (`word`, `corners`, `Field`).
`Eigenpair/provenance.json` records the source file with its SHA-256, the digests of the text files,
the bases and the equations of the paper. `Samples.lean` reads entries of these tables.

## What stays open

These are literals: no residual is bounded here, and the pair is the raw candidate, before the
authors normalize it and correct its eigenvalue. That the text files hold the numbers of the
authors' file is checked outside the build, by `Computation/Exact/check-data.py`, which also
compares the words that the kernel reads with the MAT file. The bases named in the docstrings are
how the authors' loader reads the arrays; no definition here uses them.

Written by `Computation/Exact/data-modules.py` from `provenance.json`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data.Eigenpair

/-- The rows of `u1` of `up_eig.mat`, 300 rows of 150 words: the radial component of the velocity,
on the family Y of the vector spherical harmonics. Entry `(m, l)` is the coefficient of `sin((2m+2)
β)` times `P_{2l+1}(cos θ)`, except in column `0`, where the radial factor is `cos((2m+1) β)`, as
the authors' loader reads the file. In the paper: (5.15) and the two displays before (5.19), where
entry `(m, l)` is the coefficient `B^{v,Y}_{m+1,l+1}` of `Y_{2l+1}`. -/
def u1 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "f8fc90f656183b2c211d89b557cb42ce6f96e5a7a7b88dab16d1b30453b3a11e"
    (include_str "Eigenpair/u1.hex")

/-- The rows of `u2` of `up_eig.mat`, 301 rows of 150 words: the polar component of the velocity, on
the family X with the angular factor `-S_l'`. Entry `(m, l)` is the coefficient of `sin((2m+2) β)`
times `-d/dθ P_{2l+1}(cos θ)`, except in column `0`, where the radial factor is `cos((2m+1) β)`, as
the authors' loader reads the file. The loader replaces these stored coefficients by the
divergence-free ones that it computes from `u1` (`set_div_free!`); every notebook loads the file
that way, so the computation of the paper does not read the stored `u2` coefficients. In the paper:
(5.15) and (5.19), where entry `(m, l)` is `-B^{v,X}_{m+1,l+1}`, the coefficient of `X_{2l+1}` with
the other sign, and `M + 1` rows are needed. -/
def u2 : ℕ → ℕ :=
  pinned_hex% 64 150 45150 767550
    "becf4ccb98342aab0a97a49c5d9ef4114e89a9f00c91f16113b3e4fd35bbbc1c"
    (include_str "Eigenpair/u2.hex")

/-- The rows of `u3` of `up_eig.mat`, 300 rows of 150 words: the azimuthal component of the
velocity, the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `sin((2l+2) θ)`, as the authors' loader reads the file. In the paper: (5.15),
which expands the azimuthal component in `Z_2`, `Z_4` and so on; the table has the sine basis of the
same span. -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "f85b529b3b140c72f1d36be0f18866fff4f3ec6a68bd8c9f5ec622030449ecbd"
    (include_str "Eigenpair/u3.hex")

/-- The rows of `p` of `up_eig.mat`, 300 rows of 150 words: the pressure. Entry `(m, l)` is the
coefficient of `sin((2m+2) β)` times `cos((2l+1) θ)`, as the authors' loader reads the file. In the
paper: Section 5.4, the pressure `q` of the eigenvalue problem, compactified. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "b2cfbf5882e0c47eb6a2e944bba20b2f67bbf03d7d4f1e851952108485fa1186"
    (include_str "Eigenpair/p.hex")

/-- The binary64 word of `scl_fac` of `up_eig.mat`, the number `22.0`: the scale `κ` of the radius
`κ tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The binary64 word of `lambda` of `up_eig.mat`, the number `-0.1131624892117519`: the raw
candidate eigenvalue, in the stationary elliptic convention, where a negative value is growth; Step
2 corrects it, and the bound (4.67) is on the corrected value. -/
def eigenvalue : ℕ := 0xbfbcf837864c65ba

/-- The field of `up_eig.mat`: its four tables, with 300 radial and 150 angular modes and the scale
of the file. -/
def field : Field := ⟨300, 150, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the field, read by the kernel, are those of the text files: the
tables are embedded whole and in the order of the source. -/
theorem field_corners : field.corners =
    [0xbf19d202883011d3, 0xbcd4f719d01f4d60, 0x3cc4acb85e578c39, 0xbc47a25e44232226,
    0x3f1a31b67fe2658b, 0x3bdac47b3042feb2, 0xbd283a680e8e9853, 0x3bb444e1d336a9dc,
    0xbef229a88354d94a, 0x3ca3931fa8b8eda1, 0x3d9e2a31cf64e716, 0x3c3bed1d6b9e08a1,
    0x3f67fa07e9f834ae, 0x3cfd076cf278ec9c, 0x3d71e5850d933e1f, 0xbd1cd39a59b4f2ef] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.Eigenpair
