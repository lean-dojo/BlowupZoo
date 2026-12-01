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
# The odd inverse trial field 11 of the November data

## Motivation

Which numbers, exactly, are the coefficients of the raw odd inverse trial field `Φ_11ᵛ` that the
computation of arXiv:2509.25116v3 reads from `phi_odd/up_phi_11.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/phi_odd/up_phi_$(ind-1).mat", 1;
domain="frequency")` (`src/My_Vector.jl`), here with `ind = 12`, which is boundary set 1 of their
loader. This module has its arrays `u1`, `u2`, `u3`, `p`, 180150 binary64 numbers in all. Each array
is kept as the words of its numbers: one text line of 16 hexadecimal digits for the 64 bits of each
number, row by row, in a file next to this module. `pinned_hex%` of SymLean embeds a text as one
literal for each row, and it fails unless the text has the length and the SHA-256 digest that are
written here. So the module names the bytes it was built from, nothing is rounded and no decimal is
read. A stored slot is the word with its top bit flipped; `word` of `Layout.lean` flips it back.

## Main results

* Definitions and one kind of check (one example, the stored numbers of the authors).
* `u1`, `u2`, `u3`, `p`: the rows of the tables.
* `scale`, `multiplier`: the words of the scalars of the file.
* `field`: the four tables with their sizes and the scale, as a `Field`.
* `field_corners`: the kernel reads the sixteen corner words of the four tables, and they are the
  words of the text files.

## Relations

`Layout.lean` says how a word is read from a row (`word`, `corners`, `Field`). `InverseOdd.lean`
gives the 25 fields of this family by their index. `InverseOdd/provenance.json` records the source
file with its SHA-256, the digests of the text files, the bases and the equations of the paper.
`Samples.lean` reads entries of these tables.

## What stays open

These are literals: no residual and no norm of the inverse field is bounded here. That the text
files hold the numbers of the authors' file is checked outside the build, by
`Computation/Exact/check-data.py`, which also compares the words that the kernel reads with the MAT
file. The bases named in the docstrings are how the authors' loader reads the arrays; no definition
here uses them.

Written by `Computation/Exact/data-modules.py` from `provenance.json`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J11

/-- The rows of `u1` of `phi_odd/up_phi_11.mat`, 300 rows of 150 words: the radial component of the
velocity, on the family Y of the vector spherical harmonics. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `P_{2l+1}(cos θ)`, except in column `0`, where the radial factor is
`cos((2m+1) β)`, as the authors' loader reads the file. In the paper: Section 4.4 before (4.45) and
Section 6.4, where the stored field is the raw trial `Φ_j^v` and the paper's inverse field is `φ_j^v
= -P_v Φ_j^v`, with `P_v` the projection off the unit eigenfunction (`docs/paper_code_map.md`,
section 1). -/
def u1 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "072b2fec7b9a7883cecf81688febedb24beda6e6e4400d6aed6b0669f74af6ce"
    (include_str "j11.u1.hex")

/-- The rows of `u2` of `phi_odd/up_phi_11.mat`, 301 rows of 150 words: the polar component of the
velocity, on the family X with the angular factor `-S_l'`. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `-d/dθ P_{2l+1}(cos θ)`, except in column `0`, where the radial factor is
`cos((2m+1) β)`, as the authors' loader reads the file. The loader replaces these stored
coefficients by the divergence-free ones that it computes from `u1` (`set_div_free!`); every
notebook loads the file that way, so the computation of the paper does not read the stored `u2`
coefficients. In the paper: Section 4.4 before (4.45) and Section 6.4, where the stored field is the
raw trial `Φ_j^v` and the paper's inverse field is `φ_j^v = -P_v Φ_j^v`, with `P_v` the projection
off the unit eigenfunction (`docs/paper_code_map.md`, section 1). -/
def u2 : ℕ → ℕ :=
  pinned_hex% 64 150 45150 767550
    "9051f4a534a5c58c91d6d8e121ba12d2d54d91bd2b278b24a39103a5d19da249"
    (include_str "j11.u2.hex")

/-- The rows of `u3` of `phi_odd/up_phi_11.mat`, 300 rows of 150 words: the azimuthal component of
the velocity, the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `sin((2l+2) θ)`, as the authors' loader reads the file. In the paper: Section
4.4 before (4.45) and Section 6.4, where the stored field is the raw trial `Φ_j^v` and the paper's
inverse field is `φ_j^v = -P_v Φ_j^v`, with `P_v` the projection off the unit eigenfunction
(`docs/paper_code_map.md`, section 1). -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "68c541381bd081a5fe1a933e6f82dd3f6962778ee1a5b74db0e68f0a1f6155dd"
    (include_str "j11.u3.hex")

/-- The rows of `p` of `phi_odd/up_phi_11.mat`, 300 rows of 150 words: the pressure. Entry `(m, l)`
is the coefficient of `sin((2m+2) β)` times `cos((2l+1) θ)`, as the authors' loader reads the file.
In the paper: Section 6.4, the pressure `q_j` of the odd inverse trial, with its stored sign. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "3df4ee09f178267c870c52aa735ff031d21930ad41b7c137b16845206cbb61c6"
    (include_str "j11.p.hex")

/-- The binary64 word of `scl_fac` of `phi_odd/up_phi_11.mat`, the number `22.0`: the scale `κ` of
the radius `κ tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The binary64 word of `lambda` of `phi_odd/up_phi_11.mat`, the number `0.8344081583599693`: the
constraint multiplier `μ_j` of the solve of Section 6.4, with its stored sign; Step 7 reads it. -/
def multiplier : ℕ := 0x3feab378bcf57e37

/-- The field of `phi_odd/up_phi_11.mat`: its four tables, with 300 radial and 150 angular modes and
the scale of the file. -/
def field : Field := ⟨300, 150, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the field, read by the kernel, are those of the text files: the
tables are embedded whole and in the order of the source. -/
theorem field_corners : field.corners =
    [0x3fa2a5d8e8b76fff, 0xbde894aed3cfbb5f, 0x3d7aa64b215c27f3, 0xbd82700527dffc49,
    0xbf93f6d0ddb653e0, 0x3ce28c0aeaa0e74b, 0xbddf3ae00b17fed1, 0x3cef9fe9cad0e85b,
    0xbf65036700d4d5af, 0x3d7e93e28d6ac726, 0x3e35ff09fa351542, 0x3d17369d3154f503,
    0xbfb98bef0df904d8, 0x3df70ae30e400770, 0x3e25abcc1534c1e1, 0xbda017b0432c3e75] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J11
