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
# The odd inverse trial field 20 of the November data

## Motivation

Which numbers, exactly, are the coefficients of the raw odd inverse trial field `Φ_20ᵛ` that the
computation of arXiv:2509.25116v3 reads from `phi_odd/up_phi_20.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/phi_odd/up_phi_$(ind-1).mat", 1;
domain="frequency")` (`src/My_Vector.jl`), here with `ind = 21`, which is boundary set 1 of their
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

namespace NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J20

/-- The rows of `u1` of `phi_odd/up_phi_20.mat`, 300 rows of 150 words: the radial component of the
velocity, on the family Y of the vector spherical harmonics. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `P_{2l+1}(cos θ)`, except in column `0`, where the radial factor is
`cos((2m+1) β)`, as the authors' loader reads the file. In the paper: Section 4.4 before (4.45) and
Section 6.4, where the stored field is the raw trial `Φ_j^v` and the paper's inverse field is `φ_j^v
= -P_v Φ_j^v`, with `P_v` the projection off the unit eigenfunction (`docs/paper_code_map.md`,
section 1). -/
def u1 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "fa909be2649a5599bd7fa9e43e0869df7e597e9f02e8971c5ea1bb3fba2067f3"
    (include_str "j20.u1.hex")

/-- The rows of `u2` of `phi_odd/up_phi_20.mat`, 301 rows of 150 words: the polar component of the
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
    "66b520029e3f26ac2719a94b6dfd465344ab48ab2d78a2c153122add4f1d5eeb"
    (include_str "j20.u2.hex")

/-- The rows of `u3` of `phi_odd/up_phi_20.mat`, 300 rows of 150 words: the azimuthal component of
the velocity, the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `sin((2l+2) θ)`, as the authors' loader reads the file. In the paper: Section
4.4 before (4.45) and Section 6.4, where the stored field is the raw trial `Φ_j^v` and the paper's
inverse field is `φ_j^v = -P_v Φ_j^v`, with `P_v` the projection off the unit eigenfunction
(`docs/paper_code_map.md`, section 1). -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "73cfe70478ff249302a21c3607c8644a74ec08f119daf501f27ae10224ec4d18"
    (include_str "j20.u3.hex")

/-- The rows of `p` of `phi_odd/up_phi_20.mat`, 300 rows of 150 words: the pressure. Entry `(m, l)`
is the coefficient of `sin((2m+2) β)` times `cos((2l+1) θ)`, as the authors' loader reads the file.
In the paper: Section 6.4, the pressure `q_j` of the odd inverse trial, with its stored sign. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "612540f7c4edac79136a78b974ce212c16142d7fd634a1b4f9899a45746b3d62"
    (include_str "j20.p.hex")

/-- The binary64 word of `scl_fac` of `phi_odd/up_phi_20.mat`, the number `22.0`: the scale `κ` of
the radius `κ tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The binary64 word of `lambda` of `phi_odd/up_phi_20.mat`, the number `-0.09669466960885022`: the
constraint multiplier `μ_j` of the solve of Section 6.4, with its stored sign; Step 7 reads it. -/
def multiplier : ℕ := 0xbfb8c0fb5baae3b1

/-- The field of `phi_odd/up_phi_20.mat`: its four tables, with 300 radial and 150 angular modes and
the scale of the file. -/
def field : Field := ⟨300, 150, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the field, read by the kernel, are those of the text files: the
tables are embedded whole and in the order of the source. -/
theorem field_corners : field.corners =
    [0xbf68c9222e7da801, 0xbdcf820634f9f549, 0x3d67a0126a3e09cf, 0x3d602d0bae3f38fb,
    0x3f5cca2119de7d70, 0x3cd43e2e449af6c4, 0xbdcbaf959480b37f, 0xbccbbed6f2e9b7f0,
    0x3f3aee6f63a4e8cb, 0xbd78b276bb01cf94, 0x3e0392a247c8abcd, 0xbd2be6ea966e01e2,
    0x3f903b21b89a8ae5, 0xbdcea401890b74e1, 0x3e1c50ca4aa223ee, 0x3d9831e33ad88a35] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J20
