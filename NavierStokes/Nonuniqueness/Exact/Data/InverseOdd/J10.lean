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
# The odd inverse trial field 10 of the November data

## Motivation

Which numbers, exactly, are the coefficients of the raw odd inverse trial field `Φ_10ᵛ` that the
computation of arXiv:2509.25116v3 reads from `phi_odd/up_phi_10.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/phi_odd/up_phi_$(ind-1).mat", 1;
domain="frequency")` (`src/My_Vector.jl`), here with `ind = 11`, which is boundary set 1 of their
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

namespace NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J10

/-- The rows of `u1` of `phi_odd/up_phi_10.mat`, 300 rows of 150 words: the radial component of the
velocity, on the family Y of the vector spherical harmonics. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `P_{2l+1}(cos θ)`, except in column `0`, where the radial factor is
`cos((2m+1) β)`, as the authors' loader reads the file. In the paper: Section 4.4 before (4.45) and
Section 6.4, where the stored field is the raw trial `Φ_j^v` and the paper's inverse field is `φ_j^v
= -P_v Φ_j^v`, with `P_v` the projection off the unit eigenfunction (`docs/paper_code_map.md`,
section 1). -/
def u1 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "9df411dac27599f923b860e0ea9e88002f1a7c764884a3bbda6c4abc478d0cff"
    (include_str "j10.u1.hex")

/-- The rows of `u2` of `phi_odd/up_phi_10.mat`, 301 rows of 150 words: the polar component of the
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
    "336df156faf63a5dcf7a390e60cf2eb7c32d9ad4197fd19a12b57514f8b03a3e"
    (include_str "j10.u2.hex")

/-- The rows of `u3` of `phi_odd/up_phi_10.mat`, 300 rows of 150 words: the azimuthal component of
the velocity, the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `sin((2l+2) θ)`, as the authors' loader reads the file. In the paper: Section
4.4 before (4.45) and Section 6.4, where the stored field is the raw trial `Φ_j^v` and the paper's
inverse field is `φ_j^v = -P_v Φ_j^v`, with `P_v` the projection off the unit eigenfunction
(`docs/paper_code_map.md`, section 1). -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "99dcec6915182f25ecb65c25c365ca485d60e2f97778330958b1d81191725295"
    (include_str "j10.u3.hex")

/-- The rows of `p` of `phi_odd/up_phi_10.mat`, 300 rows of 150 words: the pressure. Entry `(m, l)`
is the coefficient of `sin((2m+2) β)` times `cos((2l+1) θ)`, as the authors' loader reads the file.
In the paper: Section 6.4, the pressure `q_j` of the odd inverse trial, with its stored sign. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "eb5e06f60efec56fbef65cb4bde7e71fade294c2219e1c89dc4b8453024f3e23"
    (include_str "j10.p.hex")

/-- The binary64 word of `scl_fac` of `phi_odd/up_phi_10.mat`, the number `22.0`: the scale `κ` of
the radius `κ tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The binary64 word of `lambda` of `phi_odd/up_phi_10.mat`, the number `-0.8884974150668109`: the
constraint multiplier `μ_j` of the solve of Section 6.4, with its stored sign; Step 7 reads it. -/
def multiplier : ℕ := 0xbfec6e9221895c15

/-- The field of `phi_odd/up_phi_10.mat`: its four tables, with 300 radial and 150 angular modes and
the scale of the file. -/
def field : Field := ⟨300, 150, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the field, read by the kernel, are those of the text files: the
tables are embedded whole and in the order of the source. -/
theorem field_corners : field.corners =
    [0xbfb0a9a45227be9c, 0x3dd2869b4dafaa08, 0xbd76c84c8cfe2f5b, 0xbd91aad56d9af548,
    0x3fa1f9f4dbe53010, 0xbcd52772f4b90885, 0x3ddab2b9b539df7f, 0x3cfe4db185d47cf3,
    0x3f745229310a562e, 0x3d9604d09cf866c2, 0xbe42432a19946c09, 0x3d28a213fd9be068,
    0x3fc8d5df0699e1be, 0x3e08a95d5aec8ac5, 0xbe30807277fe7e97, 0xbdaaf7dd3956dce6] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J10
