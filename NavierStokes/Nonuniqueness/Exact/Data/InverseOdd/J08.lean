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
# The odd inverse trial field 8 of the November data

## Motivation

Which numbers, exactly, are the coefficients of the raw odd inverse trial field `Φ_8ᵛ` that the
computation of arXiv:2509.25116v3 reads from `phi_odd/up_phi_8.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/phi_odd/up_phi_$(ind-1).mat", 1;
domain="frequency")` (`src/My_Vector.jl`), here with `ind = 9`, which is boundary set 1 of their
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

namespace NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J08

/-- The rows of `u1` of `phi_odd/up_phi_8.mat`, 300 rows of 150 words: the radial component of the
velocity, on the family Y of the vector spherical harmonics. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `P_{2l+1}(cos θ)`, except in column `0`, where the radial factor is
`cos((2m+1) β)`, as the authors' loader reads the file. In the paper: Section 4.4 before (4.45) and
Section 6.4, where the stored field is the raw trial `Φ_j^v` and the paper's inverse field is `φ_j^v
= -P_v Φ_j^v`, with `P_v` the projection off the unit eigenfunction (`docs/paper_code_map.md`,
section 1). -/
def u1 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "045710e574b6e421ecf320d533a9f60a44ea6fb79a91ab41afd7c98f07d5b1b9"
    (include_str "j08.u1.hex")

/-- The rows of `u2` of `phi_odd/up_phi_8.mat`, 301 rows of 150 words: the polar component of the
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
    "f8926163a9dcca0f6b25a6821603003245dafaf4e13eba0cd1649f852a81cf25"
    (include_str "j08.u2.hex")

/-- The rows of `u3` of `phi_odd/up_phi_8.mat`, 300 rows of 150 words: the azimuthal component of
the velocity, the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `sin((2l+2) θ)`, as the authors' loader reads the file. In the paper: Section
4.4 before (4.45) and Section 6.4, where the stored field is the raw trial `Φ_j^v` and the paper's
inverse field is `φ_j^v = -P_v Φ_j^v`, with `P_v` the projection off the unit eigenfunction
(`docs/paper_code_map.md`, section 1). -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "c3f25fcf88c6ef65b160235e8cc9a6513f7238c1a533b7e0bd3eae080a70ea8d"
    (include_str "j08.u3.hex")

/-- The rows of `p` of `phi_odd/up_phi_8.mat`, 300 rows of 150 words: the pressure. Entry `(m, l)`
is the coefficient of `sin((2m+2) β)` times `cos((2l+1) θ)`, as the authors' loader reads the file.
In the paper: Section 6.4, the pressure `q_j` of the odd inverse trial, with its stored sign. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "9829ab995773d5590752dcbcbc8bf5a38400ae77b9acf7676ee5d592184e8e3b"
    (include_str "j08.p.hex")

/-- The binary64 word of `scl_fac` of `phi_odd/up_phi_8.mat`, the number `22.0`: the scale `κ` of
the radius `κ tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The binary64 word of `lambda` of `phi_odd/up_phi_8.mat`, the number `-1.7514359848153185`: the
constraint multiplier `μ_j` of the solve of Section 6.4, with its stored sign; Step 7 reads it. -/
def multiplier : ℕ := 0xbffc05e1bd3d1c0a

/-- The field of `phi_odd/up_phi_8.mat`: its four tables, with 300 radial and 150 angular modes and
the scale of the file. -/
def field : Field := ⟨300, 150, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the field, read by the kernel, are those of the text files: the
tables are embedded whole and in the order of the source. -/
theorem field_corners : field.corners =
    [0xbfbc524156eda6ba, 0xbdd5a9b47f987dc2, 0xbd8331ecf930fdd7, 0xbd469aa3f7e40e8b,
    0x3faea2465047844b, 0x3cd3a2ff23a4b2c6, 0x3de67e81b4056978, 0x3cb362b4998d5348,
    0x3f81e615c98e71b3, 0x3d90536f12419828, 0xbe4c9c4382f1efd2, 0x3d3609b92e22b075,
    0x3fd5dfdb4475d199, 0x3e01ae8ad1e2dfbb, 0xbe36f147b40ae3a0, 0xbd9d11abc7651f83] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J08
