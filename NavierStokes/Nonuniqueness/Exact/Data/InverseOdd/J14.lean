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
# The odd inverse trial field 14 of the November data

## Motivation

Which numbers, exactly, are the coefficients of the raw odd inverse trial field `Φ_14ᵛ` that the
computation of arXiv:2509.25116v3 reads from `phi_odd/up_phi_14.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/phi_odd/up_phi_$(ind-1).mat", 1;
domain="frequency")` (`src/My_Vector.jl`), here with `ind = 15`, which is boundary set 1 of their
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

namespace NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J14

/-- The rows of `u1` of `phi_odd/up_phi_14.mat`, 300 rows of 150 words: the radial component of the
velocity, on the family Y of the vector spherical harmonics. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `P_{2l+1}(cos θ)`, except in column `0`, where the radial factor is
`cos((2m+1) β)`, as the authors' loader reads the file. In the paper: Section 4.4 before (4.45) and
Section 6.4, where the stored field is the raw trial `Φ_j^v` and the paper's inverse field is `φ_j^v
= -P_v Φ_j^v`, with `P_v` the projection off the unit eigenfunction (`docs/paper_code_map.md`,
section 1). -/
def u1 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "3fd1a62494cf5c7e5dd060b35f22b62484c845fa618a5753783970bf3dee561b"
    (include_str "j14.u1.hex")

/-- The rows of `u2` of `phi_odd/up_phi_14.mat`, 301 rows of 150 words: the polar component of the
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
    "45504a8e11a3d0a66f3daeb33b733e11e9447be75a8573951ec97d029a7710ca"
    (include_str "j14.u2.hex")

/-- The rows of `u3` of `phi_odd/up_phi_14.mat`, 300 rows of 150 words: the azimuthal component of
the velocity, the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `sin((2l+2) θ)`, as the authors' loader reads the file. In the paper: Section
4.4 before (4.45) and Section 6.4, where the stored field is the raw trial `Φ_j^v` and the paper's
inverse field is `φ_j^v = -P_v Φ_j^v`, with `P_v` the projection off the unit eigenfunction
(`docs/paper_code_map.md`, section 1). -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "562a73fb10bf5be8cb23421549ef20e8954389bb4c2253da078d6c03a5be5033"
    (include_str "j14.u3.hex")

/-- The rows of `p` of `phi_odd/up_phi_14.mat`, 300 rows of 150 words: the pressure. Entry `(m, l)`
is the coefficient of `sin((2m+2) β)` times `cos((2l+1) θ)`, as the authors' loader reads the file.
In the paper: Section 6.4, the pressure `q_j` of the odd inverse trial, with its stored sign. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "57c991c68007ef1b551d02ef251a9ab44e859b13e6e909caba67d31db5eb88ab"
    (include_str "j14.p.hex")

/-- The binary64 word of `scl_fac` of `phi_odd/up_phi_14.mat`, the number `22.0`: the scale `κ` of
the radius `κ tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The binary64 word of `lambda` of `phi_odd/up_phi_14.mat`, the number `-0.6805183251450508`: the
constraint multiplier `μ_j` of the solve of Section 6.4, with its stored sign; Step 7 reads it. -/
def multiplier : ℕ := 0xbfe5c6ce5dda743a

/-- The field of `phi_odd/up_phi_14.mat`: its four tables, with 300 radial and 150 angular modes and
the scale of the file. -/
def field : Field := ⟨300, 150, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the field, read by the kernel, are those of the text files: the
tables are embedded whole and in the order of the source. -/
theorem field_corners : field.corners =
    [0xbfa716e062707650, 0x3df6742d8084b2cc, 0xbd72e6b807b7e144, 0xbd7fc5b286be799b,
    0x3f98d478d3bca0f4, 0xbcf36554da13b391, 0x3dd6265fa90b7bfc, 0x3ceb3f932e9292a4,
    0x3f6b906484930449, 0x3d7bc320a89a4103, 0xbe3a7e2a7d8ccc7c, 0xbd0122788591c4e4,
    0x3fc0a718c7c58e65, 0x3dde1dd65cc3c2ea, 0xbe28e6e4e68440ce, 0xbd8d6caf694a6c90] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.InverseOdd.J14
