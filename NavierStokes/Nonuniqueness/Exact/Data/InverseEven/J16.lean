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
# The even inverse trial field 16 of the November data

## Motivation

Which numbers, exactly, are the coefficients of the raw even inverse trial field `Φ_16ᵁ` that the
computation of arXiv:2509.25116v3 reads from `phi_even/UP_phi_16.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/phi_even/UP_phi_$(ind-1).mat", 3;
domain="frequency")` (`src/My_Vector.jl`), here with `ind = 17`, which is boundary set 3 of their
loader. This module has its arrays `u1`, `u2`, `u3`, `p`, 180150 binary64 numbers in all. Each array
is kept as the words of its numbers: one text line of 16 hexadecimal digits for the 64 bits of each
number, row by row, in a file next to this module. `pinned_hex%` of SymLean embeds a text as one
literal for each row, and it fails unless the text has the length and the SHA-256 digest that are
written here. So the module names the bytes it was built from, nothing is rounded and no decimal is
read. A stored slot is the word with its top bit flipped; `word` of `Layout.lean` flips it back.

## Main results

* Definitions and one kind of check (one example, the stored numbers of the authors).
* `u1`, `u2`, `u3`, `p`: the rows of the tables.
* `scale`: the word of the scalar of the file.
* `field`: the four tables with their sizes and the scale, as a `Field`.
* `field_corners`: the kernel reads the sixteen corner words of the four tables, and they are the
  words of the text files.

## Relations

`Layout.lean` says how a word is read from a row (`word`, `corners`, `Field`). `InverseEven.lean`
gives the 18 fields of this family by their index. `InverseEven/provenance.json` records the source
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

namespace NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J16

/-- The rows of `u1` of `phi_even/UP_phi_16.mat`, 300 rows of 150 words: the radial component of the
velocity, on the family Y of the vector spherical harmonics. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `P_{2l+2}(cos θ)`, as the authors' loader reads the file. In the paper: (4.13)
and Section 6.4, in the basis of Remark 12, where the stored field is the raw trial `Φ_j^U` and the
paper's inverse field is `φ_j^U = -Φ_j^U` (`docs/paper_code_map.md`, section 1). -/
def u1 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "74ac82f67ded8f0d19557550ef56e4fac3296e637360950377e24faa56d4b492"
    (include_str "j16.u1.hex")

/-- The rows of `u2` of `phi_even/UP_phi_16.mat`, 301 rows of 150 words: the polar component of the
velocity, on the family X with the angular factor `-S_l'`. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `-d/dθ P_{2l+2}(cos θ)`, as the authors' loader reads the file. The loader
replaces these stored coefficients by the divergence-free ones that it computes from `u1`
(`set_div_free!`); every notebook loads the file that way, so the computation of the paper does not
read the stored `u2` coefficients. In the paper: (4.13) and Section 6.4, in the basis of Remark 12,
where the stored field is the raw trial `Φ_j^U` and the paper's inverse field is `φ_j^U = -Φ_j^U`
(`docs/paper_code_map.md`, section 1). -/
def u2 : ℕ → ℕ :=
  pinned_hex% 64 150 45150 767550
    "c5d6a8e23073a078c28c70be951e68842d985c8d0475d18dfc88c635aa533bac"
    (include_str "j16.u2.hex")

/-- The rows of `u3` of `phi_even/UP_phi_16.mat`, 300 rows of 150 words: the azimuthal component of
the velocity, the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `sin((2l+1) θ)`, as the authors' loader reads the file. In the paper: (4.13)
and Section 6.4, in the basis of Remark 12, where the stored field is the raw trial `Φ_j^U` and the
paper's inverse field is `φ_j^U = -Φ_j^U` (`docs/paper_code_map.md`, section 1). -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "22f123ff7a3f34a734baee5571a11939ad3a3e5b03ddf19a1d9cae3046a336c8"
    (include_str "j16.u3.hex")

/-- The rows of `p` of `phi_even/UP_phi_16.mat`, 300 rows of 150 words: the pressure. Entry `(m, l)`
is the coefficient of `cos((2m+1) β)` times `cos(2l θ)`, as the authors' loader reads the file. In
the paper: (4.13), the pressure of the even inverse trial, with its stored sign. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "90e25707a965f2e159f07135234ebe4d12f17d53de8125668bfb08e8ed127886"
    (include_str "j16.p.hex")

/-- The binary64 word of `scl_fac` of `phi_even/UP_phi_16.mat`, the number `22.0`: the scale `κ` of
the radius `κ tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The field of `phi_even/UP_phi_16.mat`: its four tables, with 300 radial and 150 angular modes
and the scale of the file. -/
def field : Field := ⟨300, 150, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the field, read by the kernel, are those of the text files: the
tables are embedded whole and in the order of the source. -/
theorem field_corners : field.corners =
    [0x3f2f8932d42cf1ea, 0x3dc7ab1f11da3e22, 0x3d1db5fd6692a0c0, 0x3d785229875aed0e,
    0xbed4be2f8752e0c5, 0xbcc2f2d2a9ddf80e, 0xbd6740154c9a13cc, 0xbce4b82a8bbccefd,
    0xbef2d64d6e4aaaac, 0x3d9033d22df9b336, 0xbd9fda6db0c29e3e, 0x3d216b5f52e8eef2,
    0x3f641d41d6eba41a, 0x3e027944e519043e, 0xbdf42ab8d5473318, 0xbda3af02f1ee5bd8] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J16
