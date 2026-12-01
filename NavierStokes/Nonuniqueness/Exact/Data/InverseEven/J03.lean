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
# The even inverse trial field 3 of the November data

## Motivation

Which numbers, exactly, are the coefficients of the raw even inverse trial field `Φ_3ᵁ` that the
computation of arXiv:2509.25116v3 reads from `phi_even/UP_phi_3.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/phi_even/UP_phi_$(ind-1).mat", 3;
domain="frequency")` (`src/My_Vector.jl`), here with `ind = 4`, which is boundary set 3 of their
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

namespace NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J03

/-- The rows of `u1` of `phi_even/UP_phi_3.mat`, 300 rows of 150 words: the radial component of the
velocity, on the family Y of the vector spherical harmonics. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `P_{2l+2}(cos θ)`, as the authors' loader reads the file. In the paper: (4.13)
and Section 6.4, in the basis of Remark 12, where the stored field is the raw trial `Φ_j^U` and the
paper's inverse field is `φ_j^U = -Φ_j^U` (`docs/paper_code_map.md`, section 1). -/
def u1 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "9859d39ece6baf733da49744b41f6f7e966b8bb602887d6d2e0d9358a51c048c"
    (include_str "j03.u1.hex")

/-- The rows of `u2` of `phi_even/UP_phi_3.mat`, 301 rows of 150 words: the polar component of the
velocity, on the family X with the angular factor `-S_l'`. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `-d/dθ P_{2l+2}(cos θ)`, as the authors' loader reads the file. The loader
replaces these stored coefficients by the divergence-free ones that it computes from `u1`
(`set_div_free!`); every notebook loads the file that way, so the computation of the paper does not
read the stored `u2` coefficients. In the paper: (4.13) and Section 6.4, in the basis of Remark 12,
where the stored field is the raw trial `Φ_j^U` and the paper's inverse field is `φ_j^U = -Φ_j^U`
(`docs/paper_code_map.md`, section 1). -/
def u2 : ℕ → ℕ :=
  pinned_hex% 64 150 45150 767550
    "c990bfcd6c6884402c52aeac339e440045368f4fff40ee91105be2e4de12f7ef"
    (include_str "j03.u2.hex")

/-- The rows of `u3` of `phi_even/UP_phi_3.mat`, 300 rows of 150 words: the azimuthal component of
the velocity, the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `sin((2l+1) θ)`, as the authors' loader reads the file. In the paper: (4.13)
and Section 6.4, in the basis of Remark 12, where the stored field is the raw trial `Φ_j^U` and the
paper's inverse field is `φ_j^U = -Φ_j^U` (`docs/paper_code_map.md`, section 1). -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "33eb6aa5c6d92c982def4d292254dffba44a608982caf831321f018de5fee424"
    (include_str "j03.u3.hex")

/-- The rows of `p` of `phi_even/UP_phi_3.mat`, 300 rows of 150 words: the pressure. Entry `(m, l)`
is the coefficient of `cos((2m+1) β)` times `cos(2l θ)`, as the authors' loader reads the file. In
the paper: (4.13), the pressure of the even inverse trial, with its stored sign. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "527d872683786462790feb37965c6744ed93142b528a54870fa2950589c4c7b7"
    (include_str "j03.p.hex")

/-- The binary64 word of `scl_fac` of `phi_even/UP_phi_3.mat`, the number `22.0`: the scale `κ` of
the radius `κ tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The field of `phi_even/UP_phi_3.mat`: its four tables, with 300 radial and 150 angular modes and
the scale of the file. -/
def field : Field := ⟨300, 150, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the field, read by the kernel, are those of the text files: the
tables are embedded whole and in the order of the source. -/
theorem field_corners : field.corners =
    [0x3f4d9e16d330194b, 0x3e0311945a61ee5f, 0x3cfadef65eb6d420, 0xbd939f218ce26472,
    0x3f15b67f45fe9352, 0xbcfeee1144ad9f8e, 0xbd45072576c912aa, 0x3d00b748eec61b38,
    0x3f27566b2c0505ea, 0x3d952ed74d568e61, 0xbdab37a6c65c8e2b, 0x3d4b369d5b860469,
    0x3f96d12544ffba3b, 0x3e0652756a2d9d5a, 0xbdf1cd2baa10ac89, 0x3d661ffffe50f5e0] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J03
