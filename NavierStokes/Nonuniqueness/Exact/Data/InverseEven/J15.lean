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
# The even inverse trial field 15 of the November data

## Motivation

Which numbers, exactly, are the coefficients of the raw even inverse trial field `Φ_15ᵁ` that the
computation of arXiv:2509.25116v3 reads from `phi_even/UP_phi_15.mat`?

## The idea

The authors read the file with `from_mat_file("../data/external/phi_even/UP_phi_$(ind-1).mat", 3;
domain="frequency")` (`src/My_Vector.jl`), here with `ind = 16`, which is boundary set 3 of their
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

namespace NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J15

/-- The rows of `u1` of `phi_even/UP_phi_15.mat`, 300 rows of 150 words: the radial component of the
velocity, on the family Y of the vector spherical harmonics. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `P_{2l+2}(cos θ)`, as the authors' loader reads the file. In the paper: (4.13)
and Section 6.4, in the basis of Remark 12, where the stored field is the raw trial `Φ_j^U` and the
paper's inverse field is `φ_j^U = -Φ_j^U` (`docs/paper_code_map.md`, section 1). -/
def u1 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "f8ad922450e55a544af57bce60490b1f3351fc66101b5f5129fe4dc54d639bb7"
    (include_str "j15.u1.hex")

/-- The rows of `u2` of `phi_even/UP_phi_15.mat`, 301 rows of 150 words: the polar component of the
velocity, on the family X with the angular factor `-S_l'`. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `-d/dθ P_{2l+2}(cos θ)`, as the authors' loader reads the file. The loader
replaces these stored coefficients by the divergence-free ones that it computes from `u1`
(`set_div_free!`); every notebook loads the file that way, so the computation of the paper does not
read the stored `u2` coefficients. In the paper: (4.13) and Section 6.4, in the basis of Remark 12,
where the stored field is the raw trial `Φ_j^U` and the paper's inverse field is `φ_j^U = -Φ_j^U`
(`docs/paper_code_map.md`, section 1). -/
def u2 : ℕ → ℕ :=
  pinned_hex% 64 150 45150 767550
    "eab290edd84a2d5a3847e205fdf6a699b5ece473f56f309facfe45367cf64cb6"
    (include_str "j15.u2.hex")

/-- The rows of `u3` of `phi_even/UP_phi_15.mat`, 300 rows of 150 words: the azimuthal component of
the velocity, the family Z, in a sine basis of the same span. Entry `(m, l)` is the coefficient of
`sin((2m+2) β)` times `sin((2l+1) θ)`, as the authors' loader reads the file. In the paper: (4.13)
and Section 6.4, in the basis of Remark 12, where the stored field is the raw trial `Φ_j^U` and the
paper's inverse field is `φ_j^U = -Φ_j^U` (`docs/paper_code_map.md`, section 1). -/
def u3 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "81e36039d2613280ba6fd36415f021dac97d316d1bf0f49b1830b69c8d698499"
    (include_str "j15.u3.hex")

/-- The rows of `p` of `phi_even/UP_phi_15.mat`, 300 rows of 150 words: the pressure. Entry `(m, l)`
is the coefficient of `cos((2m+1) β)` times `cos(2l θ)`, as the authors' loader reads the file. In
the paper: (4.13), the pressure of the even inverse trial, with its stored sign. -/
def p : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "0e5f5d3fd8f9c99a9e00e93e0e001934728044d011d8313045ddf43663b9acaf"
    (include_str "j15.p.hex")

/-- The binary64 word of `scl_fac` of `phi_even/UP_phi_15.mat`, the number `22.0`: the scale `κ` of
the radius `κ tan(β)`, Section 7. -/
def scale : ℕ := 0x4036000000000000

/-- The field of `phi_even/UP_phi_15.mat`: its four tables, with 300 radial and 150 angular modes
and the scale of the file. -/
def field : Field := ⟨300, 150, scale, u1, u2, u3, p⟩

/-- The sixteen corner words of the field, read by the kernel, are those of the text files: the
tables are embedded whole and in the order of the source. -/
theorem field_corners : field.corners =
    [0xbf31c8fd3f8419ba, 0x3dfae22102897d23, 0xbd41cebfe16f0e75, 0xbd88d81c8edff60c,
    0xbed9bad9fc48ac50, 0xbcf7d66b3c690ab3, 0x3d8bdeeafad3d0a0, 0x3cf52a479de7391a,
    0xbef74792a10a7d2e, 0x3d61c5f18634f2ee, 0xbd9823b0a758ee7b, 0x3d3987ca21d3a07e,
    0xbf7b1cff8ef65d90, 0x3df7fecaa57e7dde, 0xbde60dc5a7e04200, 0xbd83c56ff70be2af] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.InverseEven.J15
