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
# The compensation matrix of the November data

## Motivation

Which numbers, exactly, are the coefficients of the six entries of the compensation matrix `Q` that
the computation of arXiv:2509.25116v3 reads from `approx_Q.mat`?

## The idea

The authors read the file with `load_grad_U("../data/external/approx_Q.mat")` (`src/My_Vector.jl`).
This module has its arrays `A11`, `A12`, `A13`, `A22`, `A23`, `A33`, 270000 binary64 numbers in all.
Each array is kept as the words of its numbers: one text line of 16 hexadecimal digits for the 64
bits of each number, row by row, in a file next to this module. `pinned_hex%` of SymLean embeds a
text as one literal for each row, and it fails unless the text has the length and the SHA-256 digest
that are written here. So the module names the bytes it was built from, nothing is rounded and no
decimal is read. A stored slot is the word with its top bit flipped; `word` of `Layout.lean` flips
it back.

## Main results

* Definitions and one kind of check (one example, the stored numbers of the authors).
* `a11`, `a12`, `a13`, `a22`, `a23`, `a33`: the rows of the tables.
* `scale`, `radius`, `lift`: the words of the scalars of the file.
* `a11_corners`, `a12_corners`, `a13_corners`, `a22_corners`, `a23_corners`, `a33_corners`: the
  kernel reads the four corner words of each table, and they are the words of the text files.

## Relations

`Layout.lean` says how a word is read from a row (`word`, `corners`). `Compensation/provenance.json`
records the source file with its SHA-256, the digests of the text files, the bases and the equations
of the paper. `Samples.lean` reads entries of these tables.

## What stays open

These are literals: neither `Q ≥ 0` nor the compensation inequality is claimed here. That the text
files hold the numbers of the authors' file is checked outside the build, by
`Computation/Exact/check-data.py`, which also compares the words that the kernel reads with the MAT
file. The bases named in the docstrings are how the authors' loader reads the arrays; no definition
here uses them.

Written by `Computation/Exact/data-modules.py` from `provenance.json`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data.Compensation

/-- The rows of `A11` of `approx_Q.mat`, 300 rows of 150 words: the entry `Q_11` of the compensation
matrix in the spherical frame, for the physical radius `ρ` in `[0, 32]`. Entry `(m, l)` is the
coefficient of `cos((2m+1) π ρ / 64)` times `cos(2l θ)`, as the authors' loader reads the file. In
the paper: Section 6.1, the expansion of `Q_11` and the table of the angular bases; the conditions
on `Q` are (6.1) and (4.70) to (4.72). -/
def a11 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "b718a49fd6e05d5af1318973bb83e6a3eb9708bec24e9ada79c435a81e9bfa8d"
    (include_str "Compensation/A11.hex")

/-- The rows of `A12` of `approx_Q.mat`, 300 rows of 150 words: the entry `Q_12` of the compensation
matrix in the spherical frame, for the physical radius `ρ` in `[0, 32]`. Entry `(m, l)` is the
coefficient of `cos((2m+1) π ρ / 64)` times `sin((2l+2) θ)`, as the authors' loader reads the file.
In the paper: Section 6.1, the expansion of `Q_11` and the table of the angular bases; the
conditions on `Q` are (6.1) and (4.70) to (4.72). -/
def a12 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "f073783972fa4e735cff832e1d5561ae081bca222214f13741d99ad98fedf505"
    (include_str "Compensation/A12.hex")

/-- The rows of `A13` of `approx_Q.mat`, 300 rows of 150 words: the entry `Q_13` of the compensation
matrix in the spherical frame, for the physical radius `ρ` in `[0, 32]`. Entry `(m, l)` is the
coefficient of `cos((2m+1) π ρ / 64)` times `sin((2l+1) θ)`, as the authors' loader reads the file.
In the paper: Section 6.1, the expansion of `Q_11` and the table of the angular bases; the
conditions on `Q` are (6.1) and (4.70) to (4.72). -/
def a13 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "5f3f3d7dd749e3e9601de230f6ab1486fadc90f1f528458cef8bcee1272c99a0"
    (include_str "Compensation/A13.hex")

/-- The rows of `A22` of `approx_Q.mat`, 300 rows of 150 words: the entry `Q_22` of the compensation
matrix in the spherical frame, for the physical radius `ρ` in `[0, 32]`. Entry `(m, l)` is the
coefficient of `cos((2m+1) π ρ / 64)` times `cos(2l θ)`, as the authors' loader reads the file. In
the paper: Section 6.1, the expansion of `Q_11` and the table of the angular bases; the conditions
on `Q` are (6.1) and (4.70) to (4.72). -/
def a22 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "37b13632e47414aaa0348fad4eddc29cb2f044af888d790606b314dcb6938680"
    (include_str "Compensation/A22.hex")

/-- The rows of `A23` of `approx_Q.mat`, 300 rows of 150 words: the entry `Q_23` of the compensation
matrix in the spherical frame, for the physical radius `ρ` in `[0, 32]`. Entry `(m, l)` is the
coefficient of `cos((2m+1) π ρ / 64)` times `cos((2l+1) θ)`, as the authors' loader reads the file.
In the paper: Section 6.1, the expansion of `Q_11` and the table of the angular bases; the
conditions on `Q` are (6.1) and (4.70) to (4.72). -/
def a23 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "c84dec68e117dde5a08c50d847acf6bd654ea321263c58be94ccc2048fecbee2"
    (include_str "Compensation/A23.hex")

/-- The rows of `A33` of `approx_Q.mat`, 300 rows of 150 words: the entry `Q_33` of the compensation
matrix in the spherical frame, for the physical radius `ρ` in `[0, 32]`. Entry `(m, l)` is the
coefficient of `cos((2m+1) π ρ / 64)` times `cos(2l θ)`, as the authors' loader reads the file. In
the paper: Section 6.1, the expansion of `Q_11` and the table of the angular bases; the conditions
on `Q` are (6.1) and (4.70) to (4.72). -/
def a33 : ℕ → ℕ :=
  pinned_hex% 64 150 45000 765000
    "4959f7b105275c731c77d638debc29e030f90e00f8bf6597e72ce2e70882f155"
    (include_str "Compensation/A33.hex")

/-- The binary64 word of `scl_fac` of `approx_Q.mat`, the number `1.0`: the scale of the radial
variable of `Q`, which the loader reads. -/
def scale : ℕ := 0x3ff0000000000000

/-- The binary64 word of `physical_radius` of `approx_Q.mat`, the number `32.0`: the radius `R_0` of
the support; the loader does not read it. -/
def radius : ℕ := 0x4040000000000000

/-- The binary64 word of `cosine_identity_lift` of `approx_Q.mat`, the number `0.00022`: the size of
the diagonal correction `cos(π ρ / 64) I` of Section 6.1, which is already in the coefficients; the
loader does not read it. -/
def lift : ℕ := 0x3f2cd5f99c38b04b

/-- The four corner words of `a11`, read by the kernel, are those of the text file. -/
theorem a11_corners : corners a11 300 150 =
    [0x3fe350e9db5b6d27, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000] := by
  cega

/-- The four corner words of `a12`, read by the kernel, are those of the text file. -/
theorem a12_corners : corners a12 300 150 =
    [0xbfe28571f6916e9b, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000] := by
  cega

/-- The four corner words of `a13`, read by the kernel, are those of the text file. -/
theorem a13_corners : corners a13 300 150 =
    [0xbfa41698d94a2f2a, 0x0000000000000000, 0x3eac79051afec150, 0x0000000000000000] := by
  cega

/-- The four corner words of `a22`, read by the kernel, are those of the text file. -/
theorem a22_corners : corners a22 300 150 =
    [0x3fe75e05456c4f1c, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000] := by
  cega

/-- The four corner words of `a23`, read by the kernel, are those of the text file. -/
theorem a23_corners : corners a23 300 150 =
    [0x3fa4a4247d0401c0, 0xbe43df542620dcd9, 0xbeaba5679aa25fea, 0x3d79be2a5b0f9718] := by
  cega

/-- The four corner words of `a33`, read by the kernel, are those of the text file. -/
theorem a33_corners : corners a33 300 150 =
    [0x3f978e5f3d7829ff, 0x0000000000000000, 0xbe50b1e175430824, 0x0000000000000000] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.Compensation
