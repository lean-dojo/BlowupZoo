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
# The ball eigenpairs of the November data

## Motivation

Which numbers, exactly, are the retained eigenvalues and eigenvectors of `Q` on the ball of radius
32 that the computation of arXiv:2509.25116v3 reads from `eig.mat`?

## The idea

The authors read the file with `read_matrix("../data/external/eig.mat", ...)`
(`src/Matrix_Func.jl`). This module has its arrays `eig_val_even`, `eig_vec_even`, `eig_val_odd`,
`eig_vec_odd`, 54169 binary64 numbers in all. Each array is kept as the words of its numbers: one
text line of 16 hexadecimal digits for the 64 bits of each number, row by row, in a file next to
this module. `pinned_hex%` of SymLean embeds a text as one literal for each row, and it fails unless
the text has the length and the SHA-256 digest that are written here. So the module names the bytes
it was built from, nothing is rounded and no decimal is read. A stored slot is the word with its top
bit flipped; `word` of `Layout.lean` flips it back.

## Main results

* Definitions and one kind of check (one example, the stored numbers of the authors).
* `evenValues`, `evenVectors`, `oddValues`, `oddVectors`: the rows of the tables.
* `evenValues_corners`, `evenVectors_corners`, `oddValues_corners`, `oddVectors_corners`: the kernel
  reads the four corner words of each table, and they are the words of the text files.

## Relations

`Layout.lean` says how a word is read from a row (`word`, `corners`).
`BallEigenpairs/provenance.json` records the source file with its SHA-256, the digests of the text
files, the bases and the equations of the paper. `Samples.lean` reads entries of these tables.

## What stays open

These are literals: no eigenvalue relation, orthogonality or capture bound is claimed here, and the
order of the basis is that of the authors' code, which the file does not record. That the text files
hold the numbers of the authors' file is checked outside the build, by
`Computation/Exact/check-data.py`, which also compares the words that the kernel reads with the MAT
file. The bases named in the docstrings are how the authors' loader reads the arrays; no definition
here uses them.

Written by `Computation/Exact/data-modules.py` from `provenance.json`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Data.BallEigenpairs

/-- The rows of `eig_val_even` of `eig.mat`, one row of 18 words: the retained even eigenvalues, the
paper's `λ̄_j^U`, in decreasing order. Entry `j` of the one row is the eigenvalue `ν_j`. In the
paper: Section 6.3 and (6.6), the eigenvalue problem of `Q` on `V_N`; (4.13), (4.14) and (4.45) use
the retained pairs. -/
def evenValues : ℕ → ℕ :=
  pinned_hex% 64 18 18 306
    "5d240a4107341d257fdab3d56cb18bc8f89cef3e5483d7373e53f442751091f2"
    (include_str "BallEigenpairs/eig_val_even.hex")

/-- The rows of `eig_vec_even` of `eig.mat`, 1257 rows of 18 words: the coordinates `V` of the
retained even eigenfunctions, `ψ_j = ∑_p V[p, j] b_p`. Entry `(p, j)` is the coordinate of the
retained eigenfunction `ψ_j` on the raw mode `b_p` of the packed Bessel basis of the ball. In the
paper: Section 6.3 and (6.6), the eigenvalue problem of `Q` on `V_N`; (4.13), (4.14) and (4.45) use
the retained pairs. -/
def evenVectors : ℕ → ℕ :=
  pinned_hex% 64 18 22626 384642
    "c492f05ebe56f50237c686cd58f448f888f07074313bd128f6bf74482fcdf7c5"
    (include_str "BallEigenpairs/eig_vec_even.hex")

/-- The rows of `eig_val_odd` of `eig.mat`, one row of 25 words: the retained odd eigenvalues, the
paper's `λ̄_j^v`, in decreasing order. Entry `j` of the one row is the eigenvalue `ν_j`. In the
paper: Section 6.3 and (6.6), the eigenvalue problem of `Q` on `V_N`; (4.13), (4.14) and (4.45) use
the retained pairs. -/
def oddValues : ℕ → ℕ :=
  pinned_hex% 64 25 25 425
    "cde68dd0a5156f894da268d12786f47816b0b4e86542a51cac550bb5fb871067"
    (include_str "BallEigenpairs/eig_val_odd.hex")

/-- The rows of `eig_vec_odd` of `eig.mat`, 1260 rows of 25 words: the coordinates `V` of the
retained odd eigenfunctions, `ψ_j = ∑_p V[p, j] b_p`. Entry `(p, j)` is the coordinate of the
retained eigenfunction `ψ_j` on the raw mode `b_p` of the packed Bessel basis of the ball. In the
paper: Section 6.3 and (6.6), the eigenvalue problem of `Q` on `V_N`; (4.13), (4.14) and (4.45) use
the retained pairs. -/
def oddVectors : ℕ → ℕ :=
  pinned_hex% 64 25 31500 535500
    "1fc612deb4656de425b3c3e20a20af526f770bcd7261cf77ceadac3e02fed21a"
    (include_str "BallEigenpairs/eig_vec_odd.hex")

/-- The four corner words of `evenValues`, read by the kernel, are those of the text file. -/
theorem evenValues_corners : corners evenValues 1 18 =
    [0x402776ea98bd5dcd, 0x3fde5e0bda488031, 0x402776ea98bd5dcd, 0x3fde5e0bda488031] := by
  cega

/-- The four corner words of `evenVectors`, read by the kernel, are those of the text file. -/
theorem evenVectors_corners : corners evenVectors 1257 18 =
    [0xbfb56d9f755f1c6f, 0x3f7482b011e40b3d, 0x3db01c0b48031079, 0x3da38677fadaf23a] := by
  cega

/-- The four corner words of `oddValues`, read by the kernel, are those of the text file. -/
theorem oddValues_corners : corners oddValues 1 25 =
    [0x4045718b9188ef6e, 0x3fdea5b8a98fc54a, 0x4045718b9188ef6e, 0x3fdea5b8a98fc54a] := by
  cega

/-- The four corner words of `oddVectors`, read by the kernel, are those of the text file. -/
theorem oddVectors_corners : corners oddVectors 1260 25 =
    [0x3f9e6fcee9da895a, 0x3f511b1ddd2df188, 0x3d5345fd11a32a17, 0xbdba241b925e9e2f] := by
  cega

end NavierStokes.Nonuniqueness.Exact.Data.BallEigenpairs
