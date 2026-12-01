/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Rows
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Vectors
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6U
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6V
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Small
public import CAS.Numerics.LowRankLDL

/-!
# The matrix of the even certificate of (4.74)

## Motivation

Which integer matrix does the kernel factor for (4.74) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43)?

## The idea

With the centre `c` of the scaled pairing matrix, weights `g_a ≤ 2 ^ 72 K σ_a² e_a` of the
energies, the products `V ≈ c C̃` and weights `t_j ≤ 2 ^ 16 / λ̄_j`, the matrix is `diag(g) - c +
V diag(t) Vᵀ` on a common grid. Its rows are computed by `lowRankRow` from the stored tables;
nothing is stored for it.

## Main results

All for one example, the even sector and the November data.

* `evenK6Params`, `evenK6Mrow`, `evenK6G`, `evenK6Tw` and the readers of the small tables
  (definitions).
* `evenK6Params_valid`.

## Relations

`lowRankRow`, `PackedLDLParams` (SymLean, `CAS/Numerics/LowRankLDL.lean`); `evenCenterRows`
(`Rows.lean`); level 8's `evenCapEl`. Level 8's twin is `evenK6Mrow` of
`Ball/CaptureCertificates/Even/K6Params.lean`, with its own weights for `K₆ = 1089/2500`.

## What stays open

Nothing here. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The parameters of the packed `LDLᵀ` rows of the even certificate. -/
def evenK6Params : PackedLDLParams where
  width := 104
  size := 1257
  rank := 1257
  matrixBits := 73
  factorBits := 37
  residualBits := 43
  scale := 1
  shift := 477764992751422250
  diagonalBound := 1

/-- The weights `t_j` of the low-rank term, with `t_j / 2 ^ 16 ≤ 1 / λ̄_j`. -/
def evenK6Tw (j : ℕ) : ℕ := Nat.sub (slot 64 j (evenK6T.getNat 0)) (slotBias 64)

/-- The diagonal weights `g_a = ⌊449 el_a 2 ^ 32 / 1000⌋`, from level 8's lower energy weights
`el_a ≤ 2 ^ 40 σ_a² e_a`. -/
def evenK6G (a : ℕ) : ℕ := 449 * evenCapEl a * 2 ^ 32 / 1000

/-- The rows of `-c A + diag(g) + V diag(t) Vᵀ`. -/
def evenK6Mrow : ℕ → ℕ :=
  lowRankRow 104 1257 18 562949953421312 4294967296
    evenCenterRows.getNat evenK6V.getNat evenK6Tw evenK6G

/-- Entry `(i, k)` of the stored rows `evenK6Lz`, as a signed integer. -/
def evenK6Lzf (i k : Fin 18) : ℤ := signedSlot 242 k.val (evenK6Lz.getNat i.val)

/-- Entry `k` of the stored row `evenK6Dz`, as a natural number. -/
def evenK6Dzf (k : Fin 18) : ℕ := Int.toNat (signedSlot 242 k.val (evenK6Dz.getNat 0))

/-- Entry `(i, k)` of the stored rows `evenK6Lk`, as a signed integer. -/
def evenK6Lkf (i k : Fin 18) : ℤ := signedSlot 242 k.val (evenK6Lk.getNat i.val)

/-- Entry `k` of the stored row `evenK6Dk`, as a natural number. -/
def evenK6Dkf (k : Fin 18) : ℕ := Int.toNat (signedSlot 242 k.val (evenK6Dk.getNat 0))

/-- The parameters satisfy the width, rank and no-carry inequalities of the packed rows. -/
theorem evenK6Params_valid : evenK6Params.valid = true := by decide

end NavierStokes.Nonuniqueness.Exact.November
