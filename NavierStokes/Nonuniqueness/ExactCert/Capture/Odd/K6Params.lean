/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Rows
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Vectors
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6U
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6V
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Small
public import CAS.Numerics.LowRankLDL

/-!
# The matrix of the odd certificate of (4.75)

## Motivation

Which integer matrix does the kernel factor for (4.75) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43)?

## The idea

With the centre `c` of the scaled pairing matrix, weights `g_a ≤ 2 ^ 72 K σ_a² e_a` of the
energies, the products `V ≈ c C̃` and weights `t_j ≤ 2 ^ 16 / λ̄_j`, the matrix is `diag(g) - c +
V diag(t) Vᵀ` on a common grid. Its rows are computed by `lowRankRow` from the stored tables;
nothing is stored for it.

## Main results

All for one example, the odd sector and the November data.

* `oddK6Params`, `oddK6Mrow`, `oddK6G`, `oddK6Tw` and the readers of the small tables
  (definitions).
* `oddK6Params_valid`.

## Relations

`lowRankRow`, `PackedLDLParams` (SymLean, `CAS/Numerics/LowRankLDL.lean`); `oddCenterRows`
(`Rows.lean`); level 8's `oddCapEl`. Level 8's twin is `oddK6Mrow` of
`Ball/CaptureCertificates/Odd/K6Params.lean`, with its own weights for `K₆ = 1113/2500`.

## What stays open

Nothing here. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The parameters of the packed `LDLᵀ` rows of the odd certificate. -/
def oddK6Params : PackedLDLParams where
  width := 107
  size := 1260
  rank := 1260
  matrixBits := 73
  factorBits := 37
  residualBits := 43
  scale := 1
  shift := 477778186890955562
  diagonalBound := 1

/-- The weights `t_j` of the low-rank term, with `t_j / 2 ^ 16 ≤ 1 / λ̄_j`. -/
def oddK6Tw (j : ℕ) : ℕ := Nat.sub (slot 64 j (oddK6T.getNat 0)) (slotBias 64)

/-- The diagonal weights `g_a = ⌊445 el_a 2 ^ 32 / 1000⌋`, from level 8's lower energy weights
`el_a ≤ 2 ^ 40 σ_a² e_a`. -/
def oddK6G (a : ℕ) : ℕ := 445 * oddCapEl a * 2 ^ 32 / 1000

/-- The rows of `-c A + diag(g) + V diag(t) Vᵀ`. -/
def oddK6Mrow : ℕ → ℕ :=
  lowRankRow 107 1260 25 2251799813685248 4294967296
    oddCenterRows.getNat oddK6V.getNat oddK6Tw oddK6G

/-- Entry `(i, k)` of the stored rows `oddK6Lz`, as a signed integer. -/
def oddK6Lzf (i k : Fin 25) : ℤ := signedSlot 237 k.val (oddK6Lz.getNat i.val)

/-- Entry `k` of the stored row `oddK6Dz`, as a natural number. -/
def oddK6Dzf (k : Fin 25) : ℕ := Int.toNat (signedSlot 237 k.val (oddK6Dz.getNat 0))

/-- Entry `(i, k)` of the stored rows `oddK6Lk`, as a signed integer. -/
def oddK6Lkf (i k : Fin 25) : ℤ := signedSlot 237 k.val (oddK6Lk.getNat i.val)

/-- Entry `k` of the stored row `oddK6Dk`, as a natural number. -/
def oddK6Dkf (k : Fin 25) : ℕ := Int.toNat (signedSlot 237 k.val (oddK6Dk.getNat 0))

/-- The parameters satisfy the width, rank and no-carry inequalities of the packed rows. -/
theorem oddK6Params_valid : oddK6Params.valid = true := by decide

end NavierStokes.Nonuniqueness.Exact.November
