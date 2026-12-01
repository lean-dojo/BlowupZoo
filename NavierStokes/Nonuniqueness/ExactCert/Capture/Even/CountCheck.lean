/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountData

/-!
# The dense check of the lower bound of the retained even eigenvalues

## Motivation

Is the `18 × 18` matrix of the lower bound of the retained even eigenvalues positive, and is the
Gram matrix of the energies on the stored eigenvectors close to the identity?

## The idea

The matrix has an `LDLᵀ` factor up to a diagonally dominant residual; the kernel checks the dense
test on the integers. One more test bounds the upper energy weights, and one compares every entry
of the Gram rows of these weights with the identity.

## Main results

* `evenCountDg_le`, `evenCount_check`, `evenGramDefect_check` (one example).

## Relations

`ldltCheck`, `gramCertMatrix` (SymLean and PDEAtlas); `Count.lean` uses the three.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- Every upper energy weight is at most `2 ^ 66`. -/
theorem evenCountDg_le : ∀ k : Fin 1257, (evenCountDg k).natAbs ≤ 2 ^ 66 := by
  cega [fast, batch := 128]

set_option maxHeartbeats 1000000 in
-- A dense check of integers of about 339 bits exceeds the default heartbeat limit.
/-- The matrix `A₁ (G + Gᵀ) - diag(B₁ λ + C₁)` of the lower bound passes the dense `LDLᵀ` test at
scale `2 ^ 339`: `G = C̃ᵀ Ṽ 2 ^ 138 - C̃ᵀ diag(Dg) C̃`, with the weight `4/400` of the stored
eigenvalues and the margin `1/1000`. -/
theorem evenCount_check : ∀ _i : Fin 1, ldltCheck (gramCertMatrix
    (fun i j ↦ signedSlot 159 j.val (evenCountG1Rows i.val) * 2 ^ 138 -
      signedSlot 309 j.val (evenCountG2Rows i.val)) evenK6Lam
    (400 * 1000 * 2 ^ 54)
    (8 * 1 * 1000 * 2 ^ (2 * 100 + 66))
    (2 * 1 * 400 * 2 ^ (2 * 100 + 66 + 54)))
    evenCountLf evenCountDf 339 0 = true := by
  cega [fast]

/-- Every entry of `64 C̃ᵀ diag(Dg) C̃ - 29 · 2 ^ 266 I` is at most `221/10⁸` times
`29 · 2 ^ 266` in absolute value: the Gram matrix of the upper energy weights on the stored
eigenvectors is the identity up to `221·10⁻⁸` in every entry. -/
theorem evenGramDefect_check : ∀ i : Fin 18, CAS.Numerics.natAll 18 (fun j ↦
    Nat.ble ((64 * signedSlot 309 j (evenCountG2Rows i.val) -
      if i.val = j then (29 * 2 ^ 266 : ℤ) else 0).natAbs * 10 ^ 8)
      (221 * (29 * 2 ^ 266))) = true := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
