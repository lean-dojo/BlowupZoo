/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.QMatrixCheck
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Kernel


/-!
# The coefficient matrices of entry `3`

The matrices `qMatrix64 3 false` and `qMatrix64 3 true` as biased natural literals computed
during elaboration. The kernel checks every literal by its size and empty slots (`qEdgeOk`) and
by its ten blocks of thirty radial rows against the grid shards (`qBlockOk`), which give the
matrix (`qMatrixLit_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics


/-- The matrix `qMatrix64 3 false` plus the bias. -/
def qMat3fLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 3 false) (zBias 128 45300)))

private theorem qMat3f_edge : qEdgeOk qMat3fLit = true := by decide +kernel

private theorem qMat3f_b0 :
    qBlockOk false qMat3fLit 0 (gridWidth 3 0) (gridLeaf 3 0) = true := by
  decide +kernel

private theorem qMat3f_b1 :
    qBlockOk false qMat3fLit 1 (gridWidth 3 1) (gridLeaf 3 1) = true := by
  decide +kernel

private theorem qMat3f_b2 :
    qBlockOk false qMat3fLit 2 (gridWidth 3 2) (gridLeaf 3 2) = true := by
  decide +kernel

private theorem qMat3f_b3 :
    qBlockOk false qMat3fLit 3 (gridWidth 3 3) (gridLeaf 3 3) = true := by
  decide +kernel

private theorem qMat3f_b4 :
    qBlockOk false qMat3fLit 4 (gridWidth 3 4) (gridLeaf 3 4) = true := by
  decide +kernel

private theorem qMat3f_b5 :
    qBlockOk false qMat3fLit 5 (gridWidth 3 5) (gridLeaf 3 5) = true := by
  decide +kernel

private theorem qMat3f_b6 :
    qBlockOk false qMat3fLit 6 (gridWidth 3 6) (gridLeaf 3 6) = true := by
  decide +kernel

private theorem qMat3f_b7 :
    qBlockOk false qMat3fLit 7 (gridWidth 3 7) (gridLeaf 3 7) = true := by
  decide +kernel

private theorem qMat3f_b8 :
    qBlockOk false qMat3fLit 8 (gridWidth 3 8) (gridLeaf 3 8) = true := by
  decide +kernel

private theorem qMat3f_b9 :
    qBlockOk false qMat3fLit 9 (gridWidth 3 9) (gridLeaf 3 9) = true := by
  decide +kernel

/-- The stored matrix of entry `3` in forward column order,
cast to `ℤ`, equals `qMatrix64 3 false` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat3fLit_eq : (qMat3fLit : ℤ) = qMatrix64 3 false + zBias 128 45300 :=
  qMatrixLit_eq 3 false qMat3f_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat3f_b0, qMat3f_b1, qMat3f_b2, qMat3f_b3, qMat3f_b4,
      qMat3f_b5, qMat3f_b6, qMat3f_b7, qMat3f_b8, qMat3f_b9]


/-- The matrix `qMatrix64 3 true` plus the bias. -/
def qMat3tLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 3 true) (zBias 128 45300)))

private theorem qMat3t_edge : qEdgeOk qMat3tLit = true := by decide +kernel

private theorem qMat3t_b0 :
    qBlockOk true qMat3tLit 0 (gridWidth 3 0) (gridLeaf 3 0) = true := by
  decide +kernel

private theorem qMat3t_b1 :
    qBlockOk true qMat3tLit 1 (gridWidth 3 1) (gridLeaf 3 1) = true := by
  decide +kernel

private theorem qMat3t_b2 :
    qBlockOk true qMat3tLit 2 (gridWidth 3 2) (gridLeaf 3 2) = true := by
  decide +kernel

private theorem qMat3t_b3 :
    qBlockOk true qMat3tLit 3 (gridWidth 3 3) (gridLeaf 3 3) = true := by
  decide +kernel

private theorem qMat3t_b4 :
    qBlockOk true qMat3tLit 4 (gridWidth 3 4) (gridLeaf 3 4) = true := by
  decide +kernel

private theorem qMat3t_b5 :
    qBlockOk true qMat3tLit 5 (gridWidth 3 5) (gridLeaf 3 5) = true := by
  decide +kernel

private theorem qMat3t_b6 :
    qBlockOk true qMat3tLit 6 (gridWidth 3 6) (gridLeaf 3 6) = true := by
  decide +kernel

private theorem qMat3t_b7 :
    qBlockOk true qMat3tLit 7 (gridWidth 3 7) (gridLeaf 3 7) = true := by
  decide +kernel

private theorem qMat3t_b8 :
    qBlockOk true qMat3tLit 8 (gridWidth 3 8) (gridLeaf 3 8) = true := by
  decide +kernel

private theorem qMat3t_b9 :
    qBlockOk true qMat3tLit 9 (gridWidth 3 9) (gridLeaf 3 9) = true := by
  decide +kernel

/-- The stored matrix of entry `3` in reversed column order,
cast to `ℤ`, equals `qMatrix64 3 true` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat3tLit_eq : (qMat3tLit : ℤ) = qMatrix64 3 true + zBias 128 45300 :=
  qMatrixLit_eq 3 true qMat3t_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat3t_b0, qMat3t_b1, qMat3t_b2, qMat3t_b3, qMat3t_b4,
      qMat3t_b5, qMat3t_b6, qMat3t_b7, qMat3t_b8, qMat3t_b9]

end NavierStokes.Nonuniqueness.Ball
