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
# The coefficient matrices of entry `5`

The matrices `qMatrix64 5 false` and `qMatrix64 5 true` as biased natural literals computed
during elaboration. The kernel checks every literal by its size and empty slots (`qEdgeOk`) and
by its ten blocks of thirty radial rows against the grid shards (`qBlockOk`), which give the
matrix (`qMatrixLit_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics


/-- The matrix `qMatrix64 5 false` plus the bias. -/
def qMat5fLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 5 false) (zBias 128 45300)))

private theorem qMat5f_edge : qEdgeOk qMat5fLit = true := by decide +kernel

private theorem qMat5f_b0 :
    qBlockOk false qMat5fLit 0 (gridWidth 5 0) (gridLeaf 5 0) = true := by
  decide +kernel

private theorem qMat5f_b1 :
    qBlockOk false qMat5fLit 1 (gridWidth 5 1) (gridLeaf 5 1) = true := by
  decide +kernel

private theorem qMat5f_b2 :
    qBlockOk false qMat5fLit 2 (gridWidth 5 2) (gridLeaf 5 2) = true := by
  decide +kernel

private theorem qMat5f_b3 :
    qBlockOk false qMat5fLit 3 (gridWidth 5 3) (gridLeaf 5 3) = true := by
  decide +kernel

private theorem qMat5f_b4 :
    qBlockOk false qMat5fLit 4 (gridWidth 5 4) (gridLeaf 5 4) = true := by
  decide +kernel

private theorem qMat5f_b5 :
    qBlockOk false qMat5fLit 5 (gridWidth 5 5) (gridLeaf 5 5) = true := by
  decide +kernel

private theorem qMat5f_b6 :
    qBlockOk false qMat5fLit 6 (gridWidth 5 6) (gridLeaf 5 6) = true := by
  decide +kernel

private theorem qMat5f_b7 :
    qBlockOk false qMat5fLit 7 (gridWidth 5 7) (gridLeaf 5 7) = true := by
  decide +kernel

private theorem qMat5f_b8 :
    qBlockOk false qMat5fLit 8 (gridWidth 5 8) (gridLeaf 5 8) = true := by
  decide +kernel

private theorem qMat5f_b9 :
    qBlockOk false qMat5fLit 9 (gridWidth 5 9) (gridLeaf 5 9) = true := by
  decide +kernel

/-- The stored matrix of entry `5` in forward column order,
cast to `ℤ`, equals `qMatrix64 5 false` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat5fLit_eq : (qMat5fLit : ℤ) = qMatrix64 5 false + zBias 128 45300 :=
  qMatrixLit_eq 5 false qMat5f_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat5f_b0, qMat5f_b1, qMat5f_b2, qMat5f_b3, qMat5f_b4,
      qMat5f_b5, qMat5f_b6, qMat5f_b7, qMat5f_b8, qMat5f_b9]


/-- The matrix `qMatrix64 5 true` plus the bias. -/
def qMat5tLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 5 true) (zBias 128 45300)))

private theorem qMat5t_edge : qEdgeOk qMat5tLit = true := by decide +kernel

private theorem qMat5t_b0 :
    qBlockOk true qMat5tLit 0 (gridWidth 5 0) (gridLeaf 5 0) = true := by
  decide +kernel

private theorem qMat5t_b1 :
    qBlockOk true qMat5tLit 1 (gridWidth 5 1) (gridLeaf 5 1) = true := by
  decide +kernel

private theorem qMat5t_b2 :
    qBlockOk true qMat5tLit 2 (gridWidth 5 2) (gridLeaf 5 2) = true := by
  decide +kernel

private theorem qMat5t_b3 :
    qBlockOk true qMat5tLit 3 (gridWidth 5 3) (gridLeaf 5 3) = true := by
  decide +kernel

private theorem qMat5t_b4 :
    qBlockOk true qMat5tLit 4 (gridWidth 5 4) (gridLeaf 5 4) = true := by
  decide +kernel

private theorem qMat5t_b5 :
    qBlockOk true qMat5tLit 5 (gridWidth 5 5) (gridLeaf 5 5) = true := by
  decide +kernel

private theorem qMat5t_b6 :
    qBlockOk true qMat5tLit 6 (gridWidth 5 6) (gridLeaf 5 6) = true := by
  decide +kernel

private theorem qMat5t_b7 :
    qBlockOk true qMat5tLit 7 (gridWidth 5 7) (gridLeaf 5 7) = true := by
  decide +kernel

private theorem qMat5t_b8 :
    qBlockOk true qMat5tLit 8 (gridWidth 5 8) (gridLeaf 5 8) = true := by
  decide +kernel

private theorem qMat5t_b9 :
    qBlockOk true qMat5tLit 9 (gridWidth 5 9) (gridLeaf 5 9) = true := by
  decide +kernel

/-- The stored matrix of entry `5` in reversed column order,
cast to `ℤ`, equals `qMatrix64 5 true` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat5tLit_eq : (qMat5tLit : ℤ) = qMatrix64 5 true + zBias 128 45300 :=
  qMatrixLit_eq 5 true qMat5t_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat5t_b0, qMat5t_b1, qMat5t_b2, qMat5t_b3, qMat5t_b4,
      qMat5t_b5, qMat5t_b6, qMat5t_b7, qMat5t_b8, qMat5t_b9]

end NavierStokes.Nonuniqueness.Ball
