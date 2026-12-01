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
# The coefficient matrices of entry `1`

The matrices `qMatrix64 1 false` and `qMatrix64 1 true` as biased natural literals computed
during elaboration. The kernel checks every literal by its size and empty slots (`qEdgeOk`) and
by its ten blocks of thirty radial rows against the grid shards (`qBlockOk`), which give the
matrix (`qMatrixLit_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics


/-- The matrix `qMatrix64 1 false` plus the bias. -/
def qMat1fLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 1 false) (zBias 128 45300)))

private theorem qMat1f_edge : qEdgeOk qMat1fLit = true := by decide +kernel

private theorem qMat1f_b0 :
    qBlockOk false qMat1fLit 0 (gridWidth 1 0) (gridLeaf 1 0) = true := by
  decide +kernel

private theorem qMat1f_b1 :
    qBlockOk false qMat1fLit 1 (gridWidth 1 1) (gridLeaf 1 1) = true := by
  decide +kernel

private theorem qMat1f_b2 :
    qBlockOk false qMat1fLit 2 (gridWidth 1 2) (gridLeaf 1 2) = true := by
  decide +kernel

private theorem qMat1f_b3 :
    qBlockOk false qMat1fLit 3 (gridWidth 1 3) (gridLeaf 1 3) = true := by
  decide +kernel

private theorem qMat1f_b4 :
    qBlockOk false qMat1fLit 4 (gridWidth 1 4) (gridLeaf 1 4) = true := by
  decide +kernel

private theorem qMat1f_b5 :
    qBlockOk false qMat1fLit 5 (gridWidth 1 5) (gridLeaf 1 5) = true := by
  decide +kernel

private theorem qMat1f_b6 :
    qBlockOk false qMat1fLit 6 (gridWidth 1 6) (gridLeaf 1 6) = true := by
  decide +kernel

private theorem qMat1f_b7 :
    qBlockOk false qMat1fLit 7 (gridWidth 1 7) (gridLeaf 1 7) = true := by
  decide +kernel

private theorem qMat1f_b8 :
    qBlockOk false qMat1fLit 8 (gridWidth 1 8) (gridLeaf 1 8) = true := by
  decide +kernel

private theorem qMat1f_b9 :
    qBlockOk false qMat1fLit 9 (gridWidth 1 9) (gridLeaf 1 9) = true := by
  decide +kernel

/-- The stored matrix of entry `1` in forward column order,
cast to `ℤ`, equals `qMatrix64 1 false` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat1fLit_eq : (qMat1fLit : ℤ) = qMatrix64 1 false + zBias 128 45300 :=
  qMatrixLit_eq 1 false qMat1f_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat1f_b0, qMat1f_b1, qMat1f_b2, qMat1f_b3, qMat1f_b4,
      qMat1f_b5, qMat1f_b6, qMat1f_b7, qMat1f_b8, qMat1f_b9]


/-- The matrix `qMatrix64 1 true` plus the bias. -/
def qMat1tLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 1 true) (zBias 128 45300)))

private theorem qMat1t_edge : qEdgeOk qMat1tLit = true := by decide +kernel

private theorem qMat1t_b0 :
    qBlockOk true qMat1tLit 0 (gridWidth 1 0) (gridLeaf 1 0) = true := by
  decide +kernel

private theorem qMat1t_b1 :
    qBlockOk true qMat1tLit 1 (gridWidth 1 1) (gridLeaf 1 1) = true := by
  decide +kernel

private theorem qMat1t_b2 :
    qBlockOk true qMat1tLit 2 (gridWidth 1 2) (gridLeaf 1 2) = true := by
  decide +kernel

private theorem qMat1t_b3 :
    qBlockOk true qMat1tLit 3 (gridWidth 1 3) (gridLeaf 1 3) = true := by
  decide +kernel

private theorem qMat1t_b4 :
    qBlockOk true qMat1tLit 4 (gridWidth 1 4) (gridLeaf 1 4) = true := by
  decide +kernel

private theorem qMat1t_b5 :
    qBlockOk true qMat1tLit 5 (gridWidth 1 5) (gridLeaf 1 5) = true := by
  decide +kernel

private theorem qMat1t_b6 :
    qBlockOk true qMat1tLit 6 (gridWidth 1 6) (gridLeaf 1 6) = true := by
  decide +kernel

private theorem qMat1t_b7 :
    qBlockOk true qMat1tLit 7 (gridWidth 1 7) (gridLeaf 1 7) = true := by
  decide +kernel

private theorem qMat1t_b8 :
    qBlockOk true qMat1tLit 8 (gridWidth 1 8) (gridLeaf 1 8) = true := by
  decide +kernel

private theorem qMat1t_b9 :
    qBlockOk true qMat1tLit 9 (gridWidth 1 9) (gridLeaf 1 9) = true := by
  decide +kernel

/-- The stored matrix of entry `1` in reversed column order,
cast to `ℤ`, equals `qMatrix64 1 true` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat1tLit_eq : (qMat1tLit : ℤ) = qMatrix64 1 true + zBias 128 45300 :=
  qMatrixLit_eq 1 true qMat1t_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat1t_b0, qMat1t_b1, qMat1t_b2, qMat1t_b3, qMat1t_b4,
      qMat1t_b5, qMat1t_b6, qMat1t_b7, qMat1t_b8, qMat1t_b9]

end NavierStokes.Nonuniqueness.Ball
