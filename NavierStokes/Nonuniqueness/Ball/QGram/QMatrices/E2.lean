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
# The coefficient matrices of entry `2`

The matrices `qMatrix64 2 false` and `qMatrix64 2 true` as biased natural literals computed
during elaboration. The kernel checks every literal by its size and empty slots (`qEdgeOk`) and
by its ten blocks of thirty radial rows against the grid shards (`qBlockOk`), which give the
matrix (`qMatrixLit_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics


/-- The matrix `qMatrix64 2 false` plus the bias. -/
def qMat2fLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 2 false) (zBias 128 45300)))

private theorem qMat2f_edge : qEdgeOk qMat2fLit = true := by decide +kernel

private theorem qMat2f_b0 :
    qBlockOk false qMat2fLit 0 (gridWidth 2 0) (gridLeaf 2 0) = true := by
  decide +kernel

private theorem qMat2f_b1 :
    qBlockOk false qMat2fLit 1 (gridWidth 2 1) (gridLeaf 2 1) = true := by
  decide +kernel

private theorem qMat2f_b2 :
    qBlockOk false qMat2fLit 2 (gridWidth 2 2) (gridLeaf 2 2) = true := by
  decide +kernel

private theorem qMat2f_b3 :
    qBlockOk false qMat2fLit 3 (gridWidth 2 3) (gridLeaf 2 3) = true := by
  decide +kernel

private theorem qMat2f_b4 :
    qBlockOk false qMat2fLit 4 (gridWidth 2 4) (gridLeaf 2 4) = true := by
  decide +kernel

private theorem qMat2f_b5 :
    qBlockOk false qMat2fLit 5 (gridWidth 2 5) (gridLeaf 2 5) = true := by
  decide +kernel

private theorem qMat2f_b6 :
    qBlockOk false qMat2fLit 6 (gridWidth 2 6) (gridLeaf 2 6) = true := by
  decide +kernel

private theorem qMat2f_b7 :
    qBlockOk false qMat2fLit 7 (gridWidth 2 7) (gridLeaf 2 7) = true := by
  decide +kernel

private theorem qMat2f_b8 :
    qBlockOk false qMat2fLit 8 (gridWidth 2 8) (gridLeaf 2 8) = true := by
  decide +kernel

private theorem qMat2f_b9 :
    qBlockOk false qMat2fLit 9 (gridWidth 2 9) (gridLeaf 2 9) = true := by
  decide +kernel

/-- The stored matrix of entry `2` in forward column order,
cast to `ℤ`, equals `qMatrix64 2 false` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat2fLit_eq : (qMat2fLit : ℤ) = qMatrix64 2 false + zBias 128 45300 :=
  qMatrixLit_eq 2 false qMat2f_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat2f_b0, qMat2f_b1, qMat2f_b2, qMat2f_b3, qMat2f_b4,
      qMat2f_b5, qMat2f_b6, qMat2f_b7, qMat2f_b8, qMat2f_b9]


/-- The matrix `qMatrix64 2 true` plus the bias. -/
def qMat2tLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 2 true) (zBias 128 45300)))

private theorem qMat2t_edge : qEdgeOk qMat2tLit = true := by decide +kernel

private theorem qMat2t_b0 :
    qBlockOk true qMat2tLit 0 (gridWidth 2 0) (gridLeaf 2 0) = true := by
  decide +kernel

private theorem qMat2t_b1 :
    qBlockOk true qMat2tLit 1 (gridWidth 2 1) (gridLeaf 2 1) = true := by
  decide +kernel

private theorem qMat2t_b2 :
    qBlockOk true qMat2tLit 2 (gridWidth 2 2) (gridLeaf 2 2) = true := by
  decide +kernel

private theorem qMat2t_b3 :
    qBlockOk true qMat2tLit 3 (gridWidth 2 3) (gridLeaf 2 3) = true := by
  decide +kernel

private theorem qMat2t_b4 :
    qBlockOk true qMat2tLit 4 (gridWidth 2 4) (gridLeaf 2 4) = true := by
  decide +kernel

private theorem qMat2t_b5 :
    qBlockOk true qMat2tLit 5 (gridWidth 2 5) (gridLeaf 2 5) = true := by
  decide +kernel

private theorem qMat2t_b6 :
    qBlockOk true qMat2tLit 6 (gridWidth 2 6) (gridLeaf 2 6) = true := by
  decide +kernel

private theorem qMat2t_b7 :
    qBlockOk true qMat2tLit 7 (gridWidth 2 7) (gridLeaf 2 7) = true := by
  decide +kernel

private theorem qMat2t_b8 :
    qBlockOk true qMat2tLit 8 (gridWidth 2 8) (gridLeaf 2 8) = true := by
  decide +kernel

private theorem qMat2t_b9 :
    qBlockOk true qMat2tLit 9 (gridWidth 2 9) (gridLeaf 2 9) = true := by
  decide +kernel

/-- The stored matrix of entry `2` in reversed column order,
cast to `ℤ`, equals `qMatrix64 2 true` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat2tLit_eq : (qMat2tLit : ℤ) = qMatrix64 2 true + zBias 128 45300 :=
  qMatrixLit_eq 2 true qMat2t_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat2t_b0, qMat2t_b1, qMat2t_b2, qMat2t_b3, qMat2t_b4,
      qMat2t_b5, qMat2t_b6, qMat2t_b7, qMat2t_b8, qMat2t_b9]

end NavierStokes.Nonuniqueness.Ball
