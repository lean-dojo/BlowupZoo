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
# The coefficient matrices of entry `4`

The matrices `qMatrix64 4 false` and `qMatrix64 4 true` as biased natural literals computed
during elaboration. The kernel checks every literal by its size and empty slots (`qEdgeOk`) and
by its ten blocks of thirty radial rows against the grid shards (`qBlockOk`), which give the
matrix (`qMatrixLit_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics


/-- The matrix `qMatrix64 4 false` plus the bias. -/
def qMat4fLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 4 false) (zBias 128 45300)))

private theorem qMat4f_edge : qEdgeOk qMat4fLit = true := by decide +kernel

private theorem qMat4f_b0 :
    qBlockOk false qMat4fLit 0 (gridWidth 4 0) (gridLeaf 4 0) = true := by
  decide +kernel

private theorem qMat4f_b1 :
    qBlockOk false qMat4fLit 1 (gridWidth 4 1) (gridLeaf 4 1) = true := by
  decide +kernel

private theorem qMat4f_b2 :
    qBlockOk false qMat4fLit 2 (gridWidth 4 2) (gridLeaf 4 2) = true := by
  decide +kernel

private theorem qMat4f_b3 :
    qBlockOk false qMat4fLit 3 (gridWidth 4 3) (gridLeaf 4 3) = true := by
  decide +kernel

private theorem qMat4f_b4 :
    qBlockOk false qMat4fLit 4 (gridWidth 4 4) (gridLeaf 4 4) = true := by
  decide +kernel

private theorem qMat4f_b5 :
    qBlockOk false qMat4fLit 5 (gridWidth 4 5) (gridLeaf 4 5) = true := by
  decide +kernel

private theorem qMat4f_b6 :
    qBlockOk false qMat4fLit 6 (gridWidth 4 6) (gridLeaf 4 6) = true := by
  decide +kernel

private theorem qMat4f_b7 :
    qBlockOk false qMat4fLit 7 (gridWidth 4 7) (gridLeaf 4 7) = true := by
  decide +kernel

private theorem qMat4f_b8 :
    qBlockOk false qMat4fLit 8 (gridWidth 4 8) (gridLeaf 4 8) = true := by
  decide +kernel

private theorem qMat4f_b9 :
    qBlockOk false qMat4fLit 9 (gridWidth 4 9) (gridLeaf 4 9) = true := by
  decide +kernel

/-- The stored matrix of entry `4` in forward column order,
cast to `ℤ`, equals `qMatrix64 4 false` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat4fLit_eq : (qMat4fLit : ℤ) = qMatrix64 4 false + zBias 128 45300 :=
  qMatrixLit_eq 4 false qMat4f_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat4f_b0, qMat4f_b1, qMat4f_b2, qMat4f_b3, qMat4f_b4,
      qMat4f_b5, qMat4f_b6, qMat4f_b7, qMat4f_b8, qMat4f_b9]


/-- The matrix `qMatrix64 4 true` plus the bias. -/
def qMat4tLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 4 true) (zBias 128 45300)))

private theorem qMat4t_edge : qEdgeOk qMat4tLit = true := by decide +kernel

private theorem qMat4t_b0 :
    qBlockOk true qMat4tLit 0 (gridWidth 4 0) (gridLeaf 4 0) = true := by
  decide +kernel

private theorem qMat4t_b1 :
    qBlockOk true qMat4tLit 1 (gridWidth 4 1) (gridLeaf 4 1) = true := by
  decide +kernel

private theorem qMat4t_b2 :
    qBlockOk true qMat4tLit 2 (gridWidth 4 2) (gridLeaf 4 2) = true := by
  decide +kernel

private theorem qMat4t_b3 :
    qBlockOk true qMat4tLit 3 (gridWidth 4 3) (gridLeaf 4 3) = true := by
  decide +kernel

private theorem qMat4t_b4 :
    qBlockOk true qMat4tLit 4 (gridWidth 4 4) (gridLeaf 4 4) = true := by
  decide +kernel

private theorem qMat4t_b5 :
    qBlockOk true qMat4tLit 5 (gridWidth 4 5) (gridLeaf 4 5) = true := by
  decide +kernel

private theorem qMat4t_b6 :
    qBlockOk true qMat4tLit 6 (gridWidth 4 6) (gridLeaf 4 6) = true := by
  decide +kernel

private theorem qMat4t_b7 :
    qBlockOk true qMat4tLit 7 (gridWidth 4 7) (gridLeaf 4 7) = true := by
  decide +kernel

private theorem qMat4t_b8 :
    qBlockOk true qMat4tLit 8 (gridWidth 4 8) (gridLeaf 4 8) = true := by
  decide +kernel

private theorem qMat4t_b9 :
    qBlockOk true qMat4tLit 9 (gridWidth 4 9) (gridLeaf 4 9) = true := by
  decide +kernel

/-- The stored matrix of entry `4` in reversed column order,
cast to `ℤ`, equals `qMatrix64 4 true` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat4tLit_eq : (qMat4tLit : ℤ) = qMatrix64 4 true + zBias 128 45300 :=
  qMatrixLit_eq 4 true qMat4t_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat4t_b0, qMat4t_b1, qMat4t_b2, qMat4t_b3, qMat4t_b4,
      qMat4t_b5, qMat4t_b6, qMat4t_b7, qMat4t_b8, qMat4t_b9]

end NavierStokes.Nonuniqueness.Ball
