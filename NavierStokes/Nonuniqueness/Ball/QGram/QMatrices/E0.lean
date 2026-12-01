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
# The coefficient matrices of entry `0`

The matrices `qMatrix64 0 false` and `qMatrix64 0 true` as biased natural literals computed
during elaboration. The kernel checks every literal by its size and empty slots (`qEdgeOk`) and
by its ten blocks of thirty radial rows against the grid shards (`qBlockOk`), which give the
matrix (`qMatrixLit_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics


/-- The matrix `qMatrix64 0 false` plus the bias. -/
def qMat0fLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 0 false) (zBias 128 45300)))

private theorem qMat0f_edge : qEdgeOk qMat0fLit = true := by decide +kernel

private theorem qMat0f_b0 :
    qBlockOk false qMat0fLit 0 (gridWidth 0 0) (gridLeaf 0 0) = true := by
  decide +kernel

private theorem qMat0f_b1 :
    qBlockOk false qMat0fLit 1 (gridWidth 0 1) (gridLeaf 0 1) = true := by
  decide +kernel

private theorem qMat0f_b2 :
    qBlockOk false qMat0fLit 2 (gridWidth 0 2) (gridLeaf 0 2) = true := by
  decide +kernel

private theorem qMat0f_b3 :
    qBlockOk false qMat0fLit 3 (gridWidth 0 3) (gridLeaf 0 3) = true := by
  decide +kernel

private theorem qMat0f_b4 :
    qBlockOk false qMat0fLit 4 (gridWidth 0 4) (gridLeaf 0 4) = true := by
  decide +kernel

private theorem qMat0f_b5 :
    qBlockOk false qMat0fLit 5 (gridWidth 0 5) (gridLeaf 0 5) = true := by
  decide +kernel

private theorem qMat0f_b6 :
    qBlockOk false qMat0fLit 6 (gridWidth 0 6) (gridLeaf 0 6) = true := by
  decide +kernel

private theorem qMat0f_b7 :
    qBlockOk false qMat0fLit 7 (gridWidth 0 7) (gridLeaf 0 7) = true := by
  decide +kernel

private theorem qMat0f_b8 :
    qBlockOk false qMat0fLit 8 (gridWidth 0 8) (gridLeaf 0 8) = true := by
  decide +kernel

private theorem qMat0f_b9 :
    qBlockOk false qMat0fLit 9 (gridWidth 0 9) (gridLeaf 0 9) = true := by
  decide +kernel

/-- The stored matrix of entry `0` in forward column order,
cast to `ℤ`, equals `qMatrix64 0 false` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat0fLit_eq : (qMat0fLit : ℤ) = qMatrix64 0 false + zBias 128 45300 :=
  qMatrixLit_eq 0 false qMat0f_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat0f_b0, qMat0f_b1, qMat0f_b2, qMat0f_b3, qMat0f_b4,
      qMat0f_b5, qMat0f_b6, qMat0f_b7, qMat0f_b8, qMat0f_b9]


/-- The matrix `qMatrix64 0 true` plus the bias. -/
def qMat0tLit : ℕ := computed_nat% (Int.toNat (Int.add (qMatrix64 0 true) (zBias 128 45300)))

private theorem qMat0t_edge : qEdgeOk qMat0tLit = true := by decide +kernel

private theorem qMat0t_b0 :
    qBlockOk true qMat0tLit 0 (gridWidth 0 0) (gridLeaf 0 0) = true := by
  decide +kernel

private theorem qMat0t_b1 :
    qBlockOk true qMat0tLit 1 (gridWidth 0 1) (gridLeaf 0 1) = true := by
  decide +kernel

private theorem qMat0t_b2 :
    qBlockOk true qMat0tLit 2 (gridWidth 0 2) (gridLeaf 0 2) = true := by
  decide +kernel

private theorem qMat0t_b3 :
    qBlockOk true qMat0tLit 3 (gridWidth 0 3) (gridLeaf 0 3) = true := by
  decide +kernel

private theorem qMat0t_b4 :
    qBlockOk true qMat0tLit 4 (gridWidth 0 4) (gridLeaf 0 4) = true := by
  decide +kernel

private theorem qMat0t_b5 :
    qBlockOk true qMat0tLit 5 (gridWidth 0 5) (gridLeaf 0 5) = true := by
  decide +kernel

private theorem qMat0t_b6 :
    qBlockOk true qMat0tLit 6 (gridWidth 0 6) (gridLeaf 0 6) = true := by
  decide +kernel

private theorem qMat0t_b7 :
    qBlockOk true qMat0tLit 7 (gridWidth 0 7) (gridLeaf 0 7) = true := by
  decide +kernel

private theorem qMat0t_b8 :
    qBlockOk true qMat0tLit 8 (gridWidth 0 8) (gridLeaf 0 8) = true := by
  decide +kernel

private theorem qMat0t_b9 :
    qBlockOk true qMat0tLit 9 (gridWidth 0 9) (gridLeaf 0 9) = true := by
  decide +kernel

/-- The stored matrix of entry `0` in reversed column order,
cast to `ℤ`, equals `qMatrix64 0 true` plus `zBias 128 45300`. Its `128`-bit coefficient slots
use scale `2^64`. -/
theorem qMat0tLit_eq : (qMat0tLit : ℤ) = qMatrix64 0 true + zBias 128 45300 :=
  qMatrixLit_eq 0 true qMat0t_edge fun b hb ↦ by
    interval_cases b
    exacts [qMat0t_b0, qMat0t_b1, qMat0t_b2, qMat0t_b3, qMat0t_b4,
      qMat0t_b5, qMat0t_b6, qMat0t_b7, qMat0t_b8, qMat0t_b9]

end NavierStokes.Nonuniqueness.Ball
