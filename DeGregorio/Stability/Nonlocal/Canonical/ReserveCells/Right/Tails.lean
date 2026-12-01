/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.MatrixPositivity
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.Data
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.Data

/-!
# Exact checks of the endpoint tail ranges

A tail range must enclose every closed-cell derivative range from its first
cell through the final support cell. The latter uses the integrated logarithm
bound, rather than an interior curvature bound.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right

/-- Four rational comparisons for every cell remaining in a tail. -/
def TailCheck (j : ℕ) : Prop :=
  ∀ k : Fin 64, j ≤ k.val →
    (profileTail j).lo ≤ (inputs (cellIndex k)).p.lo ∧
    (inputs (cellIndex k)).p.hi ≤ (profileTail j).hi ∧
    (velocityTail j).lo ≤ (Convolution.closedFirstCell (cellIndex k)).lo ∧
    (Convolution.closedFirstCell (cellIndex k)).hi ≤ (velocityTail j).hi

instance (j : ℕ) : Decidable (TailCheck j) := by
  unfold TailCheck
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right
end

/-! # Certified enclosures of all endpoint tails

Each tail interval must contain every remaining closed-cell derivative range.
The finite checker verifies all four comparisons, including the final support cell.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right

open CAS.Numerics

/-- Every tail enclosure contains every derivative cell that it covers. -/
theorem tails_checked : ∀ j : Fin 64, TailCheck j.val := by
  -- One closed check over all tails, so each cell's derivative ranges are computed once.
  have h : natAll 64 (fun j ↦ decide (TailCheck j)) = true := by
    cega [fast]
  intro j
  exact of_decide_eq_true (natAll_spec h j.isLt)

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right
end
