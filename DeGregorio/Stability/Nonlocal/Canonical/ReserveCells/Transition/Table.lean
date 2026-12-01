/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Inputs
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.TableChecks
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Inputs

/-!
# Finite reserve checks in the transition

Each check verifies the actual-data interval denominators and a positive
reserve lower endpoint. Consecutive blocks combine without repeating the
arithmetic; the continuum soundness proof then applies on the closed cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

/-- The complete rational check for one transition cell. -/
def CellCheck (i : Fin 8000) : Prop :=
  InTransition i ∧ Valid (inputs i) ∧ 0 < (reserve (inputs i)).lo

instance (i : Fin 8000) : Decidable (CellCheck i) := by
  unfold CellCheck
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
end

/-!
# Certified reserve signs over complete cell ranges

Every region condition, reciprocal denominator, and positive reserve endpoint is decided on
balls (`cellCheck_of_ballCheck`), over the ranges of cells checked in `TableChecks`.
The analytic soundness theorem then applies these bounds over whole closed cells.
-/

@[expose] public section

open CAS.Numerics IntervalBalls

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

/-- A transition cell passing the ball check passes `CellCheck`. -/
private theorem cellCheck_of_ballCheck {i : Fin 8000} (h : transitionCellBallCheck i.val = true) :
    CellCheck i := by
  simp only [transitionCellBallCheck, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  have hin := inputsBalls_encloses 128 i
  have hC := cutoffBalls_encloses 128 h.1.1.1 h.1.1.2
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, valid_of_validCertain hin hC h.1.2,
    lo_pos_of (reserveBalls_encloses hin hC) h.2⟩

/-- Exact reserve checks on every transition cell from four to six. -/
theorem transition_checked : RangeAll CellCheck 3200 1600 := by
  intro j
  have hj := j.isLt
  refine ⟨by omega, cellCheck_of_ballCheck ?_⟩
  change transitionCellBallCheck (3200 + j.val) = true
  rcases Nat.lt_or_ge (3200 + j.val) 3600 with h | h
  · exact natAll_range_spec transition_cell_balls_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (3200 + j.val) 4000 with h | h
  · exact natAll_range_spec transition_cell_balls_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (3200 + j.val) 4400 with h | h
  · exact natAll_range_spec transition_cell_balls_2 (by omega) (by omega)
  exact natAll_range_spec transition_cell_balls_3 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
end
