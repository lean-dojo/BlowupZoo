/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.TransitionBalls
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.TransitionBalls

/-!
# Certified transition bounds for the moments

All 1600 transition rows satisfy the full rational interval predicate. CEGA checks its natural
form `transitionBallCheck` in four ranges of 400 rows (`transitionCheck_of_ball`).
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Numerics

/-- The complete finite numerical certificate for one transition row. -/
def TransitionRowCheck (i : ℕ) : Prop :=
  TransitionCheck i (transitionRow i)

instance (i : ℕ) : Decidable (TransitionRowCheck i) := by
  unfold TransitionRowCheck
  infer_instance

private theorem transition_rows_checked_0 :
    natAll 400 (fun k ↦ transitionBallCheck (0 + k)) = true := by
  cega [fast]

private theorem transition_rows_checked_400 :
    natAll 400 (fun k ↦ transitionBallCheck (400 + k)) = true := by
  cega [fast]

private theorem transition_rows_checked_800 :
    natAll 400 (fun k ↦ transitionBallCheck (800 + k)) = true := by
  cega [fast]

private theorem transition_rows_checked_1200 :
    natAll 400 (fun k ↦ transitionBallCheck (1200 + k)) = true := by
  cega [fast]

/-- All transition rows satisfy their numerical certificates. -/
theorem all_transition_row_checks (i : Fin 1600) : TransitionRowCheck i.val := by
  apply transitionCheck_of_ball i.isLt
  rcases (by omega : i.val < 400 ∨ (400 ≤ i.val ∧ i.val < 800) ∨ (800 ≤ i.val ∧ i.val < 1200) ∨
      1200 ≤ i.val) with h | h | h | h
  · exact natAll_range_spec transition_rows_checked_0 (by omega) (by omega)
  · exact natAll_range_spec transition_rows_checked_400 h.1 (by omega)
  · exact natAll_range_spec transition_rows_checked_800 h.1 (by omega)
  · exact natAll_range_spec transition_rows_checked_1200 h (by omega)

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
