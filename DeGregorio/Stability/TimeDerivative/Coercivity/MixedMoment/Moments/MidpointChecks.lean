/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.MidpointChecks.High
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.MidpointChecks.Low

/-!
# Certified midpoint bounds

All 7999 regular midpoint rows retain the same denominator, profile, and
kernel comparisons. The singular endpoint belongs to the analytic tail estimate. Their ball
form `midpointBallCheck` is checked in ranges of 1000 rows in `MidpointChecks.Low` and
`MidpointChecks.High` (`midpointRowCheck_of_ball`).
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Numerics

/-- All midpoint rows satisfy their numerical certificates. -/
theorem all_midpoint_row_checks (i : Fin 7999) : MidpointRowCheck i.val := by
  apply midpointRowCheck_of_ball
  have hi := i.isLt
  rcases Nat.lt_or_ge i.val 1000 with h | h
  · exact natAll_range_spec midpoint_balls_checked_0 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 2000 with h | h
  · exact natAll_range_spec midpoint_balls_checked_1000 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 3000 with h | h
  · exact natAll_range_spec midpoint_balls_checked_2000 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 4000 with h | h
  · exact natAll_range_spec midpoint_balls_checked_3000 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 5000 with h | h
  · exact natAll_range_spec midpoint_balls_checked_4000 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 6000 with h | h
  · exact natAll_range_spec midpoint_balls_checked_5000 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 7000 with h | h
  · exact natAll_range_spec midpoint_balls_checked_6000 (by omega) (by omega)
  exact natAll_range_spec midpoint_balls_checked_7000 (by omega) (by omega)

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
