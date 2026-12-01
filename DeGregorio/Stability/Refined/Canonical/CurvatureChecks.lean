/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureRanges
public import DeGregorio.Stability.Refined.Canonical.CurvatureChecks.Left
public import DeGregorio.Stability.Refined.Canonical.CurvatureChecks.Middle
public import DeGregorio.Stability.Refined.Canonical.CurvatureChecks.Right
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Refined.Canonical.CurvatureRanges

/-!
# Weighted-curvature signs on the comparison region

The rational calculation retains both source integrals, the support
coefficients, and every denominator check. Its successful nonnegative
enclosure supplies the signs used by the fine comparison mesh. The checks are
decided on balls (`curvatureFactorCheck_of_ballCheck`) over ranges of panels.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- Every coarse panel used by the fine comparison has its certified factor sign. -/
theorem curvature_factor_check : ∀ i : Fin 8000,
    400 ≤ i.val → i.val < 7600 → curvatureFactorCheck i.val = true := by
  intro i hlo hhi
  apply curvatureFactorCheck_of_ballCheck i.isLt
  rcases Nat.lt_or_ge i.val 1000 with h | h
  · exact natAll_range_spec curvature_factor_balls_0 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 1600 with h | h
  · exact natAll_range_spec curvature_factor_balls_1 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 2200 with h | h
  · exact natAll_range_spec curvature_factor_balls_2 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 2800 with h | h
  · exact natAll_range_spec curvature_factor_balls_3 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 3400 with h | h
  · exact natAll_range_spec curvature_factor_balls_4 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 4000 with h | h
  · exact natAll_range_spec curvature_factor_balls_5 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 4600 with h | h
  · exact natAll_range_spec curvature_factor_balls_6 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 5200 with h | h
  · exact natAll_range_spec curvature_factor_balls_7 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 5800 with h | h
  · exact natAll_range_spec curvature_factor_balls_8 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 6400 with h | h
  · exact natAll_range_spec curvature_factor_balls_9 (by omega) (by omega)
  rcases Nat.lt_or_ge i.val 7000 with h | h
  · exact natAll_range_spec curvature_factor_balls_10 (by omega) (by omega)
  exact natAll_range_spec curvature_factor_balls_11 (by omega) (by omega)

end DeGregorio.Stability.Refined.Canonical
