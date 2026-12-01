/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.DensityCells
public import DeGregorio.Stability.Refined.Canonical.DensityChecks.Left
public import DeGregorio.Stability.Refined.Canonical.DensityChecks.Middle
public import DeGregorio.Stability.Refined.Canonical.DensityChecks.Right
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Refined.Canonical.DensityCells

/-!
# Derivative density on all interior cells

The check retains each positive denominator and the density bound `-1/4`; it is decided on
balls (`derivativeDensityCellCheck_of_ballCheck`) over ranges of cells.
The origin and right endpoint collars have their own analytic estimates.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- Every interior cell satisfies the canonical density check. -/
theorem derivativeDensityCellCheck_interior : ∀ i : Fin 8000,
    80 ≤ i.val → i.val < 7984 → DerivativeDensityCellCheck i := by
  intro i hlo hhi
  apply derivativeDensityCellCheck_of_ballCheck
  rcases Nat.lt_or_ge (i.val) 520 with h | h
  · exact natAll_range_spec density_cell_balls_left_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 960 with h | h
  · exact natAll_range_spec density_cell_balls_left_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 1400 with h | h
  · exact natAll_range_spec density_cell_balls_left_2 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 1840 with h | h
  · exact natAll_range_spec density_cell_balls_left_3 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 2280 with h | h
  · exact natAll_range_spec density_cell_balls_left_4 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 2720 with h | h
  · exact natAll_range_spec density_cell_balls_left_5 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 3160 with h | h
  · exact natAll_range_spec density_cell_balls_middle_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 3600 with h | h
  · exact natAll_range_spec density_cell_balls_middle_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 4040 with h | h
  · exact natAll_range_spec density_cell_balls_middle_2 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 4480 with h | h
  · exact natAll_range_spec density_cell_balls_middle_3 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 4920 with h | h
  · exact natAll_range_spec density_cell_balls_middle_4 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 5360 with h | h
  · exact natAll_range_spec density_cell_balls_middle_5 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 5800 with h | h
  · exact natAll_range_spec density_cell_balls_right_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 6240 with h | h
  · exact natAll_range_spec density_cell_balls_right_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 6680 with h | h
  · exact natAll_range_spec density_cell_balls_right_2 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 7120 with h | h
  · exact natAll_range_spec density_cell_balls_right_3 (by omega) (by omega)
  rcases Nat.lt_or_ge (i.val) 7560 with h | h
  · exact natAll_range_spec density_cell_balls_right_4 (by omega) (by omega)
  exact natAll_range_spec density_cell_balls_right_5 (by omega) (by omega)

end DeGregorio.Stability.Refined.Canonical
