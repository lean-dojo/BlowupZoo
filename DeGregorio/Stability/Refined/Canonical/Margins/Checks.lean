/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.Ranges
public import DeGregorio.Stability.Refined.Canonical.Margins.Checks.Left
public import DeGregorio.Stability.Refined.Canonical.Margins.Checks.MiddleLeft
public import DeGregorio.Stability.Refined.Canonical.Margins.Checks.MiddleRight
public import DeGregorio.Stability.Refined.Canonical.Margins.Checks.Right
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Refined.Canonical.Margins.Ranges

/-!
# Comparison margins on the complete profile mesh

The finite check verifies both applicable factor margins on every cell.
Whole-panel transfer and the separate endpoint collars remain analytic
arguments in the margin bounds. The cells `1` to `7998` are decided on balls
(`marginCellCheck_of_ballCheck`) over ranges of cells; the first and last cells pass by the
support restriction of the check.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open CAS.Numerics

/-- Both applicable comparison margins pass the rational check on every cell. -/
theorem margin_cells_checked : ∀ i : Fin 8000, marginCellCheck i.val = true := by
  intro i
  by_cases hr : 1 ≤ i.val ∧ i.val < 7999
  · obtain ⟨hlo, hhi⟩ := hr
    apply marginCellCheck_of_ballCheck i.isLt
    rcases Nat.lt_or_ge i.val 501 with h | h
    · exact natAll_range_spec margin_cell_balls_0 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 1001 with h | h
    · exact natAll_range_spec margin_cell_balls_1 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 1501 with h | h
    · exact natAll_range_spec margin_cell_balls_2 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 2001 with h | h
    · exact natAll_range_spec margin_cell_balls_3 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 2501 with h | h
    · exact natAll_range_spec margin_cell_balls_4 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 3001 with h | h
    · exact natAll_range_spec margin_cell_balls_5 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 3501 with h | h
    · exact natAll_range_spec margin_cell_balls_6 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 4001 with h | h
    · exact natAll_range_spec margin_cell_balls_7 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 4501 with h | h
    · exact natAll_range_spec margin_cell_balls_8 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 5001 with h | h
    · exact natAll_range_spec margin_cell_balls_9 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 5501 with h | h
    · exact natAll_range_spec margin_cell_balls_10 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 6001 with h | h
    · exact natAll_range_spec margin_cell_balls_11 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 6501 with h | h
    · exact natAll_range_spec margin_cell_balls_12 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 7001 with h | h
    · exact natAll_range_spec margin_cell_balls_13 (by omega) (by omega)
    rcases Nat.lt_or_ge i.val 7501 with h | h
    · exact natAll_range_spec margin_cell_balls_14 (by omega) (by omega)
    exact natAll_range_spec margin_cell_balls_15 (by omega) (by omega)
  · exact marginCellCheck_of_not_mem hr

end DeGregorio.Stability.Refined.Canonical.Margins
