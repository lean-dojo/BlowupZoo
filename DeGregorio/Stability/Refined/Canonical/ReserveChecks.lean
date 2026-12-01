/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.ReserveRanges
public import DeGregorio.Stability.Refined.Canonical.ReserveChecks.Left
public import DeGregorio.Stability.Refined.Canonical.ReserveChecks.Middle
public import DeGregorio.Stability.Refined.Canonical.ReserveChecks.Right
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Refined.Canonical.ReserveRanges

/-!
# The refined reserve on every regular panel

Each check retains the positive inverse denominators, both profile factors
where their cutoffs are supported, and both applicable branches at the step.
The checks are decided on balls (`regularPanelCheck_of_ballCheck`) over ranges of panels.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- Both applicable profile factors pass the reserve check on the regular region. -/
private theorem regular_panels_checked : ∀ j : Fin 7997,
    RegularPanelCheck (1 + j.val) := by
  intro j
  have hj := j.isLt
  apply regularPanelCheck_of_ballCheck (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 401 with h | h
  · exact natAll_range_spec regular_panel_balls_left_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 801 with h | h
  · exact natAll_range_spec regular_panel_balls_left_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 1201 with h | h
  · exact natAll_range_spec regular_panel_balls_left_2 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 1601 with h | h
  · exact natAll_range_spec regular_panel_balls_left_3 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 2001 with h | h
  · exact natAll_range_spec regular_panel_balls_left_4 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 2401 with h | h
  · exact natAll_range_spec regular_panel_balls_left_5 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 2801 with h | h
  · exact natAll_range_spec regular_panel_balls_left_6 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 3200 with h | h
  · exact natAll_range_spec regular_panel_balls_left_7 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 3400 with h | h
  · exact natAll_range_spec regular_panel_balls_middle_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 3600 with h | h
  · exact natAll_range_spec regular_panel_balls_middle_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 3800 with h | h
  · exact natAll_range_spec regular_panel_balls_middle_2 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 4000 with h | h
  · exact natAll_range_spec regular_panel_balls_middle_3 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 4200 with h | h
  · exact natAll_range_spec regular_panel_balls_middle_4 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 4400 with h | h
  · exact natAll_range_spec regular_panel_balls_middle_5 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 4600 with h | h
  · exact natAll_range_spec regular_panel_balls_middle_6 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 4800 with h | h
  · exact natAll_range_spec regular_panel_balls_middle_7 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 5200 with h | h
  · exact natAll_range_spec regular_panel_balls_right_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 5600 with h | h
  · exact natAll_range_spec regular_panel_balls_right_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 6000 with h | h
  · exact natAll_range_spec regular_panel_balls_right_2 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 6400 with h | h
  · exact natAll_range_spec regular_panel_balls_right_3 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 6800 with h | h
  · exact natAll_range_spec regular_panel_balls_right_4 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 7200 with h | h
  · exact natAll_range_spec regular_panel_balls_right_5 (by omega) (by omega)
  rcases Nat.lt_or_ge (1 + j.val) 7600 with h | h
  · exact natAll_range_spec regular_panel_balls_right_6 (by omega) (by omega)
  exact natAll_range_spec regular_panel_balls_right_7 (by omega) (by omega)

/-- Every regular panel satisfies the refined reserve check. -/
theorem all_regular_panels (i : ℕ) (hlo : 1 ≤ i) (hhi : i < 7998) :
    RegularPanelCheck i := by
  simpa only [Fin.val_mk, Nat.add_sub_cancel' hlo] using
    regular_panels_checked ⟨i - 1, by omega⟩

end DeGregorio.Stability.Refined.Canonical
