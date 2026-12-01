/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.Data.Smoothing.Transitions0
public import DeGregorio.Profiles.Data.Smoothing.Transitions1
public import DeGregorio.Profiles.Data.Smoothing.Transitions2
public meta import DeGregorio.Profiles.Data.SmoothingTables
public import CAS.Numerics.PairChecks
public import CAS.Numerics.Tactic

/-!
# Checks of the smoothing replay

The initial windows and all transitions of the smoothing replay pass their natural-number
checks. Written with the transition modules by `generate_checks.py`.
-/

@[expose] public section

namespace DeGregorio.Profiles.ReplayTables

open CAS.Numerics

/-- The initial window of every region agrees with the original words. -/
theorem initial_checked : natAll 63 (fun r ↦ initialCheck (31 * r)) = true := by
  cega [fast]

/-- The thirty transitions of every region pass the natural-number checks. -/
theorem transitions_checked {r : ℕ} (hr : r < 63) :
    natAll 30 (fun k ↦ transitionCheck (31 * r + k)) = true := by
  by_cases h3 : r < 3
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_0 (by omega) (by omega)
  by_cases h6 : r < 6
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_3 (by omega) (by omega)
  by_cases h9 : r < 9
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_6 (by omega) (by omega)
  by_cases h12 : r < 12
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_9 (by omega) (by omega)
  by_cases h15 : r < 15
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_12 (by omega) (by omega)
  by_cases h18 : r < 18
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_15 (by omega) (by omega)
  by_cases h21 : r < 21
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_18 (by omega) (by omega)
  by_cases h24 : r < 24
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_21 (by omega) (by omega)
  by_cases h27 : r < 27
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_24 (by omega) (by omega)
  by_cases h30 : r < 30
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_27 (by omega) (by omega)
  by_cases h33 : r < 33
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_30 (by omega) (by omega)
  by_cases h36 : r < 36
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_33 (by omega) (by omega)
  by_cases h39 : r < 39
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_36 (by omega) (by omega)
  by_cases h42 : r < 42
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_39 (by omega) (by omega)
  by_cases h45 : r < 45
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_42 (by omega) (by omega)
  by_cases h48 : r < 48
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_45 (by omega) (by omega)
  by_cases h51 : r < 51
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_48 (by omega) (by omega)
  by_cases h54 : r < 54
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_51 (by omega) (by omega)
  by_cases h57 : r < 57
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_54 (by omega) (by omega)
  by_cases h60 : r < 60
  · exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
      transitions_checked_57 (by omega) (by omega)
  exact natAll_range_spec (p := fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * u + k)))
    transitions_checked_60 (by omega) (by omega)

end DeGregorio.Profiles.ReplayTables
