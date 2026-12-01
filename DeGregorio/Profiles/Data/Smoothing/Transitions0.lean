/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.Data.SmoothingTables
public meta import DeGregorio.Profiles.Data.SmoothingTables
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Smoothing transitions of regions 0 to 20

The smoothing transitions of these regions, from natural-number checks of every node.
Written by `generate_checks.py`.
-/

@[expose] public section

namespace DeGregorio.Profiles.ReplayTables

open CAS.Numerics

/-- The thirty transitions of each region from 0 to 2 pass the natural-number checks. -/
theorem transitions_checked_0 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (0 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 3 to 5 pass the natural-number checks. -/
theorem transitions_checked_3 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (3 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 6 to 8 pass the natural-number checks. -/
theorem transitions_checked_6 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (6 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 9 to 11 pass the natural-number checks. -/
theorem transitions_checked_9 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (9 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 12 to 14 pass the natural-number checks. -/
theorem transitions_checked_12 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (12 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 15 to 17 pass the natural-number checks. -/
theorem transitions_checked_15 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (15 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 18 to 20 pass the natural-number checks. -/
theorem transitions_checked_18 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (18 + u) + k))) = true := by
  cega [fast]

end DeGregorio.Profiles.ReplayTables
