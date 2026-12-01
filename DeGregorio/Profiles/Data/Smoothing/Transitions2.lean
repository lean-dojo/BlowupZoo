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
# Smoothing transitions of regions 42 to 62

The smoothing transitions of these regions, from natural-number checks of every node.
Written by `generate_checks.py`.
-/

@[expose] public section

namespace DeGregorio.Profiles.ReplayTables

open CAS.Numerics

/-- The thirty transitions of each region from 42 to 44 pass the natural-number checks. -/
theorem transitions_checked_42 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (42 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 45 to 47 pass the natural-number checks. -/
theorem transitions_checked_45 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (45 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 48 to 50 pass the natural-number checks. -/
theorem transitions_checked_48 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (48 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 51 to 53 pass the natural-number checks. -/
theorem transitions_checked_51 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (51 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 54 to 56 pass the natural-number checks. -/
theorem transitions_checked_54 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (54 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 57 to 59 pass the natural-number checks. -/
theorem transitions_checked_57 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (57 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 60 to 62 pass the natural-number checks. -/
theorem transitions_checked_60 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (60 + u) + k))) = true := by
  cega [fast]

end DeGregorio.Profiles.ReplayTables
