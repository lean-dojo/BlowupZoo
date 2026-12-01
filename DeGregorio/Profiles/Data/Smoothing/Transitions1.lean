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
# Smoothing transitions of regions 21 to 41

The smoothing transitions of these regions, from natural-number checks of every node.
Written by `generate_checks.py`.
-/

@[expose] public section

namespace DeGregorio.Profiles.ReplayTables

open CAS.Numerics

/-- The thirty transitions of each region from 21 to 23 pass the natural-number checks. -/
theorem transitions_checked_21 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (21 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 24 to 26 pass the natural-number checks. -/
theorem transitions_checked_24 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (24 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 27 to 29 pass the natural-number checks. -/
theorem transitions_checked_27 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (27 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 30 to 32 pass the natural-number checks. -/
theorem transitions_checked_30 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (30 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 33 to 35 pass the natural-number checks. -/
theorem transitions_checked_33 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (33 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 36 to 38 pass the natural-number checks. -/
theorem transitions_checked_36 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (36 + u) + k))) = true := by
  cega [fast]

/-- The thirty transitions of each region from 39 to 41 pass the natural-number checks. -/
theorem transitions_checked_39 :
    natAll 3 (fun u ↦ natAll 30 (fun k ↦ transitionCheck (31 * (39 + u) + k))) = true := by
  cega [fast]

end DeGregorio.Profiles.ReplayTables
