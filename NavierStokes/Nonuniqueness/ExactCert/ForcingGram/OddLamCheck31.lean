/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLam

/-!
# The coefficient rows `75` to `149` of the group `3` of the odd class are checked

## Motivation

The second stage of the columns of the raw eigenfunction reads its coefficient rows from the
literal `forcingLamLit3`. Are the rows `75` to `149` those of their definition, and
are their coefficients small enough for the slots of the second stage?

## The idea

Yes: for each row the kernel reads the row from the literal, computes `oddLamRowSpec 3 l` from
the stored conversion rows, compares, and tests that every coefficient is below `2⁶⁸`. The rows
are taken in three ranges of 25, one declaration each.

## Main results

* `forcingLamLit3_check1` (one example): for `75 ≤ l < 150` the stored row is
  `oddLamRowSpec 3 l`, and `oddLamBoundOk 3 l` holds.

## Relations

`oddLamRowSpec`, `oddLamBoundOk` are those of `Exact/Transport/NovemberPrograms.lean`. Twin of
level 8's `EvenInteraction.evenLamLit0_check0`
(`Profile/FiniteRank/EvenInteraction/KernelLam00.lean`). `OddLamChecks.lean` collects the twelve
modules.

## What stays open

Nothing here.
Written by `Computation/Exact/generate-forcing-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- The stored coefficient rows `75` to `99` of the group `3` are the rows of
their definition, and every coefficient is below `2⁶⁸`. -/
theorem forcingLamLit3_check1_0 : ∀ l < 25,
    slotLookup (160 * 601 * groupSize 3) 0 8 forcingLamLit3 (l + 75) =
      oddLamRowSpec 3 (l + 75) ∧ oddLamBoundOk 3 (l + 75) = true := by
  cega

/-- The stored coefficient rows `100` to `124` of the group `3` are the rows of
their definition, and every coefficient is below `2⁶⁸`. -/
theorem forcingLamLit3_check1_1 : ∀ l < 25,
    slotLookup (160 * 601 * groupSize 3) 0 8 forcingLamLit3 (l + 100) =
      oddLamRowSpec 3 (l + 100) ∧ oddLamBoundOk 3 (l + 100) = true := by
  cega

/-- The stored coefficient rows `125` to `149` of the group `3` are the rows of
their definition, and every coefficient is below `2⁶⁸`. -/
theorem forcingLamLit3_check1_2 : ∀ l < 25,
    slotLookup (160 * 601 * groupSize 3) 0 8 forcingLamLit3 (l + 125) =
      oddLamRowSpec 3 (l + 125) ∧ oddLamBoundOk 3 (l + 125) = true := by
  cega

/-- For `75 ≤ l < 150`, the stored coefficient row `l` of the group `3` is the row of its
definition, and every coefficient is below `2⁶⁸`. -/
theorem forcingLamLit3_check1 : ∀ l, 75 ≤ l → l < 150 →
    slotLookup (160 * 601 * groupSize 3) 0 8 forcingLamLit3 l =
      oddLamRowSpec 3 l ∧ oddLamBoundOk 3 l = true := by
  intro l h₁ h₂
  by_cases h0 : l < 100
  · have h := forcingLamLit3_check1_0 (l - 75) (by omega)
    rwa [Nat.sub_add_cancel (show 75 ≤ l by omega)] at h
  by_cases h1 : l < 125
  · have h := forcingLamLit3_check1_1 (l - 100) (by omega)
    rwa [Nat.sub_add_cancel (show 100 ≤ l by omega)] at h
  have h := forcingLamLit3_check1_2 (l - 125) (by omega)
  rwa [Nat.sub_add_cancel (show 125 ≤ l by omega)] at h

end NavierStokes.Nonuniqueness.Exact.November
