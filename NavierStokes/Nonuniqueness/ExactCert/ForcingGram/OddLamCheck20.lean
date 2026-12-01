/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLam

/-!
# The coefficient rows `0` to `74` of the group `2` of the odd class are checked

## Motivation

The second stage of the columns of the raw eigenfunction reads its coefficient rows from the
literal `forcingLamLit2`. Are the rows `0` to `74` those of their definition, and
are their coefficients small enough for the slots of the second stage?

## The idea

Yes: for each row the kernel reads the row from the literal, computes `oddLamRowSpec 2 l` from
the stored conversion rows, compares, and tests that every coefficient is below `2⁶⁸`. The rows
are taken in three ranges of 25, one declaration each.

## Main results

* `forcingLamLit2_check0` (one example): for `0 ≤ l < 75` the stored row is
  `oddLamRowSpec 2 l`, and `oddLamBoundOk 2 l` holds.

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

/-- The stored coefficient rows `0` to `24` of the group `2` are the rows of
their definition, and every coefficient is below `2⁶⁸`. -/
theorem forcingLamLit2_check0_0 : ∀ l < 25,
    slotLookup (160 * 601 * groupSize 2) 0 8 forcingLamLit2 (l + 0) =
      oddLamRowSpec 2 (l + 0) ∧ oddLamBoundOk 2 (l + 0) = true := by
  cega

/-- The stored coefficient rows `25` to `49` of the group `2` are the rows of
their definition, and every coefficient is below `2⁶⁸`. -/
theorem forcingLamLit2_check0_1 : ∀ l < 25,
    slotLookup (160 * 601 * groupSize 2) 0 8 forcingLamLit2 (l + 25) =
      oddLamRowSpec 2 (l + 25) ∧ oddLamBoundOk 2 (l + 25) = true := by
  cega

/-- The stored coefficient rows `50` to `74` of the group `2` are the rows of
their definition, and every coefficient is below `2⁶⁸`. -/
theorem forcingLamLit2_check0_2 : ∀ l < 25,
    slotLookup (160 * 601 * groupSize 2) 0 8 forcingLamLit2 (l + 50) =
      oddLamRowSpec 2 (l + 50) ∧ oddLamBoundOk 2 (l + 50) = true := by
  cega

/-- For `0 ≤ l < 75`, the stored coefficient row `l` of the group `2` is the row of its
definition, and every coefficient is below `2⁶⁸`. -/
theorem forcingLamLit2_check0 : ∀ l, 0 ≤ l → l < 75 →
    slotLookup (160 * 601 * groupSize 2) 0 8 forcingLamLit2 l =
      oddLamRowSpec 2 l ∧ oddLamBoundOk 2 l = true := by
  intro l h₁ h₂
  by_cases h0 : l < 25
  · have h := forcingLamLit2_check0_0 (l - 0) (by omega)
    rwa [Nat.sub_add_cancel (show 0 ≤ l by omega)] at h
  by_cases h1 : l < 50
  · have h := forcingLamLit2_check0_1 (l - 25) (by omega)
    rwa [Nat.sub_add_cancel (show 25 ≤ l by omega)] at h
  have h := forcingLamLit2_check0_2 (l - 50) (by omega)
  rwa [Nat.sub_add_cancel (show 50 ≤ l by omega)] at h

end NavierStokes.Nonuniqueness.Exact.November
