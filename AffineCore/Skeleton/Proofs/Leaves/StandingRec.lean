/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Standing

/-!
# The standing of the datum

We prove `StandingRec`: with the box constants built from the letters as choices, under the
hypotheses of Lemma S up to stage `m` the datum of stage `m - 1` is in generic standing
(`DatumStanding`). It is assembled from the box facts slot, the schedule slot and the constant
facts.
-/

public section

namespace AffineCore.Leaves

open Skeleton.Step Skeleton.StageAux Skeleton.StageAux.GenStandingOf

/-- Some choices make every stage of the datum standing. Derived from `BoxFactsAtRec`,
`GenSchedSlotRec` and `ConstsFactsOfLetters`. -/
theorem StandingRec.proof (hB : BoxFactsAtRec) (hS : GenSchedSlotRec)
    (hC : ConstsFactsOfLetters) :
    StandingRec := by
  refine ⟨⟨fun _ L _ _ εs ↦ boxDev L εs,
    fun W L P ε εs ↦ BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs,
    fun W L _ ε εs ↦ BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs,
    fun W L P ε εs ↦ BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs,
    fun W L _ _ _ ↦ BoxesGeneric.CoreConsts.ofLetters W L⟩, ?_⟩
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hML hk hsched m hm hND hH _
  have hm1 : m - 1 + 1 = m := by omega
  have s : GenSlots.GenPreStanding W L P ε εs N1 k (m - 1) :=
    { hW := hW, hL := hL, hDom := hDom, hP := hP, hPW := hPW, hε := hε, hεle := hεle, hεs := hεs,
      hsmall := hsmall, ml := hML, hk := hk, hschedF := hsched, hn := by omega,
      hHbelow := fun n hn hnm ↦ hH n hn (by omega),
      noDefaultBelow := fun n hn ↦ hND n (by omega),
      hH := by rw [hm1]; exact hH m hm le_rfl }
  exact genStanding_of_pre hB hS hC s

end AffineCore.Leaves
