/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.StageAnalysis.GrowthExact
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthHitBox

public import AffineCore.Skeleton.Framework.StageAux.GenStandingOf
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthReach
import AffineCore.Skeleton.Framework.Step
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthBox

/-!
# Exact part, hit and reach of Step G, closed

We close three parts of Step G of Lemma S from the leaf slots: the exact part
(`GrowthExactStatement`), the hit in box form (`GrowthHitBoxStatement`) and the reach
(`GrowthReachStatement`), each along every member of the kick family. Used by the proofs of these
three statements.
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.StageAnalysis.GrowthPartsOfSlots

open AffineCore AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Leaves
open Protocol Protocol.StageSetup AffineCore.StageAnalysis GenStandingOf GrowthBox

/-- The exact part of Step G along every member of the kick family, from the leaf slots. -/
theorem growthExactClosed_of_slots (hGH : GenHeads recordOf) (hBF : BoxFactsSlot)
    (hGS : GenSchedSlot)
    (hCF : ConstsFactsOfLetters) : GrowthExactStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw m hm hND hHb
      hNDb hH lam hlam t'
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have s := preStanding_of_heads hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw (by omega) hHb hNDb hH
  have hst := genStanding_of_pre hBF hGS hCF s
  have hC := Step.conclusions_at recordOf hGH _ hst
  exact GrowthExact.goalExact_of_standing _ hst hC lam hlam t'

/-- The hit of Step G in box form along every member of the kick family, from the leaf slots. -/
theorem growthHitBoxClosed_of_slots (hGH : GenHeads recordOf) (hBF : BoxFactsSlot)
    (hGS : GenSchedSlot)
    (hCF : ConstsFactsOfLetters) : GrowthHitBoxStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw m hm hND hHb hNDb hH lam hlam
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have s := preStanding_of_heads hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw (by omega) hHb hNDb hH
  have hst := genStanding_of_pre hBF hGS hCF s
  have hC := Step.conclusions_at recordOf hGH _ hst
  intro _ _ _ _ _
  exact GrowthHitBox.hitBox5_of_standing _ hst hC rfl lam

/-- The reach of Step G along every member of the kick family, from the leaf slots. -/
theorem growthReachClosed_of_slots (hGH : GenHeads recordOf) (hBF : BoxFactsSlot)
    (hGS : GenSchedSlot)
    (hCF : ConstsFactsOfLetters) : GrowthReachStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw m hm hND hHb hNDb hH lam hlam
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have s := preStanding_of_heads hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw (by omega) hHb hNDb hH
  have hst := genStanding_of_pre hBF hGS hCF s
  have hC := Step.conclusions_at recordOf hGH _ hst
  intro _ hBJ _ _ _
  exact GrowthReach.reachHit_of_standing _ hst hC rfl hlam hBJ

end AffineCore.Construction.StageAnalysis.GrowthPartsOfSlots
