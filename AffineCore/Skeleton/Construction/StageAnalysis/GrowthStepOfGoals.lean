/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.StageAnalysis.GrowthBoxCaps
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthExact
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthHitBox
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthReach
import AffineCore.Skeleton.Framework.Step

public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthGoals
public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthPartsOfSlots

/-!
# Step G assembled from its goals

We assemble Step G of Lemma S (`GrowthStepStatement`) from its parts. `goalTight_of` combines drift,
coefficients, rates, tracking, top pair and hit into the tight part, `growthStep_of_goals` adds the
exact part, the box forms and the reach, and `growthStepClosed_of_slots` closes Step G from the leaf
slots and one `ItemSlot` per tight part.
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.StageAnalysis.GrowthStepOfGoals

open AffineCore AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Leaves
open Protocol Protocol.StageSetup AffineCore.StageAnalysis GenStandingOf GrowthGoals GrowthBox

/-- Goal: the tight part of Step G along the whole kick family. -/
@[expose] def GoalTight (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, ∀ t' : ℝ,
    GrowthTight d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam) (d.j + 1) t'

/-- The tight part from its six goals. -/
theorem goalTight_of (d : LeafData) (h2 : GoalDrift d) (h3 : GoalCoeff d) (h4 : GoalRates d)
    (h5 : GoalTrack d)
    (h6 : GoalTop d) (h8 : GoalHit d) : GoalTight d :=
  fun lam hl t' ↦ ⟨h2 lam hl t', h3 lam hl t', h4 lam hl t', h5 lam hl t', h6 lam hl t', h8 lam hl⟩

/-- Step G along the whole kick family from the exact part, the box forms, the reach and the tight
part. -/
private theorem growthStep_of_goals (d : LeafData) (h1 : GoalExact d) (hb : GoalBox d)
    (hh : GoalHitBox d) (h7 : GoalReach d)
    (ht : GoalTight d) :
    ∀ lam ∈ lamDom d, ∀ t' : ℝ, GrowthStep d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam)
        (d.j + 1) t' :=
  fun lam hl t' ↦ ⟨h1 lam hl t', hb lam hl t', hh lam hl, h7 lam hl, ht lam hl t'⟩

/-- A slot for one goal: it holds for every datum in standing whose stage conclusions hold. -/
@[expose] def ItemSlot (Goal : LeafData → Prop) : Prop :=
  ∀ d : LeafData, GenStanding d → Concl d → Goal d

/-- Step G along every member of the kick family, from the leaf slots and the slots of the drift,
coefficient, rate, tracking, top-pair and hit goals. -/
theorem growthStepClosed_of_slots (hGH : GenHeads recordOf) (hBF : BoxFactsSlot)
    (hGS : GenSchedSlot)
    (hCF : ConstsFactsOfLetters) (hdrift : ItemSlot GoalDrift) (hcoeff : ItemSlot GoalCoeff)
    (hrates : ItemSlot GoalRates) (htrack : ItemSlot GoalTrack) (htop : ItemSlot GoalTop)
    (hhit : ItemSlot GoalHit) :
    GrowthStepStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw m hm hND hHb
      hNDb hH lam hlam t'
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have s := preStanding_of_heads hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw (by omega) hHb hNDb hH
  have hst := genStanding_of_pre hBF hGS hCF s
  have hC := Step.conclusions_at recordOf hGH _ hst
  obtain ⟨hra, hrb, hsum, hzero⟩ := GrowthBoxCaps.rateCapsDom_of _ hst
  have hc := fun l : ℝ ↦ GrowthRun.rate_letters_of_caps _ hst l hra hrb hsum hzero
  exact growthStep_of_goals (genLeafData W L P ε εs N1 k n)
    (GrowthExact.goalExact_of_standing _ hst hC)
    (growthBox_of_standing _ hst hC (fun l ↦ (hc l).1) (fun l ↦ (hc l).2.1) (fun l ↦ (hc l).2.2))
    (fun lam _ _ _ _ _ _ ↦ GrowthHitBox.hitBox5_of_standing _ hst hC rfl lam)
    (fun lam hl _ hBJ _ _ _ ↦ GrowthReach.reachHit_of_standing _ hst hC rfl hl hBJ)
    (goalTight_of _ (hdrift _ hst hC) (hcoeff _ hst hC) (hrates _ hst hC) (htrack _ hst hC)
      (htop _ hst hC)
      (hhit _ hst hC)) lam hlam t'

end AffineCore.Construction.StageAnalysis.GrowthStepOfGoals
