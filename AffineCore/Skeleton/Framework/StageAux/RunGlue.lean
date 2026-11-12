/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.FieldData
import AffineCore.Framework.ODE.Hitting
import AffineCore.Framework.ODE.Root
public import AffineCore.Skeleton.Framework.Regularity

/-!
# Runs of a stage without default branch

For a stage with regular inputs and no default branch: solutions of its fields are unique, the
virtual growth run, the run without kick and the runs with every kick in `[0, lamMax]` solve their
fields on their phases, the runs agree with each other where the fields agree, and the growth
amplitude hits its target at `ta` from below.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RunGlue

open Protocol Protocol.StageSetup

/-- For regular inputs, solutions of the stage field at any kick are unique. -/
theorem uniqueSolutions_fieldAt {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (l t0 T : ℝ) :
    ODE.UniqueSolutions (S.fieldAt pr th l) (S.U th) t0 T :=
  ODE.uniqueSolutions_of_contDiffOn (isOpen_univ.prod (isOpen_U H)) (smooth_fieldAt H l)
    (isOpen_U H) (Set.prod_mono (subset_univ _) le_rfl)

/-- For regular inputs, solutions of the growth field are unique. -/
theorem uniqueSolutions_growthField {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (t0 T : ℝ) :
    ODE.UniqueSolutions (StageField.growthField pr S.P) (S.U th) t0 T :=
  ODE.uniqueSolutions_of_contDiffOn (isOpen_univ.prod (isOpen_U H)) (smooth_growthField H)
    (isOpen_U H) (Set.prod_mono (subset_univ _) le_rfl)

/-- For regular inputs, solutions of the field without kick are unique. -/
theorem uniqueSolutions_preField {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (t0 T : ℝ) :
    ODE.UniqueSolutions (S.preField pr th) (S.U th) t0 T :=
  ODE.uniqueSolutions_of_contDiffOn (isOpen_univ.prod (isOpen_U H)) (smooth_preField H)
    (isOpen_U H) (Set.prod_mono (subset_univ _) le_rfl)

/-- Without default branch, the virtual growth run solves the growth field up to the horizon. -/
theorem solvesOn_virtualGrowth {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th) :
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin S.thor (S.virtualGrowth pr th) :=
  ODE.flow_solvesOn (uniqueSolutions_growthField H _ _) hnd.1

/-- Without default branch, the run without kick solves its field up to `t1`. -/
theorem solvesOn_preSteer {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th) :
    ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th) :=
  ODE.flow_solvesOn (uniqueSolutions_preField H _ _) hnd.2.2.1

/-- Without default branch, the run with kick `l ∈ [0, lamMax]` solves the stage field up to
`tb`. -/
theorem solvesOn_family {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th) {l : ℝ}
    (hl : l ∈ Icc 0 S.inp.lamMax) :
    ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.tb pr th) (S.family pr th l) :=
  ODE.flow_solvesOn (uniqueSolutions_fieldAt H l _ _) (hnd.2.2.2.1 l hl)

/-- The same run solves the stage field up to any `t' ≤ tb`. -/
theorem solvesOn_family_restrict {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th) {l : ℝ}
    (hl : l ∈ Icc 0 S.inp.lamMax) {t' : ℝ} (ht' : t' ≤ S.tb pr th) :
    ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin t' (S.family pr th l) :=
  (solvesOn_family H hnd hl).mono le_rfl ht'

/-- The landing root lies in `[0, lamMax]` when `lamMax ≥ 0`. -/
theorem selected_lam_mem {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    (S : StageSetup m) (hmax : 0 ≤ S.inp.lamMax) : S.lam pr th ∈ Icc 0 S.inp.lamMax :=
  ODE.leastRoot_mem hmax

/-- Without default branch, every run with a kick in `[0, lamMax]` equals the run without kick up to
`t1`. -/
theorem family_eqOn_preSteer {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th)
    (h1b : S.t1 pr th ≤ S.tb pr th) {l : ℝ} (hl : l ∈ Icc 0 S.inp.lamMax) :
    EqOn (S.family pr th l) (S.preSteer pr th) (Icc S.tin (S.t1 pr th)) := by
  have hfam : ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.family pr th l) :=
    ((solvesOn_family H hnd hl).mono le_rfl h1b).congr_field
      (fun t ht ↦ agree_free_of H l t _ ht.2.le)
  have h0 : S.family pr th l S.tin = S.x0 := ODE.flow_self
  intro t ht
  exact (ODE.flow_eqOn (uniqueSolutions_preField H S.tin (S.t1 pr th)) hfam h0 ht).symm

/-- Without default branch, the run without kick equals the virtual growth run up to `ta`. -/
theorem preSteer_eqOn_virtualGrowth {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th) :
    EqOn (S.preSteer pr th) (S.virtualGrowth pr th) (Icc S.tin (S.ta pr th)) := by
  have hta : S.ta pr th ≤ S.t1 pr th := le_add_of_nonneg_right H.blend_nonneg
  have hpre : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.ta pr th)
      (S.preSteer pr th) :=
    ((solvesOn_preSteer H hnd).mono le_rfl hta).congr_field (fun t ht ↦ by
      rw [← agree_free_of H 0 t _ (ht.2.le.trans hta), agree_growth_of H 0 t _ ht.2.le])
  have h0 : S.preSteer pr th S.tin = S.x0 := ODE.flow_self
  intro t ht
  exact (ODE.flow_eqOn (uniqueSolutions_growthField H S.tin (S.ta pr th)) hpre h0 ht).symm

/-- Without default branch, every run with a kick in `[0, lamMax]` equals the virtual growth run up
to `ta`. -/
theorem family_eqOn_virtualGrowth {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th)
    (h1b : S.t1 pr th ≤ S.tb pr th) {l : ℝ} (hl : l ∈ Icc 0 S.inp.lamMax) :
    EqOn (S.family pr th l) (S.virtualGrowth pr th) (Icc S.tin (S.ta pr th)) := by
  have hta : S.ta pr th ≤ S.t1 pr th := le_add_of_nonneg_right H.blend_nonneg
  intro t ht
  rw [family_eqOn_preSteer H hnd h1b hl ⟨ht.1, ht.2.trans hta⟩]
  exact preSteer_eqOn_virtualGrowth H hnd ht

/-- Without default branch, if the growth amplitude starts below the target, it hits it at
`ta ∈ (tin, thor]` and stays below before. -/
theorem growthAmp_hits {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hnd : S.NoDefault pr th)
    (hlow : S.growthAmp pr th S.tin < S.inp.target) :
    S.ta pr th ∈ Ioc S.tin S.thor ∧ S.growthAmp pr th (S.ta pr th) = S.inp.target ∧
      ∀ t ∈ Ico S.tin (S.ta pr th), S.growthAmp pr th t < S.inp.target := by
  obtain ⟨t, ht, hct⟩ := hnd.2.1
  have hcont : ContinuousOn (S.growthAmp pr th) (Icc S.tin S.thor) := by
    unfold growthAmp Readings.Pamp
    exact ((StageState.continuous_Theta _).comp_continuousOn
      (solvesOn_virtualGrowth H hnd).cont).neg
  have hcont' : ContinuousOn (S.growthAmp pr th) (Icc S.tin t) :=
    hcont.mono (Icc_subset_Icc_right ht.2)
  have key := ODE.hitTime_spec (P := S.growthAmp pr th) (c := S.inp.target) ht.1 hcont' hlow hct
  have heq : S.ta pr th = ODE.hitTime (S.growthAmp pr th) S.inp.target S.tin t :=
    ODE.hitTime_eq_of_first_hit hcont hlow ⟨key.1.1.le, key.1.2.trans ht.2⟩ key.2.1 key.2.2
  rw [heq]
  exact ⟨⟨key.1.1, key.1.2.trans ht.2⟩, key.2.1, key.2.2⟩

end RunGlue
end StageAux
end Skeleton
end AffineCore
