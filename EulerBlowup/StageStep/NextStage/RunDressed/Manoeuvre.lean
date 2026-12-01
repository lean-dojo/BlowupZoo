/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.StageStep.Landing.PreCrossing
import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.DressedDrive.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.NextStage.Drive
import CAS.CEGA
public import BoussinesqBlowup.Evolution.StageLaws.Laws.Regularity

/-!
# The dressed family and the dressed manoeuvre

We define `RunDressedOn`, a family of runs indexed by the control that is dressed up to `Dtop`, and
prove that the family of stage runs is dressed (`theoremHR_runDressed`): before the over-tilt
crossing a run is a pre-crossing run, and after it the child coordinate is the trajectory of a flat
manoeuvre. On a dressed manoeuvre the steering splits into a reference angle and a small excursion
(`manR_dressed`), and the child coordinate stays above its floor with `|childC k u| ≤ 63/10`
(`childC_floor_abs_le_of_dressed`, `childC_le_63_of_dressed`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- A family of runs indexed by the control is dressed up to `Dtop`: for every control with
`D ≤ Dtop` the new steering angle is at most `1/800`, and there are a box point and a `C¹` dressing
in the realised box with a flat manoeuvre of duration `D` whose trajectory is the slow child
coordinate `zOf k` of the run. -/
@[expose] def RunDressedOn {κ : ℝ} {Pr : Profiles} (Dtop : ℝ) (k : ℕ)
    (run : Tower.ControlMember Tower.flatScheme → BoussinesqBlowup.Tower.TowerData κ Pr) : Prop :=
  ∀ c : Tower.ControlMember Tower.flatScheme, c.D ≤ Dtop → (run c).psi0 (k + 1) ≤ 1 / 800 ∧
    ∃ c₀ Θ₀ w : ℝ, IsBoxPoint ((run c).psi0 (k + 1)) c₀ Θ₀ w ∧
    ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
    (2 ≤ k → d.InRealizedSmallBox) ∧
      ∃ M : ReducedSystem.FlatManoeuvre ((run c).psi0 (k + 1)) c₀ Θ₀ w d, M.D = c.D ∧
      ∀ s ∈ Icc 0 M.SD, M.traj s = (run c).zOf k s

/-- A ring partial run gives the dressed run facts for the ring strain rate. -/
private theorem dressedRun_of_ring (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (Cn : ℝ → ℝ) (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (βnext Λnext aPrevNext t₁ : ℝ)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) : Tower.DressedRun T'.pl k c t₁ T'.StrueR :=
  ⟨hrun.2.2.2.2.2.2.2.2.2.2.1, hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun hpe ↦
      (lever_tilt_eq_excursionR K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T'
        t₁ hSR hrun hreg hpe).2.2.2⟩

/-- Before the over-tilt crossing: up to the crossing slow time `sv` the over-tilt stays below 1, at
the crossing it reaches 1 with slope `σv = dressedCoastSigma`, `sv ≥ 1`, and there is a dressed
pre-crossing run that follows the child coordinate. -/
theorem theoremHR_runDressed_aux_preCrossing (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cn : ℝ → ℝ) (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t₁ : ℝ) (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1))
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      overTilt (T'.pl.psi0 (k + 1)) (flatControl sv) (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 →
      T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (hψ₀' : T'.pl.psi0 (k + 1) ≤ 1 / 2)
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) t₁) (d : ReducedSystem.Dressing) (hd1 : d.IsC1)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k U)) :
    ∃ sv σv : ℝ, 0 < sv ∧
      (∀ s ∈ Icc 0 (T'.pl.slow k U), T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1) =
        ReducedSystem.flatRealizedControl (T'.pl.psi0 (k + 1)) σv c.D sv (fun s' ↦
          T'.pl.childC k (T'.pl.ofSlow k s')) s) ∧
      T'.pl.zOf k 0 = rsInit (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
        (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
        (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1))) ∧
      (∀ s ∈ Icc 0 (min (T'.pl.slow k U) sv),
        T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1) = flatControl s) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d flatControl (T'.pl.zOf k) 0
        (min (T'.pl.slow k U) sv) ∧
      (∀ s ∈ Ico 0 (min (T'.pl.slow k U) sv),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.zOf k s).C < 1) ∧
      (sv ≤ T'.pl.slow k U →
        (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
          (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) ∧
          overTilt (T'.pl.psi0 (k + 1)) (flatControl sv) (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 ∧
        HasDerivWithinAt (fun s ↦
          overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)))
          σv (Iic sv) sv ∧
        1 ≤ sv ∧ σv = ReducedSystem.dressedCoastSigma (T'.pl.psi0 (k + 1)) d sv (T'.pl.zOf k sv) ∧
        (∃ R : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 (k + 1))
          (Tower.TowerData.entryXOf (k + 1))
            (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
            (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
              T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
            flatControl d, R.x = T'.pl.zOf k ∧ R.sv = sv) ∧
        (∀ s ∈ Ioc sv (min (T'.pl.slow k U) (sv + c.D)),
          T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1) =
            ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv c.D (s - sv)
              (T'.pl.zOf k s).C) ∧
        ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d
          (fun s ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv c.D
            (s - sv) (T'.pl.zOf k s).C)
            (T'.pl.zOf k) sv
          (min (T'.pl.slow k U) (sv + c.D))) ∧
      (T'.pl.slow k U < sv → ∀ s ∈ Icc 0 (T'.pl.slow k U),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) :=
  (dressedRun_of_ring K hK χ₀ hχ η Cn b T T' k c βnext Λnext aPrevNext t₁ hSR hrun hreg).preCrossing
    hϖ hψ₀ hΘ₀ hsvc hψ₀' U hU d hd1 hsol

/-- After the crossing, with `C > 0` on `[sv, sv + D]` and `Φ ≥ 1` at the end, the child coordinate
is the trajectory of a flat manoeuvre with duration `D` and crossing time `sv`. -/
theorem theoremHR_runDressed_aux_flatManoeuvre (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cn : ℝ → ℝ) (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t₁ : ℝ) (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1))
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      overTilt (T'.pl.psi0 (k + 1)) (flatControl sv) (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 →
      T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (hψ₀' : T'.pl.psi0 (k + 1) ≤ 1 / 2) (d : ReducedSystem.Dressing) (hd1 : d.IsC1)
    (hbig : k = 1 → d.InRealizedBigBox) (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k t₁))
    (sv : ℝ) (hsv : 0 < sv)
    (hbefore : ∀ s ∈ Ico 0 sv,
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)) < 1)
    (hcross : overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
      (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1)
    (hland : T'.pl.ofSlow k (sv + c.D) ≤ t₁)
    (hC : ∀ s ∈ Icc sv (sv + c.D), 0 < (T'.pl.zOf k s).C) (hΦ : 1 ≤ (T'.pl.zOf k (sv + c.D)).Φ) :
    ∃ M : ReducedSystem.FlatManoeuvre (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf
      (k + 1)) (T'.pl.growth
      (k + 1) (T'.pl.manStart (k + 1)))
        (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1))) d,
      M.D = c.D ∧ M.sv = sv ∧ ∀ s ∈ Icc 0 M.SD, M.traj s = T'.pl.zOf k s :=
  (dressedRun_of_ring K hK χ₀ hχ η Cn b T T' k c βnext Λnext
    aPrevNext t₁ hSR hrun hreg).flatManoeuvre hk
    hϖ hψ₀ hΘ₀ hsvc hψ₀' d hd1 hbig hsmall hsol sv hsv hbefore hcross hland hC hΦ

/-- The family of stage runs is dressed: in the reduced state, if every run with `D` below the box
bound has positive `childC` after the crossing and `Φ ≥ 1` at the end of the stage, then
`RunDressedOn` holds with `Dtop = rbD2` for `k = 1` and `rsD2` for `k ≥ 2`. -/
theorem theoremHR_runDressed (hk : 1 ≤ k) (hSR : T.StateRed Cn k)
    (run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr)
    (hrun : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λnext aPrevNext)
    (hprun : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λnext aPrevNext
      ((run c).pl.t (k + 1)))
    (hreg : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).RunRegular k ((run c).pl.t (k + 1)))
    (hϖ : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → 0 < (run c).pl.varpiS k)
    (hψ800 : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).pl.psi0 (k + 1) ≤ 1 / 800)
    (hexit : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      1 ≤ (run c).pl.growth (k + 1) ((run c).pl.manStart (k + 1)) ∧
      0 ≤ (run c).pl.levelScale k * (run c).pl.whatD (k + 1) ((run c).pl.manStart (k + 1)) /
          (run c).pl.growth (k + 1) ((run c).pl.manStart (k + 1)) ∧
      (run c).pl.levelScale k * (run c).pl.whatD (k + 1) ((run c).pl.manStart (k + 1)) /
          (run c).pl.growth (k + 1) ((run c).pl.manStart (k + 1)) ≤ 3 / 2)
    (hsvc : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt ((run c).pl.psi0 (k + 1)) (flatControl s)
        ((run c).pl.childC k ((run c).pl.ofSlow k s)) < 1) →
      overTilt ((run c).pl.psi0 (k + 1)) (flatControl sv)
        ((run c).pl.childC k ((run c).pl.ofSlow k sv)) = 1 →
      (run c).pl.ofSlow k sv ≤ (run c).pl.t (k + 1) → 1 ≤ sv)
    (hdp : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∃ d : ReducedSystem.Dressing, d.IsC1 ∧
      (k = 1 → d.InRealizedBigBox) ∧ (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs ((run c).pl.psi0 (k + 1)) d
        (fun s ↦ (run c).pl.tauTilt k ((run c).pl.ofSlow k s) / (run c).pl.psi0 (k + 1))
          ((run c).pl.zOf k) 0
        ((run c).pl.slow k ((run c).pl.t (k + 1))))
    (hfloor : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∀ u ∈ Icc ((run c).pl.manStart (k + 1)) ((run c).pl.t (k + 1)),
      (∃ s' ∈ Icc 0 ((run c).pl.slow k u),
        overTilt ((run c).pl.psi0 (k + 1)) (flatControl s')
          ((run c).pl.childC k ((run c).pl.ofSlow k s')) = 1) →
      0 < (run c).pl.childC k u)
    (hΦ : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      1 ≤ ((run c).pl.zOf k ((run c).pl.slow k ((run c).pl.t (k + 1)))).Φ) :
    RunDressedOn (if k = 1 then rbD2 else rsD2) k (fun c ↦ (run c).pl) := by
  intro c hcD
  have hX01 : Tower.TowerData.entryXOf (k + 1) ∈ Icc (0 : ℝ) 1 := by
    unfold Tower.TowerData.entryXOf; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  obtain ⟨hΘ₁, hw0, hw1⟩ := hexit c hcD
  have hΘ₀ : 0 < (run c).pl.growth (k + 1) ((run c).pl.manStart (k + 1)) := by linarith
  have hψ100 : (run c).pl.psi0 (k + 1) ≤ 1 / 100 := (hψ800 c hcD).trans (by norm_num)
  have hψhalf : (run c).pl.psi0 (k + 1) ≤ 1 / 2 := (hψ800 c hcD).trans (by norm_num)
  obtain ⟨d, hd1, hbig, hsmall, hsol⟩ := hdp c hcD
  obtain ⟨ψref, _, _, hexc⟩ := (hrun c hcD).manoeuvre
  obtain ⟨sv, σv, hsv, hbefore, hcross, _, _, hSD⟩ := hexc
  have hϖc := hϖ c hcD
  have hψc : 0 < (run c).pl.psi0 (k + 1) := by
    have h : (run c).pl.varpiS k = (run c).pl.psi0 (k + 1) *
        Real.sqrt (κc * (run c).pl.Agrad k ((run c).pl.manStart (k + 1))) := rfl
    have hs := Real.sqrt_nonneg (κc * (run c).pl.Agrad k ((run c).pl.manStart (k + 1)))
    have hϖ' := hϖc
    rw [h] at hϖ'
    by_contra hn
    push Not at hn
    nlinarith
  have hof : (run c).pl.ofSlow k (sv + c.D) = (run c).pl.t (k + 1) := by
    rw [← hSD]
    unfold Tower.TowerData.ofSlow Tower.TowerData.slow
    have : (run c).pl.psi0 (k + 1) *
        Real.sqrt (κc * (run c).pl.Agrad k ((run c).pl.manStart (k + 1))) =
        (run c).pl.varpiS k := rfl
    rw [this]; field_simp; ring
  have hland : (run c).pl.ofSlow k (sv + c.D) ≤ (run c).pl.t (k + 1) := hof.le
  have hrun' := hprun c hcD
  have hzC : ∀ s, ((run c).pl.zOf k s).C = (run c).pl.childC k ((run c).pl.ofSlow k s) := fun s ↦ by
    rfl
  have hslow_of : ∀ s, (run c).pl.slow k ((run c).pl.ofSlow k s) = s := by
    intro s
    unfold Tower.TowerData.slow Tower.TowerData.ofSlow
    have : (run c).pl.psi0 (k + 1) *
        Real.sqrt (κc * (run c).pl.Agrad k ((run c).pl.manStart (k + 1))) =
        (run c).pl.varpiS k := rfl
    rw [this, show (run c).pl.manStart (k + 1) + s / (run c).pl.varpiS k -
        (run c).pl.manStart (k + 1) = s / (run c).pl.varpiS k by ring,
      mul_div_cancel₀ _ hϖc.ne']
  have hofmono : ∀ a b, a ≤ b → (run c).pl.ofSlow k a ≤ (run c).pl.ofSlow k b := by
    intro a b hab; unfold Tower.TowerData.ofSlow
    have := div_le_div_of_nonneg_right hab hϖc.le; linarith
  have hC : ∀ s ∈ Icc sv (sv + c.D), 0 < ((run c).pl.zOf k s).C := by
    intro s hs
    rw [hzC]
    refine hfloor c hcD _ ⟨?_, by rw [← hof]; exact hofmono _ _ hs.2⟩ ⟨sv,
        ⟨hsv.le, by rw [hslow_of]; exact hs.1⟩, hcross⟩
    unfold Tower.TowerData.ofSlow
    have : 0 ≤ s / (run c).pl.varpiS k := div_nonneg (by linarith [hs.1]) hϖc.le
    linarith
  have hΦ' : 1 ≤ ((run c).pl.zOf k (sv + c.D)).Φ := by rw [← hSD]; exact hΦ c hcD
  obtain ⟨M, hMD, -, htraj⟩ :=
    theoremHR_runDressed_aux_flatManoeuvre K hK χ₀ hχ η Cn b T (run c) k hk c βnext Λnext aPrevNext
    ((run c).pl.t (k + 1)) hSR hrun' (hreg c hcD) hϖc hψc hΘ₀ (hsvc c hcD) hψhalf d hd1 hbig
      hsmall hsol sv hsv hbefore hcross hland hC hΦ'
  exact ⟨hψ800 c hcD, _, _, _,
    ⟨⟨hψc, hψ100, hX01, ⟨hw0, hw1⟩, InBox.cell_of_le hψc (hψ800 c hcD) hX01.2⟩, hΘ₀⟩, d, hd1, hbig,
      hsmall, M, hMD, htraj⟩

/-- Envelope of the dressed solution before the crossing: `Φ` is monotone with `0 ≤ Φ ≤ 1.0015 s`,
and `psi0 entryXOf - 0.01 s ≤ C ≤ psi0 entryXOf + 1.0015 s²/2 + 0.01 s`. -/
private theorem manR_dressed_s_tr_2_aux_prefixEnv (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ) (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ1 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      overTilt (T'.pl.psi0 (k + 1)) (flatControl sv) (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 →
      T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) t₁) (hU0 : 0 < T'.pl.slow k U)
    (hU4 : T'.pl.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k U)) :
    ∃ sv : ℝ, 0 < sv ∧
      (sv ≤ T'.pl.slow k U → 1 ≤ sv ∧
        (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
          (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) ∧
        overTilt (T'.pl.psi0 (k + 1)) (flatControl sv) (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1) ∧
      (∀ s ∈ Ico 0 (min (T'.pl.slow k U) sv),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.zOf k s).C < 1) ∧
      MonotoneOn (fun s ↦ (T'.pl.zOf k s).Φ) (Icc 0 (min (T'.pl.slow k U) sv)) ∧
      ∀ s ∈ Icc 0 (min (T'.pl.slow k U) sv), 0 ≤ (T'.pl.zOf k s).Φ ∧
      (T'.pl.zOf k s).Φ ≤ 1.0015 * s ∧
        T'.pl.psi0 (k + 1) * Tower.TowerData.entryXOf (k + 1) - 0.01 * s ≤ (T'.pl.zOf k s).C ∧
        (T'.pl.zOf k s).C ≤ T'.pl.psi0 (k + 1) * Tower.TowerData.entryXOf (k + 1) +
          1.0015 * s ^ 2 / 2 + 0.01 * s :=
  (dressedRun_of_ring K hK χ₀ hχ η Cn b T T' k c βnext Λnext
    aPrevNext t₁ hSR hrun hreg).prefixEnv hk
    hϖ hψ₀ hψ1 hΘ₀ hsvc U hU hU0 hU4 d hd1 hbig hsmall hsol

/-- In the coast phase the child coordinate stays small: `childC k u ≤ 3/5` while the slow time is
at most 1. -/
private theorem manR_dressed_s_tr_2_aux_coast (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr)
    (t₁ : ℝ) (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ1 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      overTilt (T'.pl.psi0 (k + 1)) (flatControl sv) (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 →
      T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) t₁) (hU4 : T'.pl.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k U)) :
    ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, T'.pl.slow k u ≤ 1 → T'.pl.childC k u ≤ 3 / 5 :=
  (dressedRun_of_ring K hK χ₀ hχ η Cn b T T' k c βnext Λnext aPrevNext t₁ hSR hrun hreg).coast hk
    hϖ hψ₀ hψ1 hΘ₀ hsvc U hU hU4 d hd1 hbig hsmall hsol

/-- If the over-tilt never reaches 1, the slow time is at most `2.1`. -/
private theorem manR_dressed_s_tr_2_aux_cross21 (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ) (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ1 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      overTilt (T'.pl.psi0 (k + 1)) (flatControl sv) (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 →
      T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) t₁)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k U))
    (hunc : ∀ s' ∈ Icc 0 (T'.pl.slow k U),
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) :
    T'.pl.slow k U ≤ 2.1 :=
  (dressedRun_of_ring K hK χ₀ hχ η Cn b T T' k c βnext Λnext aPrevNext t₁ hSR hrun hreg).cross21 hk
    hϖ hψ₀ hψ1 hΘ₀ hsvc U hU d hd1 hbig hsmall hsol hunc

/-- On a dressed run that ends within `1.921` of any crossing time, the child coordinate stays above
the floor after the crossing, has size at most `63 / 10` and is at least `-1`. -/
private theorem childC_floor_abs_le_of_dressed (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr)
    (t₁ : ℝ) (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ1 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      overTilt (T'.pl.psi0 (k + 1)) (flatControl sv) (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 →
      T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) t₁) (hU4 : T'.pl.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k U))
    (hlw : LandingWindowsW)
    (hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))))
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7)
    (hlenU : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → 1.8990 ≤ sv →
      T'.pl.slow k U - sv ≤ 1.921) :
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u ∧
      1 ≤ (T'.pl.zOf k (T'.pl.slow k u)).Φ) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 63 / 10) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, -1 ≤ T'.pl.childC k u) :=
  (dressedRun_of_ring K hK χ₀ hχ η Cn b T T' k c βnext Λnext
    aPrevNext t₁ hSR hrun hreg).childC_floor_abs_le hk
    hϖ hψ₀ hψ1 hΘ₀ hsvc U hU hU4 d hd1 hbig hsmall hsol hlw hbox hcapU hlenU

/-- The over-tilt crossing happens at slow time at least 1. -/
theorem manR_dressed_s_tr_2_aux_svc (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr)
    (t₁ : ℝ) (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ1 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))) (hU4 : T'.pl.slow k t₁ ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k t₁)) :
    ∀ sv : ℝ, 0 < sv →
    (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
      (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      overTilt (T'.pl.psi0 (k + 1)) (flatControl sv) (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 →
      T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv := by
  intro sv hsv0 hbef hcr hsvt
  set ψ₀ := T'.pl.psi0 (k + 1)
  set ms := T'.pl.manStart (k + 1) with hms_def
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - ms =
        s / T'.pl.varpiS k by rw [hms_def]; ring, mul_div_cancel₀ _ hϖ.ne']
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.pl.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖ.le; rw [hms_def]; linarith
  have hofSlow_smono : ∀ s s', s < s' → T'.pl.ofSlow k s < T'.pl.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have := div_lt_div_of_pos_right h hϖ; linarith
  have hslow_mono : ∀ u v, u ≤ v → T'.pl.slow k u ≤ T'.pl.slow k v := by
    intro u v h; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have htkms : T.pl.t k < ms := hrun.2.2.2.2.1
  have hsv_le : sv ≤ T'.pl.slow k t₁ := by rw [← hso sv]; exact hslow_mono _ _ hsvt
  have hzC : ∀ s, (T'.pl.zOf k s).C = T'.pl.childC k (T'.pl.ofSlow k s) := fun s ↦ by
    simp [Tower.TowerData.zOf, St.C]
  have henv : ∀ s ∈ Ioo 0 sv, ψ₀ * Tower.TowerData.entryXOf (k + 1) - 0.01 * s ≤ (T'.pl.zOf k s).C ∧
      (T'.pl.zOf k s).C ≤ ψ₀ * Tower.TowerData.entryXOf (k + 1) +
        1.0015 * s ^ 2 / 2 + 0.01 * s := by
    intro s hs
    set U' := T'.pl.ofSlow k s
    have hU'lt : U' < T'.pl.ofSlow k sv := hofSlow_smono s sv hs.2
    have hU'ms : ms ≤ U' := hofSlow_ge s hs.1.le
    have hU't : U' ≤ t₁ := hU'lt.le.trans hsvt
    have hU'I : U' ∈ Icc (T.pl.t k) t₁ := ⟨htkms.le.trans hU'ms, hU't⟩
    have hrunU : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext
        aPrevNext U' :=
      Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun hSR.t_mono.monotoneOn
        hSR.t_zero U' hU'I
    have hregU : T'.RunRegular k U' := hreg.mono hU't
    have hsU' : T'.pl.slow k U' = s := hso s
    have hsvcU : ∀ sv' : ℝ, 0 < sv' →
        (∀ s ∈ Ico 0 sv', overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
          (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
        overTilt (T'.pl.psi0 (k + 1)) (flatControl sv') (T'.pl.childC k (T'.pl.ofSlow k sv')) = 1 →
        T'.pl.ofSlow k sv' ≤ U' → 1 ≤ sv' := by
      grind
    have hsolU : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
        T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
        (T'.pl.zOf k) 0 (T'.pl.slow k U') := by
      rw [hsU']
      have hsle : s ≤ T'.pl.slow k t₁ := hs.2.le.trans hsv_le
      exact ⟨hsol.1.mono (Icc_subset_Icc le_rfl hsle), fun x hx ↦
          hsol.2 x ⟨hx.1, lt_of_lt_of_le hx.2 hsle⟩⟩
    obtain ⟨sv', _, hX', -, -, henv'⟩ :=
      manR_dressed_s_tr_2_aux_prefixEnv K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' U' hk
      hSR hrunU hregU hϖ hψ₀ hψ1 hΘ₀ hsvcU U' ⟨hU'ms, le_rfl⟩ (by rw [hsU']; exact hs.1)
        (by rw [hsU']; linarith [hs.2, hsv_le])
      d hd1 hbig hsmall hsolU
    rw [hsU'] at hX' henv'
    have hs_le : s ≤ sv' := by grind
    obtain ⟨-, -, h3, h4⟩ := henv' s ⟨hs.1.le, le_min le_rfl hs_le⟩
    exact ⟨h3, h4⟩
  by_contra hlt
  push Not at hlt
  have hX01 : 0 ≤ ψ₀ * Tower.TowerData.entryXOf (k + 1) ∧
      ψ₀ * Tower.TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
    unfold Tower.TowerData.entryXOf; split_ifs
    · simp
    · rw [mul_one]; exact ⟨hψ₀.le, hψ1⟩
  set env : ℝ → ℝ := fun s ↦ ψ₀ * Tower.TowerData.entryXOf (k + 1) + 1.0015 * s ^ 2 / 2 +
      0.01 * s with henv_def
  set f : ℝ → ℝ := fun s ↦ (T'.pl.zOf k s).C - env s + 1
  have hCc : ContinuousOn (fun s ↦ (T'.pl.zOf k s).C) (Icc 0 sv) := by
    have := (continuous_apply 0).comp_continuousOn (hsol.1.mono (Icc_subset_Icc le_rfl hsv_le))
    exact this
  have henvc : Continuous env := by fun_prop
  have hfc : ContinuousOn f (Icc 0 sv) := (hCc.sub henvc.continuousOn).add continuousOn_const
  have hfb : ∀ x ∈ Ioo 0 sv, |f x| ≤ 1 := by
    intro x hx
    obtain ⟨h3, h4⟩ := henv x hx
    have hx1 : x ≤ 1 := hx.2.le.trans hlt.le
    rw [abs_le]
    constructor
    · change -1 ≤ (T'.pl.zOf k x).C - env x + 1
      have : env x - (T'.pl.zOf k x).C ≤ 1.0015 * x ^ 2 / 2 + 0.02 * x := by rw [henv_def]; linarith
      nlinarith [hx.1]
    · change (T'.pl.zOf k x).C - env x + 1 ≤ 1
      rw [henv_def]; linarith
  have hfsv := Tower.chain_drive_classfacts_aux_closure f 0 sv 1 hsv0 hfc hfb sv ⟨hsv0.le, le_rfl⟩
  have hCsv : T'.pl.childC k (T'.pl.ofSlow k sv) ≤ 3 / 5 := by
    have h1 : (T'.pl.zOf k sv).C - env sv + 1 ≤ 1 := (abs_le.1 hfsv).2
    have h2 : env sv ≤ 1 / 100 + 1.0015 * 1 / 2 + 0.01 * 1 := by
      change ψ₀ * Tower.TowerData.entryXOf (k + 1) + 1.0015 * sv ^ 2 / 2 + 0.01 * sv ≤ _
      nlinarith [hX01.2, hsv0, hlt]
    rw [← hzC]; linarith
  have hcross := hcr
  unfold overTilt at hcross
  have hp := ReducedSystem.flatRealizedControl_smooth_step_aux sv
  have hψpi : ψ₀ < Real.pi / 2 := by linarith only [hψ1, Real.pi_gt_three]
  have htanψ : Real.tan ψ₀ ≤ 4 / 3 * ψ₀ := by
    have h := Tower.stepFacts_suppliers_aux_tan _ hψ₀ hψ1
    have htpos : 0 < Real.tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀ hψpi
    rw [le_div_iff₀ htpos] at h; linarith only [h]
  have htan_le : Real.tan (ψ₀ * flatControl sv) ≤ Real.tan ψ₀ := by
    unfold flatControl
    have h0 : 0 ≤ ψ₀ * flatStep sv := mul_nonneg hψ₀.le hp.1
    have h1 : ψ₀ * flatStep sv ≤ ψ₀ := by nlinarith only [hp.2, hψ₀]
    rcases eq_or_lt_of_le h1 with he | hl
    · rw [he]
    · exact (Real.strictMonoOn_tan ⟨by linarith only [Real.pi_pos, h0], by linarith only [h1, hψpi]⟩
        ⟨by linarith only [Real.pi_pos, hψ₀], hψpi⟩ hl).le
  have htan0 : 0 ≤ Real.tan (ψ₀ * flatControl sv) := by
    unfold flatControl
    apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg hψ₀.le hp.1)
    nlinarith only [hp.1, hp.2, hψpi.le, hψ₀]
  have hval : T'.pl.childC k (T'.pl.ofSlow k sv) * Real.tan (ψ₀ * flatControl sv) / ψ₀ ≤ 4 / 5 := by
    rw [div_le_iff₀ hψ₀]
    rcases le_or_gt 0 (T'.pl.childC k (T'.pl.ofSlow k sv)) with _ | hC0
    · calc T'.pl.childC k (T'.pl.ofSlow k sv) * Real.tan (ψ₀ * flatControl sv)
          ≤ 3 / 5 * Real.tan ψ₀ := mul_le_mul hCsv htan_le htan0 (by norm_num)
        _ ≤ 4 / 5 * ψ₀ := by nlinarith only [htanψ, hψ₀]
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hC0.le htan0, hψ₀]
  linarith only [hval, hcross]

/-- The steering decomposition of the dressed manoeuvre: a reference angle following `-StrueR k`
plus an excursion `pe` with `0 ≤ pe ≤ 1.35 psi0`, `|pe'| ≤ 50 psi0`, and the parent shear at most
`2.8 √(κc Agrad k (manStart))`. -/
private theorem manR_dressed_s_cyl_5_aux_bundle (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ) (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ1 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) t₁) (hU4 : T'.pl.slow k U ≤ 4)
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      overTilt (T'.pl.psi0 (k + 1)) (flatControl sv) (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 →
      T'.pl.ofSlow k sv ≤ U → 1 ≤ sv)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k) 0 (T'.pl.slow k U))
    (hlw : LandingWindowsW)
    (hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))))
    (hcap : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 32 / 5)
    (hS21 : (∀ s' ∈ Icc 0 (T'.pl.slow k U),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) →
        T'.pl.slow k U ≤ 2.1)
    (hΩms : T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0)
    (hκA : 0 < κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)))
    (hfloor : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u ∧
      1 ≤ (T'.pl.zOf k (T'.pl.slow k u)).Φ) :
    ∃ ψref pe : ℝ → ℝ,
      ψref (T'.pl.manStart (k + 1)) = T'.pl.ψ (T'.pl.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) t₁) t') ∧
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) U, T'.pl.ψ t' = ψref t' + pe (T'.pl.slow k t')) ∧
      (∀ s ∈ Icc 0 (T'.pl.slow k U), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.pl.psi0 (k + 1)) ∧
      (∀ s ∈ Icc 0 (T'.pl.slow k U), DifferentiableAt ℝ pe s ∧
        |deriv pe s| ≤ 50 * T'.pl.psi0 (k + 1)) ∧
      (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
        T'.pl.Omega k u ≤ 2.8 * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)))) := by
  have hslow : ∀ t', T'.pl.slow k t' = T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) := fun _ ↦ rfl
  have hsof : ∀ t', T'.pl.ofSlow k (T'.pl.slow k t') = t' := fun t' ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hslof : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsu : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, T'.pl.slow k u ∈ Icc 0 (T'.pl.slow k U) :=
    fun u hu ↦
    ⟨by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [hu.1]),
     by rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le⟩
  have hofI : ∀ s ∈ Icc 0 (T'.pl.slow k U), T'.pl.ofSlow k s ∈ Icc (T'.pl.manStart (k + 1)) U := by
    intro s hs
    constructor
    · unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs.1 hϖ.le)
    · calc T'.pl.ofSlow k s ≤ T'.pl.ofSlow k (T'.pl.slow k U) := by
            unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hs.2 hϖ.le]
        _ = U := hsof U
  have hψhalf : T'.pl.psi0 (k + 1) ≤ 1 / 2 := by linarith
  have hψ01 : T'.pl.psi0 (k + 1) ≤ 0.01 := by norm_num at hψ1 ⊢; linarith
  have hψpi : T'.pl.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  obtain ⟨heps, hΛ, hη⟩ := Tower.chain_drive_man_dressed_aux_boxNum k hk d hbig hsmall
  have hD : 1 / 5 ≤ c.D ∧ c.D ≤ 1.60 := by
    have h1 := c.lo; have h2 := c.le
    rw [Tower.flatScheme.u0_eq] at h1; rw [Tower.flatScheme.Dhi_eq] at h2
    exact ⟨by norm_num at h1 ⊢; linarith, h2⟩
  have hD' : 0 < c.D ∧ c.D ≤ 1.60 := ⟨by linarith [hD.1], hD.2⟩
  obtain ⟨htanpos, htan1, htan2⟩ := Tower.excursion_le_aux_tan (T'.pl.psi0 (k + 1)) hψ₀ hψ01
  set m : ℝ := T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) with hmdef
  have hm1 : m ≤ 1 := (div_le_one htanpos).2 htan1
  have hm0 : 0.9999 ≤ m := by rw [hmdef, le_div_iff₀ htanpos]; linarith [htan2]
  have hmpos : 0 < m := div_pos hψ₀ htanpos
  have hzC : ∀ s, (T'.pl.zOf k s).C = T'.pl.childC k (T'.pl.ofSlow k s) := fun s ↦ rfl
  have hzΦ : ∀ s, (T'.pl.zOf k s).Φ =
      (T'.pl.Omega k (T'.pl.ofSlow k s) - T'.pl.Omega k (T'.pl.manStart (k + 1))) /
      Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := fun s ↦ rfl
  have hmst1 : T'.pl.manStart (k + 1) ≤ t₁ := hU.1.trans hU.2
  have hZ : 0.007029 ≤ flatZ := le_trans (by norm_num) hlw.undressed.Z_mem.1
  have hsq : 0 < Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := Real.sqrt_pos.2 hκA
  set S := T'.pl.slow k U
  have hS0 : 0 ≤ S := (hsu U ⟨hU.1, le_rfl⟩).1
  have htkms : T.pl.t k < T'.pl.manStart (k + 1) := hrun.2.2.2.2.1
  have hUI : U ∈ Icc (T.pl.t k) t₁ := ⟨htkms.le.trans hU.1, hU.2⟩
  have hrunU : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext
      Λnext aPrevNext U :=
    Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun hSR.t_mono.monotoneOn
      hSR.t_zero U hUI
  have hregU : T'.RunRegular k U := hreg.mono hU.2
  have hUU : U ∈ Icc (T'.pl.manStart (k + 1)) U := ⟨hU.1, le_rfl⟩
  obtain ⟨ψref, peR, Cx, SD, hψref0, hψref', hexcR, hCψ⟩ :=
    hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmst1
  have hpeBound : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁, |T'.pl.ψ t' - ψref t'| < Real.pi / 2 := by
    intro t' ht'
    obtain ⟨sv0, σv0, -, -, -, -, hpe0, -⟩ := hexcR
    have hs0 : 0 ≤ T'.pl.slow k t' := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [ht'.1])
    rw [(hCψ t' ht').2, add_sub_cancel_left, hpe0 _ hs0]
    unfold ReducedSystem.flatRealizedControl
    split_ifs
    · unfold flatControl
      obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux (T'.pl.slow k t')
      rw [abs_of_nonneg (mul_nonneg hψ₀.le h0)]
      calc (T'.pl.psi0 (k + 1)) * flatStep (T'.pl.slow k t') ≤
            (T'.pl.psi0 (k + 1)) * 1 := mul_le_mul_of_nonneg_left h1 hψ₀.le
        _ < Real.pi / 2 := by rw [mul_one]; exact hψpi
    · unfold ReducedSystem.flatOverTiltControl
      rw [mul_div_cancel₀ _ hψ₀.ne']
      exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    · unfold holdControl
      rw [mul_div_cancel₀ _ hψ₀.ne']
      exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hτall :=
    (lever_tilt_eq_excursionR K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' t₁ hSR hrun hreg
    ⟨ψref, hψref0, hψref', hpeBound⟩).2.2.2 hmst1 ψref hψref0 hψref'
  have hτ : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) U, T'.pl.tauTilt k t' = T'.pl.ψ t' - ψref t' :=
    fun t' ht' ↦ hτall t' ⟨ht'.1, ht'.2.trans hU.2⟩
  obtain ⟨sv, σv, hpos, hreal, hinit, _, hsolF, _, hX, hunc⟩ :=
    theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T' k c
    βnext Λnext aPrevNext U hSR hrunU hregU hϖ hψ₀ hΘ₀ hsvc hψhalf U hUU d hd1 hsol
  set g : ℝ → ℝ := fun s ↦ (T'.pl.zOf k s).Φ + d.η s (T'.pl.zOf k s).C with hg
  set Cf : ℝ → ℝ := fun s' ↦ T'.pl.childC k (T'.pl.ofSlow k s')
  set Cext : ℝ → ℝ := fun s ↦ if s ≤ S then Cf s else max m (Cf S + g S * (s - S)) with hCext
  set σv' : ℝ := if S < sv then 0 else σv with hσv'
  set pe : ℝ → ℝ := fun s ↦
      T'.pl.psi0 (k + 1) * ReducedSystem.flatRealizedControl (T'.pl.psi0 (k + 1)) σv' c.D sv
        Cext s with hpe
  have hCext_le : ∀ s, s ≤ S → Cext s = Cf s := fun s hs ↦ by simp only [hCext, ite_eq_left hs]
  have hCd : ∀ s ∈ Ioo 0 S, HasDerivAt (fun s' ↦ (T'.pl.zOf k s').C) (g s) s :=
    fun s hs ↦ (hasDerivAt_pi.1 (hsol.2 s hs)) 0
  have hpeq : ∀ s ∈ Icc 0 S, pe s = T'.pl.tauTilt k (T'.pl.ofSlow k s) := by
    intro s hs
    have h1 : ReducedSystem.flatRealizedControl (T'.pl.psi0 (k + 1)) σv' c.D sv Cext s =
        ReducedSystem.flatRealizedControl (T'.pl.psi0 (k + 1)) σv c.D sv Cf s := by
      unfold ReducedSystem.flatRealizedControl
      by_cases hsv : s ≤ sv
      · rw [ite_eq_left hsv, ite_eq_left hsv]
      · have hσ : σv' = σv := by grind
        rw [ite_eq_right hsv, ite_eq_right hsv, hσ, hCext_le s hs.2]
    simp only [hpe]
    rw [h1, ← hreal s hs]
    field_simp
  have hXc : sv ≤ S → 1 ≤ sv ∧ (T'.pl.zOf k sv).C = m ∧ 1 ≤ (T'.pl.zOf k sv).Φ ∧
      (T'.pl.zOf k sv).Φ ≤ 1.42 ∧
      0 ≤ σv ∧ σv ≤ 1.4112 ∧ sv ≤ 1.9087 ∧
      (∀ s ∈ Icc sv S, m ≤ (T'.pl.zOf k s).C ∧ 1 ≤ (T'.pl.zOf k s).Φ ∧ (T'.pl.zOf k s).C ≤ 32 / 5) ∧
      (∀ s ∈ Ioo sv S, HasDerivAt (T'.pl.zOf k)
        (ReducedSystem.dressedRsField (T'.pl.psi0 (k + 1)) d s
        (ReducedSystem.flatRealizedControl (T'.pl.psi0 (k + 1)) σv c.D sv Cf s)
          (T'.pl.zOf k s)) s) := by
    intro hsvS
    obtain ⟨_, hb2, -, hsv1, hσeq, ⟨R, hRx, hRsv⟩, -, -⟩ := hX hsvS
    have hCsv : (T'.pl.zOf k sv).C = m := by
      have h := hb2
      unfold overTilt flatControl at h
      rw [ReducedSystem.flatStep_of_one_le sv hsv1, mul_one] at h
      rw [hzC, hmdef, eq_div_iff htanpos.ne']
      field_simp at h; linarith
    obtain ⟨-, -, -, -, -, hσpos, -, -⟩ := stretch_bound_run_aux hbox d hd1 heps hΛ hη R
    have hΦsv_pos : 0 < (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C := by
      unfold ReducedSystem.dressedCoastSigma at hσpos
      rw [mul_div_assoc] at hσpos
      exact (pos_iff_pos_of_mul_pos hσpos).2 (div_pos htanpos hψ₀)
    obtain ⟨hsvI, hσI⟩ := Tower.dressed_cert hlw k hk hbox d hd1 hbig hsmall R hΦsv_pos
    rw [hRsv] at hsvI; rw [hRx, hRsv, ← hσeq] at hσI
    have hηsv : |d.η sv (T'.pl.zOf k sv).C| ≤ 0.00232 := by
      unfold ReducedSystem.Dressing.η
      rw [hCsv]
      have h1 : |d.Λ sv * m| ≤ 0.00032 * 1 := by
        rw [abs_mul, abs_of_pos hmpos]; exact mul_le_mul (hΛ sv) hm1 hmpos.le
            (by norm_num : (0 : ℝ) ≤ 0.00032)
      exact (abs_add_le _ _).trans (by linarith [hη sv])
    have hΦsv : 1 ≤ (T'.pl.zOf k sv).Φ ∧ (T'.pl.zOf k sv).Φ ≤ 1.42 := by
      have hq : ((T'.pl.zOf k sv).Φ + d.η sv (T'.pl.zOf k sv).C) = σv * m := by
        rw [hσeq]; unfold ReducedSystem.dressedCoastSigma; rw [hCsv, hmdef]; field_simp
      have hab := abs_le.mp hηsv
      generalize hE : d.η sv (T'.pl.zOf k sv).C = e at hq hab
      have hlo : 1.3965 * 0.9999 ≤ σv * m :=
        mul_le_mul hσI.1 hm0 (by norm_num) (by linarith [hσI.1])
      have hhi : σv * m ≤ 1.4112 * 1 := mul_le_mul hσI.2 hm1 hmpos.le (by linarith [hσI.1])
      constructor <;> linarith [hlo, hhi, hab.1, hab.2, hq]
    refine ⟨hsv1, hCsv, hΦsv.1, hΦsv.2, by linarith [hσI.1], hσI.2, hsvI.2,
        fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hu := hofI s ⟨hpos.le.trans hs.1, hs.2⟩
      have hfl := hfloor _ hu ⟨sv, ⟨hpos.le, by rw [hslof]; exact hs.1⟩, hb2⟩
      rw [hslof] at hfl
      refine ⟨hfl.1, hfl.2, ?_⟩
      rw [hzC]; exact (abs_le.mp (hcap _ hu)).2
    · have h := hsol.2 s ⟨hpos.trans hs.1, hs.2⟩
      have e := hreal s ⟨(hpos.trans hs.1).le, hs.2.le⟩
      simp only at h
      rwa [e] at h
  have hΦle : ∀ s ∈ Icc 0 S, (T'.pl.zOf k s).Φ ≤ 2.75 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, hzΦ]; unfold Tower.TowerData.ofSlow; rw [zero_div, add_zero,
          hΩms, sub_self, zero_div]; norm_num
    rcases le_or_gt s sv with hle | hgt
    · have hT0 : 0 < min S sv := lt_min (h0.trans_le hs.2) hpos
      have hT4 : min S sv ≤ 4 := (min_le_left _ _).trans hU4
      have hX01 : 0 ≤ T'.pl.psi0 (k + 1) * Tower.TowerData.entryXOf (k + 1) ∧
          T'.pl.psi0 (k + 1) * Tower.TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
        have hX1 : 0 ≤ Tower.TowerData.entryXOf (k + 1) ∧ Tower.TowerData.entryXOf (k + 1) ≤ 1 := by
          unfold Tower.TowerData.entryXOf; split_ifs <;> norm_num
        exact ⟨mul_nonneg hψ₀.le hX1.1, by nlinarith [hX1.2, hψ₀]⟩
      have hΘne : T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≠ 0 := hΘ₀.ne'
      have hinit' : T'.pl.zOf k 0 = rsInit (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
          (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
          (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
            (T'.pl.manStart (k + 1)) *
            T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))) := by grind
      obtain ⟨-, -, -, henv⟩ :=
        ReducedSystem.flat_preCrossingRun_exists_dressed_core_aux hψ₀ hψ1 hX01 heps hΛ
          hη hT0 hT4 hinit'
        hsolF.1 hsolF.2
      obtain ⟨-, hΦhi, -, -⟩ := henv s ⟨hs.1, le_min hs.2 hle⟩
      have hs21 : s ≤ 2.1 := by
        rcases lt_or_ge S sv with hSlt | hSge
        · exact hs.2.trans (hS21 (hunc hSlt))
        · linarith [(hXc hSge).2.2.2.2.2.2.1]
      linarith
    · obtain ⟨hsv1, hCsv, hΦ1, hΦ2, hσ0, hσ1, -, hpost, hyd⟩ := hXc (hgt.le.trans hs.2)
      exact Tower.dressed_post_clock (T'.pl.psi0 (k + 1)) σv c.D sv S hψ₀ hψ1 ⟨hσ0, hσ1⟩ hD' hsv1
          (hgt.trans_le hs.2) d heps hΛ hη
        (T'.pl.zOf k) (hsol.1.mono (Icc_subset_Icc_left hpos.le)) Cf (fun _ _ ↦ rfl) hyd
          hCsv ⟨hΦ1, hΦ2⟩
        (fun s' hs' ↦ (hpost s' hs').2.2) s ⟨hgt.le, hs.2⟩
  have hgb : ∀ s ∈ Icc sv S, 0 < g s ∧ |g s| ≤ 2.76 := by
    intro s hs
    have hsvS : sv ≤ S := hs.1.trans hs.2
    obtain ⟨-, -, -, -, -, -, -, hpost, -⟩ := hXc hsvS
    obtain ⟨hCm, hΦ1, hC64⟩ := hpost s hs
    have hΦ := hΦle s ⟨hpos.le.trans hs.1, hs.2⟩
    have h1 : |d.Λ s * (T'.pl.zOf k s).C| ≤ 0.00032 * (32 / 5) := by
      rw [abs_mul]; exact mul_le_mul (hΛ s) (abs_le.2 ⟨by linarith, hC64⟩)
          (abs_nonneg _) (by norm_num)
    have h2 := abs_le.mp h1
    have h3 := abs_le.mp (hη s)
    simp only [hg, ReducedSystem.Dressing.η]
    constructor
    · linarith [h2.1, h3.1]
    · rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hCext_d : ∀ s ∈ Icc sv S, HasDerivAt Cext (g s) s := by
    intro s hs
    have hs0 : 0 < s := hpos.trans_le hs.1
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · have hev : Cext =ᶠ[𝓝 s] fun s' ↦ (T'.pl.zOf k s').C := by
        filter_upwards [Iic_mem_nhds hlt] with s' hs' using hCext_le s' hs'
      exact (hCd s ⟨hs0, hlt⟩).congr_of_eventuallyEq hev
    · have hsvS : sv ≤ S := heq ▸ hs.1
      have hS0' : 0 < S := heq ▸ hs0
      rw [heq]
      have hxc : ContinuousWithinAt (T'.pl.zOf k) (Icc 0 S) S := hsol.1 S ⟨hS0, le_rfl⟩
      have hL : HasDerivWithinAt (fun s' ↦ (T'.pl.zOf k s').C) (g S) (Iic S) S := by
        have hdiff : DifferentiableOn ℝ (fun s' ↦ (T'.pl.zOf k s').C) (Ioo 0 S) := fun t ht ↦
          (hCd t ht).differentiableAt.differentiableWithinAt
        have hcont : ContinuousWithinAt (fun s' ↦ (T'.pl.zOf k s').C) (Ioo 0 S) S :=
          (((continuous_apply 0).continuousAt).comp_continuousWithinAt hxc).mono Ioo_subset_Icc_self
        have hmem : Ioo 0 S ∈ nhdsWithin S (Iio S) := Ioo_mem_nhdsLT hS0'
        refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont hmem ?_
        have hd1' := hd1
        obtain ⟨-, -, -, hΛc, hηc⟩ := hd1'
        have hgc : ContinuousWithinAt g (Icc 0 S) S := by
          have hC : ContinuousWithinAt (fun s' ↦ (T'.pl.zOf k s').C) (Icc 0 S) S :=
            ((continuous_apply 0).continuousAt).comp_continuousWithinAt hxc
          have hΦ : ContinuousWithinAt (fun s' ↦ (T'.pl.zOf k s').Φ) (Icc 0 S) S :=
            ((continuous_apply 1).continuousAt).comp_continuousWithinAt hxc
          simp only [hg, ReducedSystem.Dressing.η]
          exact hΦ.add (((hΛc.continuous.continuousAt).continuousWithinAt.mul hC).add
            (hηc.continuous.continuousAt).continuousWithinAt)
        have h1 : Filter.Tendsto g (nhdsWithin S (Iio S)) (nhds (g S)) := by
          have h2 := (hgc.mono Ioo_subset_Icc_self).tendsto
          rwa [nhdsWithin_Ioo_eq_nhdsLT hS0'] at h2
        refine h1.congr' ?_
        filter_upwards [hmem] with t ht using ((hCd t ht).deriv).symm
      have hL' : HasDerivWithinAt Cext (g S) (Iic S) S :=
        hL.congr (fun s' hs' ↦ hCext_le s' hs') (hCext_le S le_rfl)
      have hmS : m ≤ Cf S := ((hXc hsvS).2.2.2.2.2.2.2.1 S ⟨hsvS, le_rfl⟩).1
      have hgS : 0 < g S := (hgb S ⟨hsvS, le_rfl⟩).1
      have hR0 : HasDerivAt (fun s' ↦ Cf S + g S * (s' - S)) (g S) S := by cas
      have hR' : HasDerivWithinAt Cext (g S) (Ici S) S := by
        refine hR0.hasDerivWithinAt.congr (fun s' hs' ↦ ?_) ?_
        · rcases eq_or_lt_of_le (show S ≤ s' from hs') with h | h
          · rw [← h, hCext_le S le_rfl, sub_self, mul_zero, add_zero]
          · simp only [hCext, ite_eq_right (not_le.2 h)]
            exact max_eq_right (by nlinarith [hmS, hgS, h, mul_pos hgS (sub_pos.2 h)])
        · rw [hCext_le S le_rfl, sub_self, mul_zero, add_zero]
      exact (hL'.union hR').hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  refine ⟨ψref, pe, hψref0, hψref', ?_, ?_, ?_, ?_⟩
  · intro t' ht'
    rw [hpeq _ (hsu t' ht'), hsof, hτ t' ht']; ring
  · intro s hs
    have hσb : 0 ≤ σv' ∧ σv' ≤ 1.4112 := by
      simp only [hσv']; split_ifs with h
      · norm_num
      · have := hXc (le_of_not_gt h); exact ⟨this.2.2.2.2.1, this.2.2.2.2.2.1⟩
    have hflC : ∀ s', sv ≤ s' → T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ Cext s' := by
      intro s' hs'
      by_cases h : s' ≤ S
      · rw [hCext_le s' h]; exact ((hXc (hs'.trans h)).2.2.2.2.2.2.2.1 s' ⟨hs', h⟩).1
      · simp only [hCext, ite_eq_right h]; exact le_max_left _ _
    exact Tower.excursion_le (T'.pl.psi0 (k + 1)) c.D sv σv' hψ₀ hψ01 hD' Cext hσb hflC s hs.1
  · intro s hs
    have key : ∃ p' : ℝ, HasDerivAt
        (ReducedSystem.flatRealizedControl (T'.pl.psi0 (k + 1)) σv' c.D sv Cext) p'
        s ∧ |p'| ≤ 50 := by
      rcases lt_or_ge s sv with hlt | hge
      · obtain ⟨h1, h2, h3⟩ := Tower.dressed_pre_slope (T'.pl.psi0 (k + 1)) σv' c.D sv hZ Cext s hlt
        exact ⟨_, h1, by rw [abs_of_nonneg h2]; linarith⟩
      · have hsvS : sv ≤ S := hge.trans hs.2
        have hσ : σv' = σv := by simp only [hσv']; exact ite_eq_right (not_lt.2 hsvS)
        obtain ⟨hsv1, -, -, -, hσ0, hσ1, -, hpost, -⟩ := hXc hsvS
        have hsI : s ∈ Icc sv S := ⟨hge, hs.2⟩
        have hCd' := hCext_d s hsI
        obtain ⟨hgpos, hgabs⟩ := hgb s hsI
        have hflo : T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ Cext s := by grind
        have hcap7 : Cext s ≤ 7 := by
          rw [hCext_le s hs.2]; exact (show (T'.pl.zOf k s).C ≤
              32 / 5 from (hpost s hsI).2.2).trans (by norm_num)
        rw [hσ]
        rcases eq_or_lt_of_le hge with heq | hlt
        · subst heq
          exact ⟨0, Tower.dressed_slope_at_cross (T'.pl.psi0 (k + 1)) σv c.D sv hψ₀ hψ1
              hD'.1 hsv1 Cext
              (g sv) hCd' hflo,
            by norm_num⟩
        · by_cases hsD : s = sv + c.D
          · rw [hsD] at hCd' hgabs hflo ⊢
            obtain ⟨p', h1, h2⟩ := Tower.dressed_slope_at_land (T'.pl.psi0 (k + 1))
                σv c.D sv hψ₀ hψ1
                hD Cext (g (sv + c.D)) 2.76
              hCd' hgabs hflo
            exact ⟨p', h1, h2.trans (by norm_num)⟩
          · obtain ⟨p', h1, h2⟩ := Tower.dressed_post_slope (T'.pl.psi0 (k + 1)) σv c.D sv hψ₀ hψ1
                ⟨hσ0, by linarith⟩ hD' hZ
              Cext s (g s) 2.76 hlt hsD hCd' hgabs hflo hcap7
            exact ⟨p', h1, h2.trans (by norm_num)⟩
    obtain ⟨p', hF, hp'⟩ := key
    have hpeD : HasDerivAt pe (T'.pl.psi0 (k + 1) * p') s := hF.const_mul (T'.pl.psi0 (k + 1))
    refine ⟨hpeD.differentiableAt, ?_⟩
    rw [hpeD.deriv, abs_mul, abs_of_pos hψ₀, mul_comm]
    exact mul_le_mul_of_nonneg_right hp' hψ₀.le
  · intro u hu
    have hs := hsu u hu
    have hΦ := hΦle _ hs
    rw [hzΦ, hsof, hΩms, sub_zero, div_le_iff₀ hsq] at hΦ
    nlinarith [hΦ, hsq]

/-- The dressed manoeuvre up to `U`: from the starting box and the free-window facts, the steering
decomposition holds, the child coordinate obeys its window law, and after the crossing `Φ ≥ 1`. -/
theorem manR_dressed
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (hwinF : ∀ s ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))),
      T'.pl.tauTilt k s = 0 ∧ T'.pl.Omega k s = 0 ∧ T'.pl.xiN k s = (T'.pl.xiN k s 1) • e 1 ∧
      0 < T'.pl.xiN k s 1 ∧
      0 < inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s) ∧ -1 ≤ T'.pl.childZ k s ∧
      T'.pl.childZ k s ≤ 1 ∧
      0.993 ≤ T'.pl.khat k s ∧ T'.pl.khat k s ≤ 1.0001)
    (hbox : T'.pl.manStart (k + 1) ≤ ts →
      0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
      0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) ∧
      |T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))
          - Real.sqrt 2| ≤ 1 / 50 ∧
      T'.pl.psi0 (k + 1) ≤ 1 / 100 ∧ T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
          Real.exp 0.0064 * T.pl.Aflat k ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ∈
        Icc (0 : ℝ) (3 / 2))
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7)
    (hd : ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
          (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
          T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
        (T'.pl.zOf k) 0 (T'.pl.slow k U))
    (hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800) :
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 6.4) ∧
    ((∀ s' ∈ Icc 0 (T'.pl.slow k U),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) →
          T'.pl.slow k U ≤ 2.1) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, T'.pl.slow k u ≤ 1 → T'.pl.childC k u ≤ 3 / 5) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, -1 ≤ T'.pl.childC k u) ∧
    (∃ ψref pe : ℝ → ℝ,
      ψref (T'.pl.manStart (k + 1)) = T'.pl.ψ (T'.pl.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) t₁) t') ∧
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) U, T'.pl.ψ t' = ψref t' + pe (T'.pl.slow k t')) ∧
      (∀ s ∈ Icc 0 (T'.pl.slow k U), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.pl.psi0 (k + 1)) ∧
      (∀ s ∈ Icc 0 (T'.pl.slow k U), DifferentiableAt ℝ pe s ∧
          |deriv pe s| ≤ 50 * T'.pl.psi0 (k + 1)) ∧
      (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
        T'.pl.Omega k u ≤ 2.8 * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))))) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      1 ≤ (T'.pl.zOf k (T'.pl.slow k u)).Φ) := by
  obtain ⟨d, hd1, hbig, hsmall, hsol⟩ := hd
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hSR : T.StateRed Cn k := hD.state.1
  obtain ⟨htks, htst⟩ := hts
  obtain ⟨hmsU, hUts⟩ := hU
  set ms := T'.pl.manStart (k + 1)
  obtain ⟨-, -, _, ht0D, -, -, -, -, -, hlay, -, -, hψ0, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun ⟨htks, htst⟩
  obtain ⟨hΘ₀, -, -, hψ1, hAms, hwbox⟩ := hbox hms
  have hAflat : 0 < T'.pl.Aflat k := (hlay k le_rfl).1
  have hAwin := Tower.stepFacts_suppliers_aux_sc_window (hrec ms ⟨ht0D.le, hms⟩).1 ms
      ⟨ht0D.le, le_rfl⟩
  have hAms_pos : 0 < T'.pl.Agrad k ms := by
    by_contra h; push Not at h
    have : T'.pl.Agrad k ms / T'.pl.Aflat k ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hAflat.le
    linarith [hAwin.1, Real.exp_pos (-(1e-6 : ℝ))]
  have hκA : 0 < κc * T'.pl.Agrad k ms := mul_pos hκ hAms_pos
  have hϖ : 0 < T'.pl.varpiS k := mul_pos hψ0 (Real.sqrt_pos.2 hκA)
  have hΩms : T'.pl.Omega k ms = 0 := (hwinF ms ⟨ht0D.le, le_min hms le_rfl⟩).2.1
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hslow_mono : ∀ u v, u ≤ v → T'.pl.slow k u ≤ T'.pl.slow k v := by
    intro u v h; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hAfk : T'.pl.Aflat k = T.pl.Aflat k := (hlay k le_rfl).2.1
  have hσk_pos : 0 < T'.pl.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ hAflat)
  have hσm_le : Real.sqrt (κc * T'.pl.Agrad k ms) ≤ Real.exp 0.0032 * T'.pl.sigmaFlat k := by
    have h1 : κc * T'.pl.Agrad k ms ≤ Real.exp 0.0064 * (κc * T'.pl.Aflat k) := by
      rw [hAfk]; nlinarith [hAms]
    calc Real.sqrt (κc * T'.pl.Agrad k ms) ≤
          Real.sqrt (Real.exp 0.0064 * (κc * T'.pl.Aflat k)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Real.exp 0.0064) * T'.pl.sigmaFlat k := by
        rw [Real.sqrt_mul (Real.exp_pos _).le]; rfl
      _ = Real.exp 0.0032 * T'.pl.sigmaFlat k := by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
  have hslow_ts : T'.pl.slow k ts ≤ 4 := by
    rw [hslow_eq]; unfold Tower.TowerData.varpiS
    have hel := helapsed hms
    have hdt : 0 ≤ ts - ms := by linarith
    have h1 := mul_le_mul_of_nonneg_left hσm_le (mul_nonneg hψ0.le hdt)
    have : T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k ms) * (ts - ms) =
        T'.pl.psi0 (k + 1) * (ts - ms) * Real.sqrt (κc * T'.pl.Agrad k ms) := by ring
    rw [this]
    have he : Real.exp 0.0032 ≤ 1.0033 := by cega
    nlinarith [Real.exp_pos (0.0032 : ℝ), hψ0, hσk_pos]
  have hU4 : T'.pl.slow k U ≤ 4 := (hslow_mono U ts hUts).trans hslow_ts
  have hUt1 : U ≤ t₁ := hUts.trans htst
  have hUI : U ∈ Icc (T.pl.t k) t₁ := ⟨ht0D.le.trans hmsU, hUt1⟩
  have hrunU : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext
      Λnext aPrevNext U :=
    Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun hSR.t_mono.monotoneOn
      hSR.t_zero U hUI
  have hregU : T'.RunRegular k U := hreg.mono hUt1
  have hsvc := manR_dressed_s_tr_2_aux_svc K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' U hk hSR
      hrunU hregU hϖ hψ0 hψ1 hΘ₀ hU4 d hd1 hbig hsmall hsol
  have hbox' : IsBoxPoint (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) ms)
      (T'.pl.levelScale k * T'.pl.whatD (k + 1) ms / T'.pl.growth (k + 1) ms) := by
    refine ⟨⟨hψ0, hψ1, ?_, hwbox, InBox.cell_of_le hψ0 hψ8
      (by unfold Tower.TowerData.entryXOf; split_ifs <;> norm_num)⟩, hΘ₀⟩
    unfold Tower.TowerData.entryXOf; split_ifs <;> simp
  have hlenU : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → 1.8990 ≤ sv →
      T'.pl.slow k U - sv ≤ 1.921 :=
    fun sv h _ ↦ by
    have h2 :=
      c.le; rw [Tower.flatScheme.Dhi_eq] at h2; linarith [(hslow_mono U ts hUts).trans (hov sv h)]
  obtain ⟨hfloorΦ, hcap, hlow⟩ :=
    childC_floor_abs_le_of_dressed K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' U hk hSR hrunU
        hregU hϖ hψ0 hψ1 hΘ₀ hsvc U ⟨hmsU, le_rfl⟩ hU4
    d hd1 hbig hsmall hsol hD.lw hbox' hcapU hlenU
  have h21 : (∀ s' ∈ Icc 0 (T'.pl.slow k U),
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) →
      T'.pl.slow k U ≤ 2.1 :=
    fun hunc ↦ manR_dressed_s_tr_2_aux_cross21 K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' U hk
      hSR hrunU hregU hϖ hψ0 hψ1 hΘ₀ hsvc U ⟨hmsU, le_rfl⟩ d hd1 hbig hsmall
      hsol hunc
  have hcoast := manR_dressed_s_tr_2_aux_coast K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' U hk
      hSR hrunU hregU hϖ hψ0 hψ1 hΘ₀ hsvc U ⟨hmsU, le_rfl⟩ hU4 d hd1 hbig hsmall hsol
  have hbundle := manR_dressed_s_cyl_5_aux_bundle K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T'
      t₁ hk hSR hrun hreg hϖ hψ0 hψ1 hΘ₀ U ⟨hmsU, hUt1⟩ hU4 hsvc d hd1 hbig hsmall hsol
    hD.lw hbox' (fun u hu ↦ (hcap u hu).trans (by norm_num)) h21 hΩms hκA hfloorΦ
  exact ⟨fun u hu ↦ (hcap u hu).trans (by norm_num), h21, fun u hu hx ↦ (hfloorΦ u hu hx).1,
      hcoast, hlow, hbundle,
    fun u hu hx ↦ (hfloorΦ u hu hx).2⟩

/-- On a dressed manoeuvre with slow time at most `3.82` and `childC ≤ 7`, in fact
`|childC k u| ≤ 63/10`. -/
theorem childC_le_63_of_dressed (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (t₁ : ℝ) (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ1 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))) (hlw : LandingWindowsW)
    (hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))))
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) t₁) (hU38 : T'.pl.slow k U ≤ 382 / 100)
    (hdm : DressedManoeuvreRing T' k U t₁)
    (hcap7 : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, T'.pl.childC k u ≤ 7) :
    ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 63 / 10 := by
  obtain ⟨-, -, -, -, -, -, -, -, hlowC, ⟨d, hd1, hbig, hsmall, hsol, -⟩, -, -⟩ := hdm
  have hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7 := fun u hu ↦
    abs_le.2 ⟨by linarith [hlowC u hu], hcap7 u hu⟩
  have hU4 : T'.pl.slow k U ≤ 4 := by linarith
  obtain ⟨hmsU, hUt1⟩ := hU
  have ht0D : T.pl.t k < T'.pl.manStart (k + 1) := hrun.2.2.2.2.1
  have hUI : U ∈ Icc (T.pl.t k) t₁ := ⟨ht0D.le.trans hmsU, hUt1⟩
  have hrunU : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext
      Λnext aPrevNext U :=
    Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun hSR.t_mono.monotoneOn
      hSR.t_zero U hUI
  have hregU : T'.RunRegular k U := hreg.mono hUt1
  have hsvc := manR_dressed_s_tr_2_aux_svc K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' U hk hSR
      hrunU hregU hϖ hψ₀ hψ1 hΘ₀
    hU4 d hd1 hbig hsmall hsol
  exact (childC_floor_abs_le_of_dressed K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' U hk hSR
      hrunU hregU hϖ hψ₀ hψ1
    hΘ₀ hsvc U ⟨hmsU, le_rfl⟩ hU4 d hd1 hbig hsmall hsol hlw hbox hcapU fun sv _ hsv ↦ by
      linarith).2.1

end Chain
end Tower
end EulerBlowup.Ring
