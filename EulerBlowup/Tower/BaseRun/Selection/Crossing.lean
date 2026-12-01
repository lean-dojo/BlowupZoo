/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.StageStep.ControlSmooth
import EulerBlowup.StageStep.GrowthTailRing.DipFloor
import EulerBlowup.StageStep.GrowthTailRing.GrowthTail.FlatManoeuvre
import EulerBlowup.StageStep.OverTiltTail
import EulerBlowup.StageStep.PreCrossTail
import EulerBlowup.StageStep.NextStage.Drive.WindowEstimates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.RunFacts
import CAS.CEGA

/-!
# Crossing, amplitude window and hold law of a base run

A full stage run is a partial run up to every time of its stage
(`isPartialRun_of_isStageRun_ring`). Up to the crossing a base run is a dressed pre-crossing run of
the flat control from the base state, and after it the steering follows the flat over-tilt control
(`base_prefix_is_preCrossing_ring`). Its growth stays within the amplitude windows
`growth θ_seed ≤ 31 θ_park` and `growth θ_seed ≤ 32 θ_park` (`base_ampwin31_ring`,
`base_ampwin_capAll_ring`) and increases up to slow time `8/5` (`base_growth_monotone_upTo85`), and
after landing the drive follows the hold law (`base_holdLaw_of_run_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- A full stage run of stage `k + 1` is a partial run up to every time `t₁ ∈ [t_k, t_{k+1}]`. -/
theorem isPartialRun_of_isStageRun_ring {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ) (c : ControlMember flatScheme) (βnext Λnext aPrevNext : ℝ)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ η b) Kop T' k c βnext Λnext aPrevNext)
    (ht0 : 0 ≤ T.pl.t k) (h0 : 0 ≤ T.pl.tIn 1) (hmono : MonotoneOn T.pl.t {i | i ≤ k})
    (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (T.pl.t k) (T'.pl.t (k + 1))) :
    T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ η b) Kop T' k c βnext Λnext
      aPrevNext t₁ := by
  obtain ⟨hkt, ht1⟩ := ht₁
  have htD := hrun.tD_gt
  have hle : T.pl.t k ≤ T'.pl.t (k + 1) := (htD.1.trans htD.2).le
  have hfull : T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ η b) Kop T' k c βnext Λnext
      aPrevNext (T'.pl.t (k + 1)) := by
    refine ⟨hrun.agrees, hrun.beta, hrun.sched.1, hle, htD.1, fun h ↦ absurd h (lt_irrefl _),
        hrun.lam, hrun.sched.2,
      hrun.slope_in, ?_, ?_, ?_, hrun.smooth, hrun.smooth_ends, hrun.kin_cont, ?_, hrun.steering,
        hrun.kin_realised, hrun.nodeKin,
      hrun.usesK⟩
    · intro hk t' ht' hlt
      exact hrun.slope_first hk t' ⟨ht'.1, hlt⟩
    · intro _
      exact hrun.slope_out
    · intro t' ht'
      have hmin : min (T'.pl.t (k + 1)) (T'.pl.manStart (k + 1)) = T'.pl.manStart (k + 1) :=
        min_eq_right htD.2.le
      rw [hmin] at ht' ⊢
      exact hrun.window_law t' ht'
    · intro _
      obtain ⟨ψref, hinit, hder, hexc⟩ := hrun.manoeuvre
      have hϖ : T'.pl.varpiS k ≠ 0 :=
        Tower.isPartialRun_of_isStageRun_aux_varpi T'.pl k c.D ψref hinit hexc
      have hinv : ∀ t', T'.pl.ofSlow k (T'.pl.slow k t') = t' := by
        intro t'
        have hϖ' := hϖ
        unfold Tower.TowerData.varpiS at hϖ'
        unfold Tower.TowerData.ofSlow Tower.TowerData.slow Tower.TowerData.varpiS
        rw [mul_div_cancel_left₀ _ hϖ']
        ring
      refine ⟨ψref, fun s ↦ T'.pl.ψ (T'.pl.ofSlow k s) - ψref (T'.pl.ofSlow k s), fun s ↦
          T'.pl.childC k (T'.pl.ofSlow k s),
        T'.pl.slow k (T'.pl.t (k + 1)), hinit, hder, hexc, ?_⟩
      intro t' _
      change T'.pl.childC k (T'.pl.ofSlow k (T'.pl.slow k t')) = T'.pl.childC k t' ∧
        T'.pl.ψ t' = ψref t' + (T'.pl.ψ (T'.pl.ofSlow k (T'.pl.slow k t')) -
          ψref (T'.pl.ofSlow k (T'.pl.slow k t')))
      rw [hinv]
      exact ⟨rfl, by ring⟩
  have hdiff : DifferentiableAt ℝ T'.pl.ψ t₁ := by
    rcases eq_or_lt_of_le ht1 with h | h
    · rw [h]; exact hrun.smooth_ends.2.1
    · rcases eq_or_lt_of_le hkt with h' | h'
      · rw [← h']; exact hrun.smooth_ends.1
      · have h0' : 0 < t₁ := lt_of_le_of_lt ht0 h'
        exact ((hrun.smooth.differentiableOn (by simp)) t₁ ⟨h0'.le, ht1⟩).differentiableAt
            (Icc_mem_nhds h0' h)
  have hβ := hrun.beta
  have hΛ := hrun.lam
  have ha := hrun.sched.2
  rw [← hβ, ← hΛ, ← ha] at hfull ⊢
  exact Tower.isPartialRun_restrict Kop hK χ₀ hχ η T T' b k c (T'.pl.t (k + 1)) t₁ hfull hmono h0
    ⟨hkt, ht1⟩ hdiff

/-- Up to its crossing a base run is a dressed pre-crossing run of the flat control from the base
state, and after the crossing its steering follows the flat over-tilt control and the reduced run
solves the dressed equation up to the landing. -/
theorem base_prefix_is_preCrossing_ring {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (βnext t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hϖ : 0 < T'.pl.varpiS 0) (hψ₀ : 0 < T'.pl.psi0 1) (hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (hψ₀' : T'.pl.psi0 1 ≤ 1 / 2) (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart 1) t₁)
    (dR : ReducedSystem.Dressing)
    (hdR : dR.IsC1)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
      T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0 (T'.pl.slow 0 U)) :
    ∃ sv σv : ℝ, 0 < sv ∧
      (∀ s ∈ Icc 0 (T'.pl.slow 0 U), T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1 =
        ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
          T'.pl.childC 0 (T'.pl.ofSlow 0 s')) s) ∧
      T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) (Tower.TowerData.entryXOf 1)
        (T'.pl.growth 1 (T'.pl.manStart 1))
        (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1)) ∧
      (∀ s ∈ Icc 0 (min (T'.pl.slow 0 U) sv),
        T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1 = flatControl s) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR flatControl (T'.pl.zOf 0) 0
        (min (T'.pl.slow 0 U) sv) ∧
      (∀ s ∈ Ico 0 (min (T'.pl.slow 0 U) sv),
        overTilt (T'.pl.psi0 1) (flatControl s) (T'.pl.zOf 0 s).C < 1) ∧
      (sv ≤ T'.pl.slow 0 U →
        (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
          (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) ∧
        overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 ∧
        HasDerivWithinAt (fun s ↦
          overTilt (T'.pl.psi0 1) (flatControl s) (T'.pl.childC 0 (T'.pl.ofSlow 0 s))) σv
          (Iic sv) sv ∧
        1 ≤ sv ∧ σv = ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) ∧
        (∃ R : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 1) (Tower.TowerData.entryXOf 1)
            (T'.pl.growth 1 (T'.pl.manStart 1))
            (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
              T'.pl.growth 1 (T'.pl.manStart 1))
            flatControl dR, R.x = T'.pl.zOf 0 ∧ R.sv = sv) ∧
        (∀ s ∈ Ioc sv (min (T'.pl.slow 0 U) (sv + c.D)),
          T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1 =
            ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D (s - sv) (T'.pl.zOf 0 s).C) ∧
        ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR
          (fun s ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D
            (s - sv) (T'.pl.zOf 0 s).C)
            (T'.pl.zOf 0) sv
          (min (T'.pl.slow 0 U) (sv + c.D))) := by
  have hd1 : dR.IsC1 := hdR
  have hmsU_ : (T'.pl.manStart 1) ≤ U := hU.1
  have hUt : U ≤ t₁ := hU.2
  have hmst : (T'.pl.manStart 1) ≤ t₁ := hmsU_.trans hUt
  have hslow : ∀ t', T'.pl.slow 0 t' = T'.pl.varpiS 0 * (t' - (T'.pl.manStart 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.pl.slow 0 (T'.pl.ofSlow 0 s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsof : ∀ t', T'.pl.ofSlow 0 (T'.pl.slow 0 t') = t' := fun t' ↦ by grind
  have hof0 : ∀ s, 0 ≤ s → (T'.pl.manStart 1) ≤ T'.pl.ofSlow 0 s := fun s hs ↦ by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hofmono : Monotone (T'.pl.ofSlow 0) := fun a b hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  have hofU : ∀ s, 0 ≤ s → s ≤ T'.pl.slow 0 U → T'.pl.ofSlow 0 s ∈ Icc (T'.pl.manStart 1) t₁ :=
    fun s hs hsU ↦
    ⟨hof0 s hs, by have := hofmono hsU; rw [hsof] at this; exact this.trans hUt⟩
  have hof00 : T'.pl.ofSlow 0 0 = (T'.pl.manStart 1) := by
    unfold Tower.TowerData.ofSlow; rw [zero_div, add_zero]
  have hrun' := hrun
  obtain ⟨-, -, -, _, _, -, -, -, -, -, heq8, -, -, -, -, hman, -, -, -, -⟩ := hrun'
  obtain ⟨ψref, pe, C, SD, hψref0, hψref, hexc, hCψ⟩ := hman hmst
  obtain ⟨sv, σv, hpos, hlt, heq1, hslope, hpe, _⟩ := hexc
  have hCC : ∀ s, 0 ≤ s → s ≤ T'.pl.slow 0 U → C s = T'.pl.childC 0 (T'.pl.ofSlow 0 s) :=
    fun s hs hsU ↦ by
    have := (hCψ _ (hofU s hs hsU)).1; rwa [hofs] at this
  have hψref_zero : ∀ t' ∈ Icc (T'.pl.manStart 1) t₁, ψref t' = 0 :=
    (base_drive_window_ring Cg b K hK χ₀ hχ η T₀ T' c βnext t₁ hrun hB').2 hmst ψref hψref0 hψref
  have hp : ∀ s, 0 ≤ s → s ≤ T'.pl.slow 0 U →
      T'.pl.ψ (T'.pl.ofSlow 0 s) / (T'.pl.psi0 1) =
        ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv C s := by
    grind
  have hzC : ∀ s, (T'.pl.zOf 0 s).C = T'.pl.childC 0 (T'.pl.ofSlow 0 s) := fun s ↦ rfl
  have hinit : T'.pl.zOf 0 0 =
      rsInit (T'.pl.psi0 1) (Tower.TowerData.entryXOf 1) (T'.pl.growth 1 (T'.pl.manStart 1))
      (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1)) := by
    unfold Tower.TowerData.zOf rsInit
    rw [hof00, heq8 hmst, sub_self, zero_div,
        mul_comm (Tower.TowerData.entryXOf 1) (T'.pl.psi0 1), mul_assoc]
  set m : ℝ := min (T'.pl.slow 0 U) sv
  have hmU : m ≤ T'.pl.slow 0 U := min_le_left _ _
  have hmsv : m ≤ sv := min_le_right _ _
  have hpflat : ∀ s ∈ Icc 0 m, T'.pl.ψ (T'.pl.ofSlow 0 s) / (T'.pl.psi0 1) = flatControl s := by
    intro s hs
    rw [hp s hs.1 (hs.2.trans hmU)]
    unfold ReducedSystem.flatRealizedControl; rw [ite_eq_left (hs.2.trans hmsv)]
  obtain ⟨hzc, hzd⟩ := hsol
  have hsolFlat : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR flatControl
      (T'.pl.zOf 0) 0 m := by
    refine ⟨hzc.mono (Icc_subset_Icc_right hmU), fun s hs ↦ ?_⟩
    have h := hzd s ⟨hs.1, hs.2.trans_le hmU⟩
    have h' : HasDerivAt (T'.pl.zOf 0)
        (ReducedSystem.dressedRsField (T'.pl.psi0 1) dR s
          (T'.pl.ψ (T'.pl.ofSlow 0 s) / (T'.pl.psi0 1)) (T'.pl.zOf 0 s)) s := h
    rwa [hpflat s ⟨hs.1.le, hs.2.le⟩] at h'
  have hbeforeM : ∀ s ∈ Ico 0 m, overTilt (T'.pl.psi0 1) (flatControl s) (T'.pl.zOf 0 s).C < 1 := by
    grind
  have hpreal : ∀ s ∈ Icc 0 (T'.pl.slow 0 U), T'.pl.ψ (T'.pl.ofSlow 0 s) / (T'.pl.psi0 1) =
      ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
        T'.pl.childC 0 (T'.pl.ofSlow 0 s')) s := by
    intro s hs
    rw [hp s hs.1 hs.2]
    unfold ReducedSystem.flatRealizedControl
    rw [hCC s hs.1 hs.2]
  refine ⟨sv, σv, hpos, hpreal, hinit, hpflat, hsolFlat, hbeforeM, fun hsvU ↦ ?_⟩
  have hmeq : m = sv := min_eq_right hsvU
  have hsvt : T'.pl.ofSlow 0 sv ≤ t₁ := (hofU sv hpos.le hsvU).2
  have hbefore : ∀ s ∈ Ico 0 sv,
      overTilt (T'.pl.psi0 1) (flatControl s) (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1 := by
    intro s hs; rw [← hCC s hs.1 (hs.2.le.trans hsvU)]; exact hlt s hs
  have hcross : overTilt (T'.pl.psi0 1) (flatControl sv)
      (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 := by
    rw [← hCC sv hpos.le hsvU]; exact heq1
  have hagree : ∀ s ∈ Iic sv, overTilt (T'.pl.psi0 1) (flatControl s) (C s) =
      overTilt (T'.pl.psi0 1) (flatControl s) (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) := by
    intro s hs
    rcases le_or_gt s 0 with h0 | h0
    · have hfs : flatControl s = 0 := by
        unfold flatControl; exact ReducedSystem.flatStep_of_nonpos s h0
      unfold overTilt; rw [hfs]; simp
    · rw [hCC s h0.le (le_trans hs hsvU)]
  have hslopeRun : HasDerivWithinAt (fun s ↦
      overTilt (T'.pl.psi0 1) (flatControl s) (T'.pl.childC 0 (T'.pl.ofSlow 0 s))) σv (Iic sv) sv :=
    hslope.congr (fun s hs ↦ (hagree s hs).symm) (hagree sv self_mem_Iic).symm
  have hsv1 : 1 ≤ sv := hsvc sv hpos hbefore hcross hsvt
  set Cf : ℝ → ℝ := fun s ↦ (T'.pl.zOf 0 s).C
  have hCd : ∀ s ∈ Ioo 0 (T'.pl.slow 0 U),
      HasDerivAt Cf ((T'.pl.zOf 0 s).Φ + dR.η s (T'.pl.zOf 0 s).C) s := by
    intro s hs
    exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s (hzd s hs)
  have hηc : Continuous (fun q : ℝ × ℝ ↦ dR.η q.1 q.2) := by
    unfold ReducedSystem.Dressing.η
    exact ((hd1.2.2.2.1.continuous.comp continuous_fst).mul continuous_snd).add
      (hd1.2.2.2.2.continuous.comp continuous_fst)
  have hgc : ContinuousOn (fun s ↦ (T'.pl.zOf 0 s).Φ + dR.η s (T'.pl.zOf 0 s).C)
      (Icc 0 (T'.pl.slow 0 U)) := by
    have hΦ : ContinuousOn (fun s ↦ (T'.pl.zOf 0 s).Φ) (Icc 0 (T'.pl.slow 0 U)) :=
      (continuous_apply 1).comp_continuousOn hzc
    have hC0 : ContinuousOn (fun s ↦ (T'.pl.zOf 0 s).C) (Icc 0 (T'.pl.slow 0 U)) :=
      (continuous_apply 0).comp_continuousOn hzc
    exact hΦ.add (hηc.comp_continuousOn (continuousOn_id.prodMk hC0))
  have hCwithin : HasDerivWithinAt Cf ((T'.pl.zOf 0 sv).Φ + dR.η sv (T'.pl.zOf 0 sv).C)
      (Iic sv) sv := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 sv) ?_ ?_ (Ioo_mem_nhdsLT hpos) ?_
    · exact fun s hs ↦ (hCd s ⟨hs.1, hs.2.trans_le hsvU⟩).differentiableAt.differentiableWithinAt
    · exact (((continuous_apply 0).comp_continuousOn hzc).continuousWithinAt ⟨hpos.le, hsvU⟩).mono
        (fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hsvU⟩)
    · have hcw : ContinuousWithinAt (fun s ↦ (T'.pl.zOf 0 s).Φ + dR.η s (T'.pl.zOf 0 s).C)
          (Ioo 0 sv) sv :=
        ((hgc sv ⟨hpos.le, hsvU⟩).mono (fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hsvU⟩))
      have hlim := hcw.tendsto
      rw [nhdsWithin_Ioo_eq_nhdsLT hpos] at hlim
      refine hlim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hpos) fun s hs ↦ ?_)
      exact ((hCd s ⟨hs.1, hs.2.trans_le hsvU⟩).deriv).symm
  have hH1 : flatStep sv = 1 := ReducedSystem.flatStep_of_one_le sv hsv1
  have hH' : deriv flatStep sv = 0 := by
    have hcl : IsClosed {x : ℝ | deriv flatStep x = 0} :=
      isClosed_eq (ReducedSystem.flatStep_contDiff.continuous_deriv (by simp)) continuous_const
    have hsub : Ioi (1 : ℝ) ⊆ {x : ℝ | deriv flatStep x = 0} := fun x hx ↦ by
      have hev : flatStep =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun s' hs' ↦
          ReducedSystem.flatStep_of_one_le s' (le_of_lt hs')
      change deriv flatStep x = 0
      rw [hev.deriv_eq, deriv_const]
    have hmem : sv ∈ closure (Ioi (1 : ℝ)) := by rw [closure_Ioi]; exact hsv1
    exact closure_minimal hsub hcl hmem
  have hgd : HasDerivAt (fun s ↦
      Real.tan ((T'.pl.psi0 1) * flatControl s) / (T'.pl.psi0 1)) 0 sv := by
    have hfs : HasDerivAt flatStep 0 sv := by
      rw [← hH']; exact (ReducedSystem.flatStep_contDiff.differentiable (by simp) sv).hasDerivAt
    have hin : HasDerivAt (fun s ↦ (T'.pl.psi0 1) * flatControl s) 0 sv := by
      unfold flatControl; simpa using hfs.const_mul (T'.pl.psi0 1)
    have hcos : Real.cos ((T'.pl.psi0 1) * flatControl sv) ≠ 0 := by
      unfold flatControl; rw [hH1, mul_one]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],
          by linarith [Real.pi_gt_three]⟩).ne'
    have htan := (Real.hasDerivAt_tan hcos).comp sv hin
    simpa using htan.div_const (T'.pl.psi0 1)
  have hβ' : HasDerivWithinAt (fun s ↦
      overTilt (T'.pl.psi0 1) (flatControl s) (T'.pl.childC 0 (T'.pl.ofSlow 0 s)))
      (((T'.pl.zOf 0 sv).Φ + dR.η sv (T'.pl.zOf 0 sv).C) *
        (Real.tan ((T'.pl.psi0 1) * flatControl sv) / (T'.pl.psi0 1)) +
        Cf sv * 0) (Iic sv) sv := by
    have h := hCwithin.mul hgd.hasDerivWithinAt
    refine h.congr (fun s _ ↦ ?_) ?_
    · change T'.pl.childC 0 (T'.pl.ofSlow 0 s) * Real.tan ((T'.pl.psi0 1) * flatControl s) /
          (T'.pl.psi0 1) = _
      rw [mul_div_assoc]; rfl
    · change T'.pl.childC 0 (T'.pl.ofSlow 0 sv) * Real.tan ((T'.pl.psi0 1) * flatControl sv) /
          (T'.pl.psi0 1) = _
      rw [mul_div_assoc]; rfl
  have hσ : σv = ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) := by
    have := (uniqueDiffWithinAt_Iic sv).eq_deriv _ hslopeRun hβ'
    rw [this]
    unfold ReducedSystem.dressedCoastSigma flatControl
    rw [hH1, mul_one, mul_zero, add_zero, mul_div_assoc]
  have hsolSv : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR flatControl (T'.pl.zOf 0) 0 sv := by
    rw [← hmeq]; exact hsolFlat
  have hΘne : T'.pl.growth 1 (T'.pl.manStart 1) ≠ 0 := hΘ₀.ne'
  let R : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 1)
       (Tower.TowerData.entryXOf 1) (T'.pl.growth
      1 (T'.pl.manStart 1))
      (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) / T'.pl.growth 1 (T'.pl.manStart 1))
          flatControl dR :=
    { x := T'.pl.zOf 0, sv := sv, Θ₀_pos := hΘ₀, sv_pos := hpos, solves := hsolSv,
      init := by rw [div_mul_cancel₀ _ hΘne]; exact hinit,
      before := fun s hs ↦ by rw [hzC, ← hCC s hs.1 (hs.2.le.trans hsvU)]; exact hlt s hs,
      crossing := by rw [hzC, ← hCC sv hpos.le hsvU]; exact heq1 }
  set m' : ℝ := min (T'.pl.slow 0 U) (sv + c.D)
  have hpOT : ∀ s ∈ Ioc sv m', T'.pl.ψ (T'.pl.ofSlow 0 s) / (T'.pl.psi0 1) =
      ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D (s - sv) (T'.pl.zOf 0 s).C := by
    intro s hs
    have hsU : s ≤ T'.pl.slow 0 U := hs.2.trans (min_le_left _ _)
    rw [hp s (hpos.le.trans hs.1.le) hsU]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (not_le.2 hs.1), ite_eq_left (hs.2.trans (min_le_right _ _)), hzC,
        hCC s (hpos.le.trans hs.1.le) hsU]
  have hsolOT : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR
      (fun s ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D (s - sv) (T'.pl.zOf 0 s).C)
        (T'.pl.zOf 0) sv m' := by
    refine ⟨hzc.mono (Icc_subset_Icc hpos.le (min_le_left _ _)), fun s hs ↦ ?_⟩
    have h' : HasDerivAt (T'.pl.zOf 0) (ReducedSystem.dressedRsField (T'.pl.psi0 1) dR s
        (T'.pl.ψ (T'.pl.ofSlow 0 s) / (T'.pl.psi0 1)) (T'.pl.zOf 0 s)) s :=
      hzd s ⟨hpos.trans hs.1, hs.2.trans_le (min_le_left _ _)⟩
    rwa [hpOT s ⟨hs.1, hs.2.le⟩] at h'
  exact ⟨hbefore, hcross, hslopeRun, hsv1, hσ, ⟨R, rfl, rfl⟩, hpOT, hsolOT⟩

/-- The base amplitude window bound with constant `C`, given that the layer-one growth stays
below `C * exp Λ₁` on the run. -/
private theorem base_ampwin_ring_of_growth_le (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b)
    (hψ₀ : 0 < T'.pl.psi0 1) (hψ100 : T'.pl.psi0 1 ≤ 1 / 100) (hϖ : 0 < T'.pl.varpiS 0)
    (hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1))
    (dR : ReducedSystem.Dressing) (hdR : dR.IsC1) (hRB : dR.InRealizedBigBox)
    (hsol : T'.pl.manStart 1 ≤ t₁ →
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
        T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁))
    (hwin : ∀ u ∈ Icc 0 t₁, u ≤ T'.pl.manStart 1 → 0 < T'.pl.growth 1 u)
    (hW : LandingWindowsW) (hcD : c.D ≤ rbD2) (hPΛ : (T'.pl.P 1).Λ = Λ₁)
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (hw : 0 ≤ T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
      T'.pl.growth 1 (T'.pl.manStart 1) ∧
      T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1) ≤ 3 / 2)
    (hland : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.slow 0 t₁ ≤ sv + c.D)
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart 1) t₁,
      (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
        overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
      T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u)
    (hseed : (T'.pl.P 1).thetaSeed = (T'.pl.P 1).thetaPark * Real.exp (-(T'.pl.P 1).Λ))
    (hθp : 0 ≤ (T'.pl.P 1).thetaPark) (C : ℝ)
    (hG : (∀ u ∈ Icc 0 t₁, 0 < T'.pl.growth 1 u) →
      (∀ u ∈ Icc 0 t₁, T'.pl.ofSlow 0 (8 / 5) < u →
        Real.log (T'.pl.growth 1 u) ≤ Real.log (T'.pl.growth 1 (T'.pl.ofSlow 0 (8 / 5))) + 9 / 20) →
      ∀ u ∈ Icc 0 t₁, T'.pl.growth 1 u ≤ C * Real.exp Λ₁) :
    (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
      C * (T'.pl.P 1).thetaPark) ∧
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
        T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
        Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) := by
  have hψ1 : T'.pl.psi0 1 ≤ 1 / 100 := hψ100
  have heps : ∀ s, |dR.ε₁ s| ≤ 0.0015 ∧ |dR.ε₂ s| ≤ 0.0015 ∧ |dR.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  have hΛb : ∀ s, |dR.Λ s| ≤ 0.00032 := hRB.lam
  have hηR : ∀ s, |dR.ηadd s| ≤ 0.002 := fun s ↦ (hRB.eta s).trans (by norm_num)
  have hslow : ∀ t', T'.pl.slow 0 t' = T'.pl.varpiS 0 * (t' - T'.pl.manStart 1) := fun _ ↦ rfl
  have hsof : ∀ t', T'.pl.ofSlow 0 (T'.pl.slow 0 t') = t' := fun t' ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hofs : ∀ s, T'.pl.slow 0 (T'.pl.ofSlow 0 s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hofmono : ∀ a b' : ℝ, a ≤ b' → T'.pl.ofSlow 0 a ≤ T'.pl.ofSlow 0 b' := fun a b' hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  set ψ₀ := T'.pl.psi0 1
  set Θ₀ := T'.pl.growth 1 (T'.pl.manStart 1)
  set w := T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) / Θ₀ with hwdef
  set X := Tower.TowerData.entryXOf 1 with hXdef
  have hX01 : X ∈ Icc (0 : ℝ) 1 := by
    rw [hXdef]; unfold Tower.TowerData.entryXOf; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hbox : IsBoxPoint ψ₀ X Θ₀ w :=
    ⟨⟨hψ₀, hψ1, hX01, hw, by rw [hXdef, Tower.TowerData.entryXOf_one]; norm_num⟩, hΘ₀⟩
  have hman : ∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 < u →
      0 < T'.pl.growth 1 u ∧ (T'.pl.ofSlow 0 (8 / 5) < u →
        Real.log (T'.pl.growth 1 u) ≤
          Real.log (T'.pl.growth 1 (T'.pl.ofSlow 0 (8 / 5))) + 9 / 20) := by
    intro u hu hum
    have hmst : T'.pl.manStart 1 ≤ t₁ := hum.le.trans hu.2
    set σ := T'.pl.slow 0 u with hσdef
    have hσ0 : 0 < σ := by rw [hσdef, hslow]; exact mul_pos hϖ (by linarith)
    have hσ1 : σ ≤ T'.pl.slow 0 t₁ := by
      rw [hσdef, hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le
    have hgrow : ∀ s, T'.pl.growth 1 (T'.pl.ofSlow 0 s) = (T'.pl.zOf 0 s).Θ := fun s ↦ by
      simp [Tower.TowerData.zOf, St.Θ]
    have hgu : T'.pl.growth 1 u = (T'.pl.zOf 0 σ).Θ := by rw [← hgrow, hσdef, hsof]
    have h85u : T'.pl.ofSlow 0 (8 / 5) < u → 8 / 5 < σ := fun h ↦ by
      have := h; rw [← hsof u] at this
      by_contra hle; push Not at hle; exact absurd (hofmono _ _ hle) (not_le.2 this)
    obtain ⟨sv, σv, hsv0, -, hz0, -, hsolpre, hbefore, hpost⟩ :=
      base_prefix_is_preCrossing_ring Cg b Kop hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB' hϖ hψ₀ hΘ₀
        hsvc (by linarith) t₁ ⟨hmst, le_rfl⟩ dR hdR
        (hsol hmst)
    have hz0' : T'.pl.zOf 0 0 = rsInit ψ₀ X Θ₀ (w * Θ₀) := by
      rw [hz0]; congr 1; rw [hwdef]; field_simp
    have hpre := preCross_theta_pos ψ₀ X Θ₀ w (min (T'.pl.slow 0 t₁) sv) hψ₀ hψ1 hΘ₀ hw.1
        (le_min (hσ0.le.trans hσ1) hsv0.le) dR heps
      (T'.pl.zOf 0) hz0' hsolpre.1 hsolpre.2 (fun t ht ↦ hbefore t ⟨ht.1.le, ht.2⟩)
    obtain ⟨Rf, _, _, _, _, _, _⟩ :=
      ReducedSystem.flat_preCrossingRun_exists_dressed ψ₀ X Θ₀ w hbox.1 hΘ₀ dR hdR heps hΛb hηR
    obtain ⟨⟨_, hsvf2⟩, -, -, hrf⟩ := hW.realizedBig.crossing ψ₀ X Θ₀ w hbox dR hdR hRB Rf
    set Tp := min (T'.pl.slow 0 t₁) sv with hTp
    have heqpre : EqOn (T'.pl.zOf 0) Rf.x (Icc 0 (min Tp Rf.sv)) := by
      set T2 := min Tp Rf.sv
      have h1 : T2 ≤ Tp := min_le_left _ _
      have h2 : T2 ≤ Rf.sv := min_le_right _ _
      have hc : ContinuousOn (T'.pl.zOf 0) (Icc 0 T2) := hsolpre.1.mono (Icc_subset_Icc le_rfl h1)
      have hc₀ : ContinuousOn Rf.x (Icc 0 T2) := Rf.solves.1.mono (Icc_subset_Icc le_rfl h2)
      obtain ⟨r₁, hr₁⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_closedBall 0
      obtain ⟨r₂, hr₂⟩ := (isCompact_Icc.image_of_continuousOn hc₀).isBounded.subset_closedBall 0
      set M := max (max r₁ r₂) 0
      have hM0 : 0 ≤ M := le_max_right _ _
      have hs₁ : ∀ t ∈ Ioo 0 T2, T'.pl.zOf 0 t ∈ {x : St | ‖x‖ ≤ M} := fun t ht ↦ by
        have := hr₁ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
      have hs₂ : ∀ t ∈ Ioo 0 T2, Rf.x t ∈ {x : St | ‖x‖ ≤ M} := fun t ht ↦ by
        have := hr₂ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
      exact BoussinesqBlowup.Kit.ode_unique_of_eq_left (v := fun t x ↦
          ReducedSystem.dressedRsField ψ₀ dR t (flatControl t) x)
        (s := fun _ ↦ {x : St | ‖x‖ ≤ M})
        (fun t _ ↦ ReducedSystem.flat_preCrossingRun_exists_lip_aux hψ₀ hM0 (heps t).2.1
          (heps t).2.2 (hΛb t))
        hc hc₀ (fun t ht ↦ hsolpre.2 t ⟨ht.1, ht.2.trans_le h1⟩)
        (fun t ht ↦ Rf.solves.2 t ⟨ht.1, ht.2.trans_le h2⟩) hs₁ hs₂ (by rw [hz0', Rf.init])
    have hTpRf : Tp ≤ Rf.sv := by
      by_contra hlt; push Not at hlt
      have hmem : Rf.sv ∈ Icc 0 (min Tp Rf.sv) := ⟨Rf.sv_pos.le, by rw [min_eq_right hlt.le]⟩
      have hcr := Rf.crossing
      have hb := hbefore Rf.sv ⟨Rf.sv_pos.le, hlt⟩
      rw [heqpre hmem] at hb
      exact absurd hcr (ne_of_lt hb)
    have hrpre : ∀ t ∈ Icc 0 Tp, (T'.pl.zOf 0 t).V / (T'.pl.zOf 0 t).Θ ≤ 0.32 := fun t ht ↦ by
      rw [heqpre ⟨ht.1, le_min ht.2 (ht.2.trans hTpRf)⟩]
      exact (hrf t ⟨ht.1, ht.2.trans hTpRf⟩).trans (by norm_num)
    have htailpre : (8 : ℝ) / 5 ≤ Tp → ∀ s ∈ Icc (8 / 5 : ℝ) Tp,
        Real.log (T'.pl.zOf 0 s).Θ ≤ Real.log (T'.pl.zOf 0 (8 / 5)).Θ + 27 / 100 :=
          fun h85 s hs ↦ by
      have hTp1 : Tp ≤ 1.91 := hTpRf.trans (hsvf2.trans (by norm_num))
      exact (preCross_tail ψ₀ X Θ₀ w Tp hψ₀ hψ1 hX01 hΘ₀ hw.1 dR heps hΛb hηR h85 hTp1
          (T'.pl.zOf 0) hz0'
        (hsolpre.1) (hsolpre.2) (fun t ht ↦ hbefore t ⟨ht.1.le, ht.2⟩) (fun t ht ↦
          hΘ₀.trans_le (hpre t ht).1) hrpre s hs).1
    rcases le_or_gt σ sv with hσsv | hσsv
    · have hσTp : σ ≤ Tp := le_min hσ1 hσsv
      refine ⟨by rw [hgu]; exact hΘ₀.trans_le (hpre σ ⟨hσ0.le, hσTp⟩).1, fun h85 ↦ ?_⟩
      rw [hgu, hgrow]
      have := htailpre ((h85u h85).le.trans hσTp) σ ⟨(h85u h85).le, hσTp⟩
      linarith
    · have hsvU : sv ≤ T'.pl.slow 0 t₁ := hσsv.le.trans hσ1
      obtain ⟨hbef, hcross, -, hsv1, hσv, ⟨R, hRx, hRsv⟩, -, hsolpost⟩ := hpost hsvU
      have hlandU : T'.pl.slow 0 t₁ ≤ sv + c.D := hland sv hsv0 hbef hcross
      have hTpsv : Tp = sv := min_eq_right hsvU
      have hmin2 : min (T'.pl.slow 0 t₁) (sv + c.D) = T'.pl.slow 0 t₁ := min_eq_left hlandU
      rw [hmin2] at hsolpost
      set c' := T'.pl.slow 0 t₁
      have hD0 : 0 < c.D := c.pos
      have hc' : c' ∈ Icc sv (sv + c.D) := ⟨hsvU, hlandU⟩
      have hflat1 : flatControl sv = 1 := by
        change flatStep sv = 1; exact ReducedSystem.flatStep_of_one_le sv hsv1
      have htan : 0 < Real.tan ψ₀ := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_gt_three]))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
      obtain ⟨hC0, hC1⟩ := crossC_bounds ψ₀ hψ₀ hψ1
      have hCsv : (T'.pl.zOf 0 sv).C = ψ₀ / Real.tan ψ₀ := by
        have h := hcross; rw [hflat1] at h; unfold BoussinesqBlowup.overTilt at h; rw [mul_one] at h
        have e : (T'.pl.zOf 0 sv).C = T'.pl.childC 0 (T'.pl.ofSlow 0 sv) := by
          simp [Tower.TowerData.zOf, St.C]
        have h2 : T'.pl.childC 0 (T'.pl.ofSlow 0 sv) * Real.tan ψ₀ = ψ₀ :=
          (div_eq_one_iff_eq hψ₀.ne').1 h
        rw [e, eq_div_iff htan.ne']; exact h2
      obtain ⟨⟨hsvR1, _⟩, ⟨hσR1, hσR2⟩, ⟨-, hrvR⟩, hrR⟩ :=
        hW.realizedBig.crossing ψ₀ X Θ₀ w hbox dR hdR hRB R
      rw [hRx, hRsv] at hσR1 hσR2 hrvR hrR
      have hσvpos : 0 < ReducedSystem.dressedCoastSigma ψ₀ dR sv (T'.pl.zOf 0 sv) := by linarith
      have hΦsv : 1.39 ≤ (T'.pl.zOf 0 sv).Φ := crossing_Phi_ge hψ₀ hψ1 hΛb hηR hCsv hσR1
      obtain ⟨Y, _, hyex⟩ :=
        ReducedSystem.flatOverTilt_endState_continuous ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ dR sv (T'.pl.zOf 0 sv)) sv
            dR hdR (T'.pl.zOf 0 sv)
        hψ₀ (by linarith) (by rw [hCsv]; linarith) hσvpos
      obtain ⟨y, hy, -⟩ := hyex c.D hD0
      have hCpost' : ∀ s ∈ Icc sv c', ψ₀ / Real.tan ψ₀ ≤ (T'.pl.zOf 0 s).C := by
        intro s hs
        have e : (T'.pl.zOf 0 s).C = T'.pl.childC 0 (T'.pl.ofSlow 0 s) := by
          simp [Tower.TowerData.zOf, St.C]
        rw [e]
        refine hCpost (T'.pl.ofSlow 0 s) ⟨?_, ?_⟩ ⟨sv, ⟨hsv0.le, by rw [hofs]; exact hs.1⟩, hcross⟩
        · unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right
              (div_nonneg (hsv0.le.trans hs.1) hϖ.le)
        · have := hsof t₁; rw [← this]; exact hofmono _ _ hs.2
      have hfd : ∀ t ∈ Ioo sv c', HasDerivAt (T'.pl.zOf 0)
          (ReducedSystem.flatOverTiltField ψ₀
            (ReducedSystem.dressedCoastSigma ψ₀ dR sv (T'.pl.zOf 0 sv)) c.D sv
            dR t (T'.pl.zOf 0 t)) t := by
        intro t ht
        have h := hsolpost.2 t ht
        rw [← hσv]
        rw [ReducedSystem.flat_bridge ψ₀ σv c.D sv t dR (T'.pl.zOf 0 t) hψ₀
            (by linarith [hCpost' t (Ioo_subset_Icc_self ht)])] at h
        exact h
      have heq :=
        flatOverTilt_unique_upTo ψ₀ (ReducedSystem.dressedCoastSigma ψ₀ dR sv (T'.pl.zOf 0 sv)) c.D
          sv c' dR hdR hψ₀ hψ1 hσvpos.le hD0 hc'
        heps hΛb hηR (T'.pl.zOf 0 sv) (T'.pl.zOf 0) y rfl hy.1 hsolpost.1
          (hy.2.1.mono (Icc_subset_Icc_right hc'.2)) hfd
        (fun t ht ↦ hy.2.2 t ⟨ht.1, lt_of_lt_of_le ht.2 hc'.2⟩) 0.9999 (by norm_num)
        (fun t ht ↦ hC0.trans (hCpost' t (Ioo_subset_Icc_self ht)))
        (fun t ht ↦ by
          have hm :=
            ReducedSystem.flatOverTilt_C_Phi_monotone ψ₀
              (ReducedSystem.dressedCoastSigma ψ₀ dR sv (T'.pl.zOf 0 sv)) c.D
                sv hψ₀ (by linarith) hσvpos.le dR
            heps hΛb hηR (T'.pl.zOf 0 sv) (by rw [hCsv]; linarith) (by rw [hCsv]; exact hC1.le)
              (by linarith) y hy t ⟨ht.1.le, (ht.2.trans_le hc'.2).le⟩
          rw [hCsv] at hm; exact hC0.trans hm.1)
      have hσc' : σ ∈ Icc sv c' := ⟨hσsv.le, hσ1⟩
      have hy' : ReducedSystem.IsFlatOverTiltTrajectory ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ dR R.sv (R.x R.sv)) c.D
          R.sv dR (R.x R.sv) y := by
        rw [hRx, hRsv]; exact hy
      have hΘy : ∀ s ∈ Icc sv (sv + c.D), 0 < (y s).Θ := by
        have :=
          (realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hdR hRB R ⟨hD0, hcD⟩ hy').1
        rw [hRsv] at this; exact this
      refine ⟨by rw [hgu, heq hσc']; exact hΘy σ ⟨hσsv.le, hσ1.trans hlandU⟩, fun _ ↦ ?_⟩
      have hot :=
        (overTilt_tail ψ₀ (ReducedSystem.dressedCoastSigma ψ₀ dR sv (T'.pl.zOf 0 sv)) c.D sv σ
            hψ₀ hψ1 hσvpos.le
        (by have := c.le; simp [Tower.flatScheme] at this; linarith) dR heps hΛb hηR
          (T'.pl.zOf 0 sv)
          hCsv hΦsv (hrvR.trans (by norm_num)) y hy
        ⟨hσsv.le, hσ1.trans hlandU⟩ (fun s hs ↦ hΘy s ⟨hs.1, hs.2.trans (hσ1.trans hlandU)⟩)).1 σ
          ⟨hσsv.le, le_rfl⟩
      rw [hy.1] at hot
      have hpt := htailpre (le_min (by linarith) (by linarith)) sv ⟨by linarith, le_min hsvU le_rfl⟩
      rw [hgu, hgrow, heq hσc']
      linarith
  have hpos : ∀ u ∈ Icc 0 t₁, 0 < T'.pl.growth 1 u := fun u hu ↦ by grind
  refine ⟨fun u hu ↦ ⟨(hpos u hu).le, ?_⟩, ?_⟩
  · have hseed' : (T'.pl.P 1).thetaSeed = (T'.pl.P 1).thetaPark * Real.exp (-Λ₁) := by
      rw [hseed, hPΛ]
    have hms85 : T'.pl.manStart 1 ≤ T'.pl.ofSlow 0 (8 / 5) := by
      unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg (by norm_num) hϖ.le)
    have hgoal := hG hpos (fun u hu h ↦ (hman u hu (hms85.trans_lt h)).2 h) u hu
    rw [hseed']
    calc T'.pl.growth 1 u * ((T'.pl.P 1).thetaPark * Real.exp (-Λ₁))
        = (T'.pl.growth 1 u * Real.exp (-Λ₁)) * (T'.pl.P 1).thetaPark := by ring
      _ ≤ C * (T'.pl.P 1).thetaPark := by
          refine mul_le_mul_of_nonneg_right ?_ hθp
          have := mul_le_mul_of_nonneg_right hgoal (Real.exp_pos (-Λ₁)).le
          rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
  · intro s hs R hR _ u hu
    have htIn : T'.pl.tIn 1 = 0 := by
      unfold Tower.TowerData.tIn; rw [show 1 - 1 = 0 from rfl]; exact hB'.t_zero
    have h := (K0h_growth_eq T' 1 s R hR u (by rw [htIn]; exact hu)).1
    rw [← h]; exact hpos u ⟨hu.1, hu.2.trans hs.2⟩

/-- Amplitude window of the base run: the growth of layer 1 stays nonnegative with
`growth θ_seed ≤ 31 θ_park`, and every recipe with the tower kinematics realising layer 1 has
positive growth. -/
theorem base_ampwin31_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b)
    (hψ₀ : 0 < T'.pl.psi0 1) (hψ100 : T'.pl.psi0 1 ≤ 1 / 100) (hϖ : 0 < T'.pl.varpiS 0)
    (hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1))
    (dR : ReducedSystem.Dressing) (hdR : dR.IsC1) (hRB : dR.InRealizedBigBox)
    (hsol : T'.pl.manStart 1 ≤ t₁ →
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
        T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁))
    (hwin : ∀ u ∈ Icc 0 t₁, u ≤ T'.pl.manStart 1 → 0 < T'.pl.growth 1 u)
    (hW : LandingWindowsW) (hcD : c.D ≤ rbD2) (hPΛ : (T'.pl.P 1).Λ = Λ₁)
    (hΛ : ∀ u ∈ Icc 0 t₁, u ≤ T'.pl.ofSlow 0 (8 / 5) → T'.pl.growth 1 u ≤ Real.exp Λ₁)
    (hΛeq : T'.pl.ofSlow 0 (8 / 5) ≤ t₁ → Real.exp Λ₁ = T'.pl.growth 1 (T'.pl.ofSlow 0 (8 / 5)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (hw : 0 ≤ T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
      T'.pl.growth 1 (T'.pl.manStart 1) ∧
      T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1) ≤ 3 / 2)
    (hland : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.slow 0 t₁ ≤ sv + c.D)
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart 1) t₁,
      (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
        overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
      T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u)
    (hseed : (T'.pl.P 1).thetaSeed = (T'.pl.P 1).thetaPark * Real.exp (-(T'.pl.P 1).Λ))
    (hθp : 0 ≤ (T'.pl.P 1).thetaPark) :
    (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
      31 * (T'.pl.P 1).thetaPark) ∧
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
        T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
        Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) := by
  refine base_ampwin_ring_of_growth_le g Pr Kop hK χ₀ hχ η Cg b T₀ Λ₁ T' c t₁ hrun hB'
    hψ₀ hψ100 hϖ hΘ₀ dR hdR hRB hsol hwin hW hcD hPΛ hsvc hw hland hCpost hseed hθp 31
    fun hpos hlog u hu ↦ ?_
  rcases le_or_gt u (T'.pl.ofSlow 0 (8 / 5)) with h | h
  · exact (hΛ u hu h).trans (by nlinarith [Real.exp_pos Λ₁])
  · have hl := hlog u hu h
    rw [← hΛeq (h.le.trans hu.2), Real.log_exp] at hl
    have : T'.pl.growth 1 u ≤ Real.exp (Λ₁ + 9 / 20) := by
      rw [← Real.log_le_iff_le_exp (hpos u hu)]; exact hl
    refine this.trans ?_
    rw [Real.exp_add]
    have h31 : Real.exp (9 / 20 : ℝ) ≤ 31 := by cega
    nlinarith [Real.exp_pos Λ₁]

/-- The amplitude window of the base run with the looser cap `growth θ_seed ≤ 32 θ_park`. -/
theorem base_ampwin_capAll_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b)
    (hψ₀ : 0 < T'.pl.psi0 1) (hψ100 : T'.pl.psi0 1 ≤ 1 / 100) (hϖ : 0 < T'.pl.varpiS 0)
    (hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1))
    (dR : ReducedSystem.Dressing) (hdR : dR.IsC1) (hRB : dR.InRealizedBigBox)
    (hsol : T'.pl.manStart 1 ≤ t₁ →
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
        T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁))
    (hwin : ∀ u ∈ Icc 0 t₁, u ≤ T'.pl.manStart 1 → 0 < T'.pl.growth 1 u)
    (hW : LandingWindowsW) (hcD : c.D ≤ rbD2) (hPΛ : (T'.pl.P 1).Λ = Λ₁)
    (hΛall : ∀ u ∈ Icc 0 t₁, T'.pl.growth 1 u ≤ Real.exp Λ₁)
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (hw : 0 ≤ T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
      T'.pl.growth 1 (T'.pl.manStart 1) ∧
      T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1) ≤ 3 / 2)
    (hland : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.slow 0 t₁ ≤ sv + c.D)
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart 1) t₁,
      (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
        overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
      T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u)
    (hseed : (T'.pl.P 1).thetaSeed = (T'.pl.P 1).thetaPark * Real.exp (-(T'.pl.P 1).Λ))
    (hθp : 0 ≤ (T'.pl.P 1).thetaPark) :
    (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
      32 * (T'.pl.P 1).thetaPark) ∧
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
        T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
        Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) :=
  base_ampwin_ring_of_growth_le g Pr Kop hK χ₀ hχ η Cg b T₀ Λ₁ T' c t₁ hrun hB'
    hψ₀ hψ100 hϖ hΘ₀ dR hdR hRB hsol hwin hW hcD hPΛ hsvc hw hland hCpost hseed hθp 32
    fun _ _ u hu ↦ (hΛall u hu).trans (by nlinarith [Real.exp_pos Λ₁])

/-- On a base run the growth of layer 1 increases up to slow time `8/5`, and every crossing before
`t₁` happens at slow time at least `1.899`. -/
theorem base_growth_monotone_upTo85 (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (hW : LandingWindowsW)
    (T₀ T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b)
    (hψ₀ : 0 < T'.pl.psi0 1) (hψ100 : T'.pl.psi0 1 ≤ 1 / 100) (hϖ : 0 < T'.pl.varpiS 0)
    (hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1))
    (hw : 0 ≤ T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
      T'.pl.growth 1 (T'.pl.manStart 1) ∧
      T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1) ≤ 3 / 2)
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (dR : ReducedSystem.Dressing) (hdR : dR.IsC1) (hRB : dR.InRealizedBigBox)
    (hsol : T'.pl.manStart 1 ≤ t₁ →
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
        T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁))
    (hfree : MonotoneOn (T'.pl.growth 1) (Icc 0 (min t₁ (T'.pl.manStart 1)))) :
    MonotoneOn (T'.pl.growth 1) (Icc 0 (min t₁ (T'.pl.ofSlow 0 (8 / 5)))) ∧
    (∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1.899 ≤ sv) := by
  have hψ := hψ₀
  have hψ1 := hψ100
  set ψ₀ := T'.pl.psi0 1 with hψ₀def
  set ms := T'.pl.manStart 1 with hmsdef
  have hslow : ∀ t', T'.pl.slow 0 t' = T'.pl.varpiS 0 * (t' - ms) := fun _ ↦ rfl
  have hsof : ∀ t', T'.pl.ofSlow 0 (T'.pl.slow 0 t') = t' := fun t' ↦ by
    change T'.pl.manStart 1 + T'.pl.varpiS 0 * (t' - T'.pl.manStart 1) / T'.pl.varpiS 0 = t'
    field_simp
    ring
  have hofs : ∀ s, T'.pl.slow 0 (T'.pl.ofSlow 0 s) = s := fun s ↦ by
    change T'.pl.varpiS 0 * (T'.pl.manStart 1 + s / T'.pl.varpiS 0 - T'.pl.manStart 1) = s
    field_simp
    ring
  have hof0 : T'.pl.ofSlow 0 0 = ms := by
    change T'.pl.manStart 1 + 0 / T'.pl.varpiS 0 = _; simp [hmsdef]
  have hofmono : StrictMono (T'.pl.ofSlow 0) := fun a b' hab ↦ by
    change T'.pl.manStart 1 + a / T'.pl.varpiS 0 < T'.pl.manStart 1 + b' / T'.pl.varpiS 0
    linarith [div_lt_div_of_pos_right hab hϖ]
  have hslowmono : ∀ a b' : ℝ, a ≤ b' → T'.pl.slow 0 a ≤ T'.pl.slow 0 b' := fun a b' h ↦ by cas
  have hzΘ : ∀ s, (T'.pl.zOf 0 s).Θ = T'.pl.growth 1 (T'.pl.ofSlow 0 s) := fun s ↦ by
    simp [Tower.TowerData.zOf, St.Θ]
  have hGz : ∀ t, T'.pl.growth 1 t = (T'.pl.zOf 0 (T'.pl.slow 0 t)).Θ := fun t ↦ by rw [hzΘ, hsof]
  set Θ₀ := T'.pl.growth 1 ms
  set w := T'.pl.levelScale 0 * T'.pl.whatD 1 ms / Θ₀ with hwdef
  set X := Tower.TowerData.entryXOf 1 with hXdef
  have hX01 : X ∈ Icc (0 : ℝ) 1 := by
    rw [hXdef]; unfold Tower.TowerData.entryXOf; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hbox : IsBoxPoint ψ₀ X Θ₀ w :=
    ⟨⟨hψ, hψ1, hX01, hw, by rw [hXdef, Tower.TowerData.entryXOf_one]; norm_num⟩, hΘ₀⟩
  have heps : ∀ s, |dR.ε₁ s| ≤ 0.0015 ∧ |dR.ε₂ s| ≤ 0.0015 ∧ |dR.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  have hΛb : ∀ s, |dR.Λ s| ≤ 0.00032 := hRB.lam
  have hηb' : ∀ s, |dR.ηadd s| ≤ 0.002 := fun s ↦ (hRB.eta s).trans (by norm_num)
  have hman : ms ≤ t₁ →
      (∀ sv : ℝ, 0 < sv →
        (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt ψ₀ (flatControl s)
          (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
        BoussinesqBlowup.overTilt ψ₀ (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
        T'.pl.ofSlow 0 sv ≤ t₁ → 1.899 ≤ sv) ∧
      MonotoneOn (fun s ↦ (T'.pl.zOf 0 s).Θ) (Icc 0 (min (T'.pl.slow 0 t₁) (8 / 5))) := by
    intro hmst
    obtain ⟨sv, σv, hsv0, -, hz0, -, hsolpre, hbefore, hpost⟩ :=
      base_prefix_is_preCrossing_ring Cg b Kop hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB' hϖ hψ hΘ₀
        hsvc (by linarith) t₁ ⟨hmst, le_rfl⟩ dR hdR
        (hsol hmst)
    have hwΘ : w * Θ₀ = T'.pl.levelScale 0 * T'.pl.whatD 1 ms := by rw [hwdef]; field_simp
    have hz0' : T'.pl.zOf 0 0 = rsInit ψ₀ X Θ₀ (w * Θ₀) := by rw [hz0, hwΘ]
    set Tp := min (T'.pl.slow 0 t₁) sv with hTp
    have hslowt1 : 0 ≤ T'.pl.slow 0 t₁ := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith)
    have hTp0 : 0 ≤ Tp := le_min hslowt1 hsv0.le
    obtain ⟨Rf, _, _, _, _, _, _⟩ :=
      ReducedSystem.flat_preCrossingRun_exists_dressed ψ₀ X Θ₀ w hbox.1 hΘ₀ dR hdR heps hΛb hηb'
    obtain ⟨⟨hsvf1, _⟩, -, -, -⟩ := hW.realizedBig.crossing ψ₀ X Θ₀ w hbox dR hdR hRB Rf
    have heqpre : EqOn (T'.pl.zOf 0) Rf.x (Icc 0 (min Tp Rf.sv)) := by
      set T2 := min Tp Rf.sv
      have h1 : T2 ≤ Tp := min_le_left _ _
      have h2 : T2 ≤ Rf.sv := min_le_right _ _
      have hc : ContinuousOn (T'.pl.zOf 0) (Icc 0 T2) := hsolpre.1.mono (Icc_subset_Icc le_rfl h1)
      have hc₀ : ContinuousOn Rf.x (Icc 0 T2) := Rf.solves.1.mono (Icc_subset_Icc le_rfl h2)
      obtain ⟨r₁, hr₁⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_closedBall 0
      obtain ⟨r₂, hr₂⟩ := (isCompact_Icc.image_of_continuousOn hc₀).isBounded.subset_closedBall 0
      set M := max (max r₁ r₂) 0
      have hM0 : 0 ≤ M := le_max_right _ _
      have hs₁ : ∀ t ∈ Ioo 0 T2, T'.pl.zOf 0 t ∈ {x : St | ‖x‖ ≤ M} := fun t ht ↦ by
        have := hr₁ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
      have hs₂ : ∀ t ∈ Ioo 0 T2, Rf.x t ∈ {x : St | ‖x‖ ≤ M} := fun t ht ↦ by
        have := hr₂ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
      exact BoussinesqBlowup.Kit.ode_unique_of_eq_left (v := fun t x ↦
          ReducedSystem.dressedRsField ψ₀ dR t (flatControl t) x)
        (s := fun _ ↦ {x : St | ‖x‖ ≤ M})
        (fun t _ ↦ ReducedSystem.flat_preCrossingRun_exists_lip_aux hψ hM0 (heps t).2.1
          (heps t).2.2 (hΛb t))
        hc hc₀ (fun t ht ↦ hsolpre.2 t ⟨ht.1, ht.2.trans_le h1⟩)
        (fun t ht ↦ Rf.solves.2 t ⟨ht.1, ht.2.trans_le h2⟩) hs₁ hs₂ (by rw [hz0', Rf.init])
    have hTpRf : Tp ≤ Rf.sv := by
      by_contra hlt; push Not at hlt
      have hmem : Rf.sv ∈ Icc 0 (min Tp Rf.sv) := ⟨Rf.sv_pos.le, by rw [min_eq_right hlt.le]⟩
      have hb := hbefore Rf.sv ⟨Rf.sv_pos.le, hlt⟩
      rw [heqpre hmem] at hb
      exact absurd Rf.crossing (ne_of_lt hb)
    constructor
    · intro sv' hsv' _ hcross' hle'
      by_contra hlt; push Not at hlt
      have hsv't : sv' ≤ T'.pl.slow 0 t₁ := by
        have := hslowmono _ _ hle'; rw [hofs] at this; exact this
      have hzC : (T'.pl.zOf 0 sv').C = T'.pl.childC 0 (T'.pl.ofSlow 0 sv') := by
        simp [Tower.TowerData.zOf, St.C]
      rcases lt_or_ge sv' sv with h1 | h1
      · have hb := hbefore sv' ⟨hsv'.le, lt_min_iff.2 ⟨lt_of_le_of_ne hsv't ?_, h1⟩⟩
        · rw [hzC] at hb; exact absurd hcross' (ne_of_lt hb)
        · intro heq
          have hmem : sv' ∈ Icc 0 (min Tp Rf.sv) :=
            ⟨hsv'.le, le_min (by rw [hTp, ← heq]; exact le_min le_rfl h1.le) (by linarith)⟩
          have hb2 := Rf.before sv' ⟨hsv'.le, by linarith⟩
          rw [← heqpre hmem, hzC] at hb2
          exact absurd hcross' (ne_of_lt hb2)
      · have hsvT : sv ≤ T'.pl.slow 0 t₁ := h1.trans hsv't
        obtain ⟨-, hcross, -⟩ := hpost hsvT
        have hmem : sv ∈ Icc 0 (min Tp Rf.sv) :=
          ⟨hsv0.le, le_min (by rw [hTp, min_eq_right hsvT]) (by linarith)⟩
        have hb2 := Rf.before sv ⟨hsv0.le, by linarith⟩
        have hzCsv : (T'.pl.zOf 0 sv).C = T'.pl.childC 0 (T'.pl.ofSlow 0 sv) := by
          simp [Tower.TowerData.zOf, St.C]
        rw [← heqpre hmem, hzCsv] at hb2
        exact absurd hcross (ne_of_lt hb2)
    · have h85 : min (T'.pl.slow 0 t₁) (8 / 5) ≤ Tp := by
        refine le_min (min_le_left _ _) ?_
        rcases le_or_gt sv (T'.pl.slow 0 t₁) with h | h
        · obtain ⟨_, hcross, -⟩ := hpost h
          have hmem : sv ∈ Icc 0 (min Tp Rf.sv) :=
            ⟨hsv0.le, le_min (by rw [hTp, min_eq_right h])
                (hTpRf.trans' (by rw [hTp, min_eq_right h]))⟩
          have : 1.899 ≤ sv := by
            by_contra hlt; push Not at hlt
            have hb2 := Rf.before sv ⟨hsv0.le, by linarith⟩
            have hzCsv : (T'.pl.zOf 0 sv).C = T'.pl.childC 0 (T'.pl.ofSlow 0 sv) := by
              simp [Tower.TowerData.zOf, St.C]
            rw [← heqpre hmem, hzCsv] at hb2
            exact absurd hcross (ne_of_lt hb2)
          exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans h.le
      have hpre := preCross_theta_pos ψ₀ X Θ₀ w Tp hψ hψ1 hΘ₀ hw.1 hTp0 dR heps (T'.pl.zOf 0) hz0'
          hsolpre.1 hsolpre.2
        (fun t ht ↦ hbefore t ⟨ht.1.le, ht.2⟩)
      obtain ⟨hxc, hxd⟩ := hsolpre
      have hΘc : ContinuousOn (fun s ↦ (T'.pl.zOf 0 s).Θ) (Icc 0 Tp) :=
        (continuous_apply 2).comp_continuousOn hxc
      have hΘd : ∀ t ∈ Ioo (0 : ℝ) Tp,
          HasDerivAt (fun s ↦ (T'.pl.zOf 0 s).Θ)
          ((1 + dR.ε₂ t) * ((T'.pl.zOf 0 t).V / feedDen ψ₀ (T'.pl.zOf 0 t).C)) t :=
        fun t ht ↦ ((hasDerivAt_pi.1 (hxd t ht)) 2).congr_deriv
          (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ dR t (T'.pl.zOf 0 t)).2.2.1
      have hmonoTp : MonotoneOn (fun s ↦ (T'.pl.zOf 0 s).Θ) (Icc 0 Tp) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Tp) hΘc ?_ ?_
        · rw [interior_Icc]; intro t ht; exact (hΘd t ht).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro t ht; rw [(hΘd t ht).deriv]
          refine mul_nonneg (by linarith [neg_abs_le (dR.ε₂ t), (heps t).2.1])
              (div_nonneg (hpre t (Ioo_subset_Icc_self ht)).2 ?_)
          simp only [feedDen]; positivity
      exact hmonoTp.mono (Icc_subset_Icc le_rfl h85)
  constructor
  · intro a ha b' hb hab
    rcases le_or_gt b' ms with hbm | hbm
    · exact hfree ⟨ha.1, le_min (hab.trans (hb.2.trans (min_le_left _ _))) (hab.trans hbm)⟩ ⟨hb.1,
          le_min (hb.2.trans (min_le_left _ _)) hbm⟩ hab
    · have hmst : ms ≤ t₁ := hbm.le.trans (hb.2.trans (min_le_left _ _))
      obtain ⟨-, hmonoM⟩ := hman hmst
      have hb85 : T'.pl.slow 0 b' ∈ Icc 0 (min (T'.pl.slow 0 t₁) (8 / 5)) := by
        refine ⟨by rw [hslow]; exact mul_nonneg hϖ.le (by linarith),
            le_min (hslowmono _ _ (hb.2.trans (min_le_left _ _))) ?_⟩
        have := hslowmono _ _ (hb.2.trans (min_le_right _ _)); rw [hofs] at this; exact this
      rcases le_or_gt a ms with ham | ham
      · have h1 : T'.pl.growth 1 a ≤ T'.pl.growth 1 ms :=
          hfree ⟨ha.1, le_min (ham.trans hmst) ham⟩
            ⟨by rw [hmsdef]; linarith [ha.1, ham], le_min hmst le_rfl⟩ ham
        have h2 : T'.pl.growth 1 ms ≤ T'.pl.growth 1 b' := by
          rw [hGz ms, hGz b']
          have hms0 : T'.pl.slow 0 ms = 0 := by rw [hslow]; ring
          rw [hms0]
          exact hmonoM ⟨le_rfl, le_min (by rw [← hms0]; exact hslowmono _ _ hmst) (by norm_num)⟩
              hb85 hb85.1
        exact h1.trans h2
      · rw [hGz a, hGz b']
        have ha85 : T'.pl.slow 0 a ∈ Icc 0 (min (T'.pl.slow 0 t₁) (8 / 5)) :=
          ⟨by rw [hslow]; exact mul_nonneg hϖ.le (by linarith), (hslowmono _ _ hab).trans hb85.2⟩
        exact hmonoM ha85 hb85 (hslowmono _ _ hab)
  · intro sv hsv hbef hcross hle
    have hmst : ms ≤ t₁ := by grind
    exact (hman hmst).1 sv hsv hbef hcross hle

/-- After landing the base run follows the hold law: the steering angle solves `ψ' = -StrueR 1`, and
the wave vector of layer 1 is vertical with nonzero second component. -/
theorem base_holdLaw_of_run_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (T₀ : TowerData g b.kapC Pr)
    (T : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hpart : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB : T.BaseOKRing Cg b)
    (hreg : T.RunRegular 0 t₁)
    (ht₁ : T.pl.t 1 < t₁) (hdrive : Tower.BaseDrive T₀.pl T.pl t₁) :
    (∀ t' ∈ Icc (T.pl.t 1) t₁, HasDerivWithinAt T.pl.ψ (-(T.StrueR 1 t')) (Icc (T.pl.t 1) t₁) t') ∧
    (∀ t' ∈ Icc (T.pl.t 1) t₁, T.pl.xiN 1 t' 0 = 0 ∧ T.pl.xiN 1 t' 1 ≠ 0) := by
  have hpart' := hpart
  obtain ⟨hagree, _, -, _, hkms, -, -, -, -, -, -, -, _, ⟨-, _, -⟩, -, hman, -, -, -, -⟩ := hpart
  obtain ⟨hms1, hms2⟩ := hrun.tD_gt
  have hT0 : T.pl.t 0 = T₀.pl.t 0 := (hagree.pl.times 0 le_rfl).1
  have ht00 : T₀.pl.t 0 = 0 := by rw [← hT0]; exact hB.t_zero
  have hmst₁ : T.pl.manStart 1 ≤ t₁ := (hms2.trans ht₁).le
  have htk1 : T.pl.t 0 < T.pl.t 1 := by rw [hT0]; exact hms1.trans hms2
  have hin := inner_coord
  have hdiff : ∀ t' ∈ Icc (0 : ℝ) t₁, DifferentiableAt ℝ T.pl.ψ t' :=
    fun t' ht' ↦ ((hdrive.1 t' ht').2.2.1).1
  obtain ⟨ψref, pe, C, SD, hinit, hrefder, hexc, hCψ⟩ := hman hmst₁
  obtain ⟨ψref₀, _, -, hexc₀⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv, hbefore, hcross, -, hpe, hSD⟩ := hexc
  obtain ⟨sv₀, σv₀, hsv₀, hbefore₀, hcross₀, -, -, hSD₀⟩ := hexc₀
  have hD : (0.2 : ℝ) ≤ c.D := c.lo
  have hslow_eq : ∀ t, T.pl.slow 0 t = T.pl.varpiS 0 * (t - T.pl.manStart 1) := fun t ↦ rfl
  have hϖ : 0 < T.pl.varpiS 0 := by
    have h1 : 0 < T.pl.slow 0 (T.pl.t 1) := by rw [hSD₀]; linarith
    rw [hslow_eq] at h1
    rcases mul_pos_iff.1 h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · linarith
  have hψ₀pos : 0 < T.pl.psi0 1 := by
    have h : T.pl.varpiS 0 = T.pl.psi0 1 *
        Real.sqrt (b.kapC * T.pl.Agrad 0 (T.pl.manStart 1)) := rfl
    rw [h] at hϖ
    rcases mul_pos_iff.1 hϖ with ⟨h', -⟩ | ⟨-, h'⟩
    · exact h'
    · exact absurd h' (not_lt.2 (Real.sqrt_nonneg _))
  have hψ₀0 : T.pl.psi0 1 ≠ 0 := hψ₀pos.ne'
  have hψ₀le : T.pl.psi0 1 ≤ 0.01 := by
    have h : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (b.kapC * T.pl.base.A0) ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hB.steer1, hB.units1]
    rw [h, hB.normalisation]
    have hs2 : (1.4142 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1.4142 : ℝ) = Real.sqrt (1.4142 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hcube : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 46 := by
      rw [Real.rpow_neg (by norm_num), ← one_div]
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
      calc (46 : ℝ) = ((46 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (1e5 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have ha : 0.45 / Real.sqrt 2 ≤ 0.32 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 0.32 * (1 / 46) :=
          mul_le_mul ha hcube (by positivity) (by norm_num)
      _ ≤ 0.01 := by norm_num
  have hinv : ∀ t, T.pl.ofSlow 0 (T.pl.slow 0 t) = t := by
    intro t
    have hϖ' := hϖ.ne'
    unfold Tower.TowerData.varpiS at hϖ'
    unfold Tower.TowerData.ofSlow Tower.TowerData.slow Tower.TowerData.varpiS
    rw [mul_div_cancel_left₀ _ hϖ']
    ring
  have hinv' : ∀ s, T.pl.slow 0 (T.pl.ofSlow 0 s) = s := by
    intro s
    rw [hslow_eq]
    unfold Tower.TowerData.ofSlow
    field_simp
    ring
  have hslow_le : ∀ t t', t ≤ t' → T.pl.slow 0 t ≤ T.pl.slow 0 t' := fun t t' h ↦ by
    rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hCagree : ∀ s ∈ Icc 0 (T.pl.slow 0 t₁), C s = T.pl.childC 0 (T.pl.ofSlow 0 s) := by
    intro s hs
    have hlo : T.pl.manStart 1 ≤ T.pl.ofSlow 0 s := by
      unfold Tower.TowerData.ofSlow; have := div_nonneg hs.1 hϖ.le; linarith
    have hhi : T.pl.ofSlow 0 s ≤ t₁ := by
      have h : T.pl.ofSlow 0 s ≤ T.pl.ofSlow 0 (T.pl.slow 0 t₁) := by
        unfold Tower.TowerData.ofSlow
        have := div_le_div_of_nonneg_right hs.2 hϖ.le
        linarith
      rwa [hinv] at h
    have h := (hCψ (T.pl.ofSlow 0 s) ⟨hlo, hhi⟩).1
    rwa [hinv'] at h
  have hsvt₁ : sv₀ ≤ T.pl.slow 0 t₁ := by
    have := hslow_le _ _ ht₁.le
    rw [hSD₀] at this; linarith
  have hsv_eq : sv = sv₀ := by
    rcases lt_trichotomy sv sv₀ with h | h | h
    · exfalso
      have h1 := hbefore₀ sv ⟨hsv.le, h⟩
      have h2 := hcross
      rw [hCagree sv ⟨hsv.le, h.le.trans hsvt₁⟩] at h2
      linarith
    · exact h
    · exfalso
      have h1 := hbefore sv₀ ⟨hsv₀.le, h⟩
      rw [hCagree sv₀ ⟨hsv₀.le, hsvt₁⟩] at h1
      linarith
  have hSD' : SD = T.pl.slow 0 (T.pl.t 1) := by rw [hSD, hsv_eq, hSD₀]
  have hpe_hold : ∀ t ∈ Icc (T.pl.t 1) t₁, pe (T.pl.slow 0 t) =
      Real.arctan (T.pl.psi0 1 / T.pl.childC 0 t) := by
    intro t ht
    have hmt : T.pl.manStart 1 ≤ t := hms2.le.trans ht.1
    have hCt := (hCψ t ⟨hmt, ht.2⟩).1
    have hge : sv + c.D ≤ T.pl.slow 0 t := by rw [← hSD, hSD']; exact hslow_le _ _ ht.1
    have hs0 : 0 ≤ T.pl.slow 0 t := by linarith
    rw [hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (by linarith)]
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [ite_eq_left heq.symm.le, ← heq]
      unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump
      have hu : flatStep ((sv + c.D - sv) / ReducedSystem.u0) = 1 := by
        apply ReducedSystem.flatStep_of_one_le
        rw [le_div_iff₀ (by unfold ReducedSystem.u0; norm_num)]
        unfold ReducedSystem.u0; linarith
      have hu' : flatStep ((sv + c.D - sv - c.D + ReducedSystem.u0) / ReducedSystem.u0) = 1 := by
        apply ReducedSystem.flatStep_of_one_le
        rw [show sv + c.D - sv - c.D + ReducedSystem.u0 = ReducedSystem.u0 by ring,
            div_self (by unfold ReducedSystem.u0; norm_num)]
      rw [← heq] at hCt
      rw [hu, hu', hCt]
      simp only [sub_self, mul_zero, add_zero, zero_add, mul_one]
      field_simp
    · rw [ite_eq_right (not_le.2 hgt)]
      unfold holdControl
      rw [hCt]
      field_simp
  obtain ⟨-, hrefzero⟩ := base_drive_window_ring Cg b Kop hK χ₀ hχ η T₀ T c (1 / 80) t₁ hpart' hB
  have hψe : ∀ t ∈ Icc (T.pl.t 1) t₁, T.pl.ψ t = Real.arctan (T.pl.psi0 1 / T.pl.childC 0 t) := by
    intro t ht
    have hmt : T.pl.manStart 1 ≤ t := hms2.le.trans ht.1
    rw [(hCψ t ⟨hmt, ht.2⟩).2, hrefzero hmst₁ ψref hinit hrefder t ⟨hmt, ht.2⟩,
        zero_add, hpe_hold t ht]
  have htilt : ∀ t ∈ Icc (T.pl.t 1) t₁, Real.tan (T.pl.tauTilt 0 t) =
      -(T.pl.xiN 0 t 0) / T.pl.xiN 0 t 1 := by
    intro t _
    unfold Tower.TowerData.tauTilt Tower.TowerData.zc
    rw [Complex.tan_arg]
    simp
  have htan1 : ∀ t ∈ Icc (T.pl.t 1) t₁, Real.tan (T.pl.tauTilt 0 t) =
      T.pl.psi0 1 / T.pl.childC 0 t := by
    intro t ht
    rw [htilt t ht]
    have hx : T.pl.xiN 0 t = frameE2 (T.pl.ψ t) := by simp [Tower.TowerData.xiN]
    rw [hx]
    simp only [frameE2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero, zero_add,
        neg_neg, zero_ne_one]
    rw [← Real.tan_eq_sin_div_cos, hψe t ht, Real.tan_arctan]
  have hvert : ∀ t ∈ Icc (T.pl.t 1) t₁, T.pl.xiN 1 t 0 = 0 ∧ T.pl.xiN 1 t 1 ≠ 0 := by
    intro t ht
    have hmt : T.pl.manStart 1 ≤ t := hms2.le.trans ht.1
    have htI : t ∈ Icc (0 : ℝ) t₁ := ⟨by linarith [hkms, hT0, ht00], ht.2⟩
    obtain ⟨hdr, -, -, -, -⟩ := hdrive.1 t htI
    obtain ⟨-, -, hfloor, hlevel, -⟩ := hdr
    have hfl : T.pl.psi0 1 / Real.tan (T.pl.psi0 1) ≤ T.pl.childC 0 t := by
      apply hfloor hmt
      refine ⟨sv₀, ⟨hsv₀.le, ?_⟩, hcross₀⟩
      have := hslow_le _ _ ht.1
      rw [hSD₀] at this; linarith
    have htanψ : 0 < Real.tan (T.pl.psi0 1) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀pos (by linarith [Real.pi_gt_three])
    have hCpos : 0 < T.pl.childC 0 t := lt_of_lt_of_le (div_pos hψ₀pos htanψ) hfl
    have hx0 : T.pl.xiN 1 t 0 = 0 :=
      Tower.hold_is_window_law_aux_vertical (T.pl.xiN 1 t) (T.pl.xiN 0 t)
        (T.pl.psi0 1) _ hψ₀0 hlevel
        (by unfold TowerData.childC at hCpos; exact hCpos)
        (by have h := htan1 t ht; unfold TowerData.childC at h; exact h)
        (htilt t ht)
    refine ⟨hx0, fun h1 ↦ ?_⟩
    rw [hin, (frame2D_facts_aux_perp_coord _).1,
        (frame2D_facts_aux_perp_coord _).2, hx0, h1] at hlevel
    simp at hlevel
  have h0t₁ : 0 < t₁ := by linarith [hkms, hT0, ht00, hms2]
  have hξ : ∀ t ∈ Icc (T.pl.t 0) t₁, HasDerivWithinAt (T.pl.xiN 1)
      (-(ContinuousLinearMap.adjoint ((T.nbg 1 t₁).D t) (T.pl.xiN 1 t))) (Icc (T.pl.t 0) t₁) t := by
    have h := chainR_drive_window_aux_xi Kop hK χ₀ hχ η b T₀ 0 (1 / 80) (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev c T t₁ hpart' hreg 1 le_rfl le_rfl
      (by change T.pl.t (1 - 1) <
           t₁; exact h0t₁.trans_le' (le_of_eq (by rw [Nat.sub_self, hT0, ht00])))
    exact h
  have hξ0 : ∀ t ∈ Icc (T.pl.t 0) t₁, HasDerivWithinAt (fun s ↦ T.pl.xiN 1 s 0)
      (-(ContinuousLinearMap.adjoint ((T.nbg 1 t₁).D t) (T.pl.xiN 1 t)) 0)
        (Icc (T.pl.t 0) t₁) t := by
    intro t ht
    exact (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t (hξ t ht)
  have hcoord : ∀ t, (ContinuousLinearMap.adjoint ((T.nbg 1 t₁).D t) (T.pl.xiN 1 t)) 0 =
      inner ℝ ((T.nbg 1 t₁).D t (e 0)) (T.pl.xiN 1 t) := by
    intro t
    have h1 := EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ)
      (ContinuousLinearMap.adjoint ((T.nbg 1 t₁).D t) (T.pl.xiN 1 t))
    simp only [map_one, one_mul] at h1
    rw [← h1, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hshear : ∀ t ∈ Icc (T.pl.t 1) t₁,
      -(ContinuousLinearMap.adjoint ((T.nbg 1 t₁).D t) (T.pl.xiN 1 t)) 0 = 0 →
      ((T.nbg 1 t₁).D t (e 0)) 1 = 0 := by
    intro t ht h
    obtain ⟨hx0, hx1⟩ := hvert t ht
    rw [hcoord, hin, hx0] at h
    have : ((T.nbg 1 t₁).D t (e 0)) 1 * T.pl.xiN 1 t 1 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hx1
  have hStrue : ∀ t ∈ Icc (T.pl.t 1) t₁, ((T.nbg 1 t₁).D t (e 0)) 1 = 0 →
      T.StrueR 1 t = -(deriv T.pl.ψ t) := by
    intro t ht hD1
    obtain ⟨hx0, hx1⟩ := hvert t ht
    have hnb : (T.nbg 1 t₁).D t = fderiv ℝ (T.Vlt 1 t) (T.nodeRel 1 t) := by
      have hl : T.pl.tIn 1 ≤ t := by
        change T.pl.t (1 - 1) ≤ t; rw [Nat.sub_self]; exact htk1.le.trans ht.1
      simp only [Tower.TowerData.nbg, Layer.Background.D, min_eq_left ht.2, max_eq_left hl]
      rw [fderiv_sub_const, fderiv_comp_add_left, add_zero]
    unfold TowerData.StrueR
    rw [ite_eq_right one_ne_zero, ← hnb]
    exact Tower.hold_is_window_law_aux_strue _ _ _ hx0 hx1 hD1
  refine ⟨fun t' ht' ↦ ?_, hvert⟩
  have hI : t' ∈ Icc (T.pl.t 0) t₁ := ⟨(htk1.le.trans ht'.1), ht'.2⟩
  have hsub : Icc (T.pl.t 1) t₁ ⊆ Icc (T.pl.t 0) t₁ := Icc_subset_Icc htk1.le le_rfl
  have hg0 : HasDerivWithinAt (fun s ↦ T.pl.xiN 1 s 0) 0 (Icc (T.pl.t 1) t₁) t' :=
    (hasDerivWithinAt_const t' (Icc (T.pl.t 1) t₁) (0 : ℝ)).congr_of_mem
      (fun s hs ↦ (hvert s hs).1) ht'
  have hg1 : HasDerivWithinAt (fun s ↦ T.pl.xiN 1 s 0)
      (-(ContinuousLinearMap.adjoint ((T.nbg 1 t₁).D t') (T.pl.xiN 1 t')) 0) (Icc (T.pl.t 1) t₁)
        t' := (hξ0 t' hI).mono hsub
  have heq := (uniqueDiffOn_Icc ht₁ t' ht').eq_deriv _ hg0 hg1
  have hD1 := hshear t' ht' heq.symm
  rw [hStrue t' ht' hD1, neg_neg]
  exact (hdiff t' ⟨le_trans (by rw [hT0, ht00]) hI.1, ht'.2⟩).hasDerivAt.hasDerivWithinAt

end EulerBlowup.Ring.Tower
