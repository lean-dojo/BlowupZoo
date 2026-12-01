/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Propagator
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.CovectorRates
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Tower.BaseRun.Family
import CAS.CEGA

/-!
# The prefix of the base run and the records of its child

The prefix of the base stage is a pre-crossing run of the undressed reduced system, and after the
crossing it solves the undressed equation with the over-tilt control
(`base_prefix_is_preCrossing`). Its child, layer 1, satisfies the stage records on a landed base
run (`base_child_records`): recipe, layer bounds, propagator bounds, birth record and growth
bounds. The Jacobian of layer 1 is controlled by `flow_shear_bound`, a flow driven by a rotation
plus a shear along `frameE2 ψ` grows at most by `1 + |∫ Ω|`, and `base_clock_identity` equates the
integrated base vorticity with the change of `⟨frameE2 ψ, ξ_1⟩`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The prefix of a base run is a pre-crossing run of the undressed reduced system, and after the
crossing it solves the undressed equation with the over-tilt control. -/
theorem base_prefix_is_preCrossing {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c βnext t₁)
    (hB' : T'.BaseOK)
    (hϖ : 0 < T'.varpiS 0) (hψ₀ : 0 < T'.psi0 1)
    (hΘ₀ : 0 < T'.growth 1 (T'.manStart 1))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s)) < 1) →
      overTilt (T'.psi0 1) (flatControl sv) (T'.childC 0 (T'.ofSlow 0 sv)) = 1 →
      T'.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (hψ₀' : T'.psi0 1 ≤ 1 / 2)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart 1) t₁)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 1) ReducedSystem.Dressing.trivial (fun s ↦
      T'.ψ (T'.ofSlow 0 s) / T'.psi0 1)
      (T'.zOf 0) 0 (T'.slow 0 U)) :
    ∃ sv σv : ℝ, 0 < sv ∧
      (∀ s ∈ Icc 0 (T'.slow 0 U), T'.ψ (T'.ofSlow 0 s) / T'.psi0 1 =
        ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
          T'.childC 0 (T'.ofSlow 0 s')) s) ∧
      T'.zOf 0 0 = rsInit (T'.psi0 1) (TowerData.entryXOf 1) (T'.growth 1 (T'.manStart 1))
        (T'.levelScale 0 * T'.whatD 1 (T'.manStart 1)) ∧
      (∀ s ∈ Icc 0 (min (T'.slow 0 U) sv), T'.ψ (T'.ofSlow 0 s) / T'.psi0 1 = flatControl s) ∧
      ReducedSystem.SolvesDressedRs (T'.psi0 1) ReducedSystem.Dressing.trivial
        flatControl (T'.zOf 0) 0
        (min (T'.slow 0 U) sv) ∧
      (∀ s ∈ Ico 0 (min (T'.slow 0 U) sv),
        overTilt (T'.psi0 1) (flatControl s) (T'.zOf 0 s).C < 1) ∧
      (sv ≤ T'.slow 0 U →
        (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s)) < 1) ∧
        overTilt (T'.psi0 1) (flatControl sv) (T'.childC 0 (T'.ofSlow 0 sv)) = 1 ∧
        HasDerivWithinAt (fun s ↦
          overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s))) σv (Iic sv) sv ∧
        1 ≤ sv ∧ σv = ReducedSystem.dressedCoastSigma (T'.psi0 1) ReducedSystem.Dressing.trivial sv
          (T'.zOf 0 sv) ∧
        (∃ R : ReducedSystem.DressedPreCrossingRun (T'.psi0 1) (TowerData.entryXOf 1)
            (T'.growth 1 (T'.manStart 1))
            (T'.levelScale 0 * T'.whatD 1 (T'.manStart 1) / T'.growth 1 (T'.manStart 1))
            flatControl ReducedSystem.Dressing.trivial, R.x = T'.zOf 0 ∧ R.sv = sv) ∧
        (∀ s ∈ Ioc sv (min (T'.slow 0 U) (sv + c.D)),
          T'.ψ (T'.ofSlow 0 s) / T'.psi0 1 =
            ReducedSystem.flatOverTiltControl (T'.psi0 1) σv c.D (s - sv) (T'.zOf 0 s).C) ∧
        ReducedSystem.SolvesDressedRs (T'.psi0 1) ReducedSystem.Dressing.trivial
          (fun s ↦ ReducedSystem.flatOverTiltControl (T'.psi0 1) σv c.D (s - sv) (T'.zOf 0 s).C)
            (T'.zOf 0) sv
          (min (T'.slow 0 U) (sv + c.D))) := by
  set d : ReducedSystem.Dressing := ReducedSystem.Dressing.trivial with hd_def
  have hd1 : d.IsC1 := by
    rw [hd_def]; unfold ReducedSystem.Dressing.IsC1 ReducedSystem.Dressing.trivial
    exact ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩
  have hmsU_ : (T'.manStart 1) ≤ U := hU.1
  have hUt : U ≤ t₁ := hU.2
  have hmst : (T'.manStart 1) ≤ t₁ := hmsU_.trans hUt
  have hslow : ∀ t', T'.slow 0 t' = T'.varpiS 0 * (t' - (T'.manStart 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.slow 0 (T'.ofSlow 0 s) = s := fun s ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsof : ∀ t', T'.ofSlow 0 (T'.slow 0 t') = t' := fun t' ↦ by grind
  have hof0 : ∀ s, 0 ≤ s → (T'.manStart 1) ≤ T'.ofSlow 0 s := fun s hs ↦ by
    unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hofmono : Monotone (T'.ofSlow 0) := fun a b hab ↦ by
    unfold TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  have hofU : ∀ s, 0 ≤ s → s ≤ T'.slow 0 U → T'.ofSlow 0 s ∈ Icc (T'.manStart 1) t₁ :=
    fun s hs hsU ↦
    ⟨hof0 s hs, by have := hofmono hsU; rw [hsof] at this; exact this.trans hUt⟩
  have hof00 : T'.ofSlow 0 0 = (T'.manStart 1) := by
    unfold TowerData.ofSlow; rw [zero_div, add_zero]
  have hrun' := hrun
  obtain ⟨-, -, -, _, _, -, -, heq8, -, -, -, -, hman, -⟩ := hrun'
  obtain ⟨-, ψref, pe, C, SD, hψref0, hψref, hexc, hCψ⟩ := hman hmst
  obtain ⟨sv, σv, hpos, hlt, heq1, hslope, hpe, _⟩ := hexc
  have hCC : ∀ s, 0 ≤ s → s ≤ T'.slow 0 U → C s = T'.childC 0 (T'.ofSlow 0 s) := fun s hs hsU ↦ by
    grind
  have hψref_zero : ∀ t' ∈ Icc (T'.manStart 1) t₁, ψref t' = 0 :=
    (base_drive_window T₀ T' c βnext t₁ hrun hB').2 hmst ψref hψref0 hψref
  have hp : ∀ s, 0 ≤ s → s ≤ T'.slow 0 U →
      T'.ψ (T'.ofSlow 0 s) / (T'.psi0 1) =
        ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv C s := by
    grind
  have hzC : ∀ s, (T'.zOf 0 s).C = T'.childC 0 (T'.ofSlow 0 s) := fun s ↦ rfl
  have hinit : T'.zOf 0 0 = rsInit (T'.psi0 1) (TowerData.entryXOf 1) (T'.growth 1 (T'.manStart 1))
      (T'.levelScale 0 * T'.whatD 1 (T'.manStart 1)) := by
    unfold TowerData.zOf rsInit
    rw [hof00, heq8 hmst, sub_self, zero_div,
        mul_comm (TowerData.entryXOf 1) (T'.psi0 1), mul_assoc]
  set m : ℝ := min (T'.slow 0 U) sv
  have hmU : m ≤ T'.slow 0 U := min_le_left _ _
  have hmsv : m ≤ sv := min_le_right _ _
  have hpflat : ∀ s ∈ Icc 0 m, T'.ψ (T'.ofSlow 0 s) / (T'.psi0 1) = flatControl s := by
    intro s hs
    rw [hp s hs.1 (hs.2.trans hmU)]
    unfold ReducedSystem.flatRealizedControl; rw [ite_eq_left (hs.2.trans hmsv)]
  obtain ⟨hzc, hzd⟩ := hsol
  have hsolFlat : ReducedSystem.SolvesDressedRs (T'.psi0 1) d flatControl (T'.zOf 0) 0 m := by
    refine ⟨hzc.mono (Icc_subset_Icc_right hmU), fun s hs ↦ ?_⟩
    have h := hzd s ⟨hs.1, hs.2.trans_le hmU⟩
    have h' : HasDerivAt (T'.zOf 0)
        (ReducedSystem.dressedRsField (T'.psi0 1) d s
          (T'.ψ (T'.ofSlow 0 s) / (T'.psi0 1)) (T'.zOf 0 s)) s := h
    rwa [hpflat s ⟨hs.1.le, hs.2.le⟩] at h'
  have hbeforeM : ∀ s ∈ Ico 0 m, overTilt (T'.psi0 1) (flatControl s) (T'.zOf 0 s).C < 1 := by grind
  have hpreal : ∀ s ∈ Icc 0 (T'.slow 0 U), T'.ψ (T'.ofSlow 0 s) / (T'.psi0 1) =
      ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
        T'.childC 0 (T'.ofSlow 0 s')) s := by
    intro s hs
    rw [hp s hs.1 hs.2]
    unfold ReducedSystem.flatRealizedControl
    rw [hCC s hs.1 hs.2]
  refine ⟨sv, σv, hpos, hpreal, hinit, hpflat, hsolFlat, hbeforeM, fun hsvU ↦ ?_⟩
  have hmeq : m = sv := min_eq_right hsvU
  have hsvt : T'.ofSlow 0 sv ≤ t₁ := (hofU sv hpos.le hsvU).2
  have hbefore : ∀ s ∈ Ico 0 sv,
      overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s)) < 1 := by
    grind
  have hcross : overTilt (T'.psi0 1) (flatControl sv) (T'.childC 0 (T'.ofSlow 0 sv)) = 1 := by grind
  have hagree : ∀ s ∈ Iic sv, overTilt (T'.psi0 1) (flatControl s) (C s) =
      overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s)) := by
    intro s hs
    rcases le_or_gt s 0 with h0 | h0
    · have hfs : flatControl s = 0 := by
        unfold flatControl; exact ReducedSystem.flatStep_of_nonpos s h0
      unfold overTilt; rw [hfs]; simp
    · rw [hCC s h0.le (le_trans hs hsvU)]
  have hslopeRun : HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s))) σv (Iic sv) sv :=
    hslope.congr (fun s hs ↦ (hagree s hs).symm) (hagree sv self_mem_Iic).symm
  have hsv1 : 1 ≤ sv := hsvc sv hpos hbefore hcross hsvt
  set Cf : ℝ → ℝ := fun s ↦ (T'.zOf 0 s).C
  have hCd : ∀ s ∈ Ioo 0 (T'.slow 0 U),
      HasDerivAt Cf ((T'.zOf 0 s).Φ + d.η s (T'.zOf 0 s).C) s := by
    intro s hs
    exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s (hzd s hs)
  have hηc : Continuous (fun q : ℝ × ℝ ↦ d.η q.1 q.2) := by
    unfold ReducedSystem.Dressing.η
    exact ((hd1.2.2.2.1.continuous.comp continuous_fst).mul continuous_snd).add
      (hd1.2.2.2.2.continuous.comp continuous_fst)
  have hgc : ContinuousOn (fun s ↦ (T'.zOf 0 s).Φ + d.η s (T'.zOf 0 s).C)
      (Icc 0 (T'.slow 0 U)) := by
    have hΦ : ContinuousOn (fun s ↦ (T'.zOf 0 s).Φ) (Icc 0 (T'.slow 0 U)) :=
      (continuous_apply 1).comp_continuousOn hzc
    have hC0 : ContinuousOn (fun s ↦ (T'.zOf 0 s).C) (Icc 0 (T'.slow 0 U)) :=
      (continuous_apply 0).comp_continuousOn hzc
    exact hΦ.add (hηc.comp_continuousOn (continuousOn_id.prodMk hC0))
  have hCwithin : HasDerivWithinAt Cf ((T'.zOf 0 sv).Φ + d.η sv (T'.zOf 0 sv).C) (Iic sv) sv := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 sv) ?_ ?_ (Ioo_mem_nhdsLT hpos) ?_
    · exact fun s hs ↦ (hCd s ⟨hs.1, hs.2.trans_le hsvU⟩).differentiableAt.differentiableWithinAt
    · exact (((continuous_apply 0).comp_continuousOn hzc).continuousWithinAt ⟨hpos.le, hsvU⟩).mono
        (fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hsvU⟩)
    · have hcw : ContinuousWithinAt (fun s ↦ (T'.zOf 0 s).Φ + d.η s (T'.zOf 0 s).C) (Ioo 0 sv) sv :=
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
  have hgd : HasDerivAt (fun s ↦ Real.tan ((T'.psi0 1) * flatControl s) / (T'.psi0 1)) 0 sv := by
    have hfs : HasDerivAt flatStep 0 sv := by
      rw [← hH']; exact (ReducedSystem.flatStep_contDiff.differentiable (by simp) sv).hasDerivAt
    have hin : HasDerivAt (fun s ↦ (T'.psi0 1) * flatControl s) 0 sv := by
      unfold flatControl; simpa using hfs.const_mul (T'.psi0 1)
    have hcos : Real.cos ((T'.psi0 1) * flatControl sv) ≠ 0 := by
      unfold flatControl; rw [hH1, mul_one]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],
          by linarith [Real.pi_gt_three]⟩).ne'
    have htan := (Real.hasDerivAt_tan hcos).comp sv hin
    simpa using htan.div_const (T'.psi0 1)
  have hβ' : HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s)))
      (((T'.zOf 0 sv).Φ + d.η sv (T'.zOf 0 sv).C) *
        (Real.tan ((T'.psi0 1) * flatControl sv) / (T'.psi0 1)) +
        Cf sv * 0) (Iic sv) sv := by
    have h := hCwithin.mul hgd.hasDerivWithinAt
    refine h.congr (fun s _ ↦ ?_) ?_
    · change T'.childC 0 (T'.ofSlow 0 s) * Real.tan ((T'.psi0 1) * flatControl s) / (T'.psi0 1) = _
      rw [mul_div_assoc]; rfl
    · change T'.childC 0 (T'.ofSlow 0 sv) * Real.tan ((T'.psi0 1) * flatControl sv) /
          (T'.psi0 1) = _
      rw [mul_div_assoc]; rfl
  have hσ : σv = ReducedSystem.dressedCoastSigma (T'.psi0 1) d sv (T'.zOf 0 sv) := by
    have := (uniqueDiffWithinAt_Iic sv).eq_deriv _ hslopeRun hβ'
    rw [this]; unfold ReducedSystem.dressedCoastSigma flatControl; rw [hH1, mul_one, mul_zero,
        add_zero, mul_div_assoc]
  have hsolSv : ReducedSystem.SolvesDressedRs (T'.psi0 1) d flatControl (T'.zOf 0) 0 sv := by
    rw [← hmeq]; exact hsolFlat
  have hΘne : T'.growth 1 (T'.manStart 1) ≠ 0 := hΘ₀.ne'
  let R : ReducedSystem.DressedPreCrossingRun (T'.psi0 1) (TowerData.entryXOf 1)
       (T'.growth 1 (T'.manStart 1))
      (T'.levelScale 0 * T'.whatD 1 (T'.manStart 1) / T'.growth 1 (T'.manStart 1)) flatControl d :=
    { x := T'.zOf 0, sv := sv, Θ₀_pos := hΘ₀, sv_pos := hpos, solves := hsolSv,
      init := by rw [div_mul_cancel₀ _ hΘne]; exact hinit,
      before := fun s hs ↦ by rw [hzC, ← hCC s hs.1 (hs.2.le.trans hsvU)]; exact hlt s hs,
      crossing := by rw [hzC, ← hCC sv hpos.le hsvU]; exact heq1 }
  set m' : ℝ := min (T'.slow 0 U) (sv + c.D)
  have hpOT : ∀ s ∈ Ioc sv m', T'.ψ (T'.ofSlow 0 s) / (T'.psi0 1) =
      ReducedSystem.flatOverTiltControl (T'.psi0 1) σv c.D (s - sv) (T'.zOf 0 s).C := by
    intro s hs
    have hsU : s ≤ T'.slow 0 U := hs.2.trans (min_le_left _ _)
    rw [hp s (hpos.le.trans hs.1.le) hsU]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (not_le.2 hs.1), ite_eq_left (hs.2.trans (min_le_right _ _)), hzC,
        hCC s (hpos.le.trans hs.1.le) hsU]
  have hsolOT : ReducedSystem.SolvesDressedRs (T'.psi0 1) d
      (fun s ↦ ReducedSystem.flatOverTiltControl (T'.psi0 1) σv c.D (s - sv) (T'.zOf 0 s).C)
        (T'.zOf 0) sv m' := by
    refine ⟨hzc.mono (Icc_subset_Icc hpos.le (min_le_left _ _)), fun s hs ↦ ?_⟩
    have h' : HasDerivAt (T'.zOf 0) (ReducedSystem.dressedRsField (T'.psi0 1) d s
        (T'.ψ (T'.ofSlow 0 s) / (T'.psi0 1)) (T'.zOf 0 s)) s :=
      hzd s ⟨hpos.trans hs.1, hs.2.trans_le (min_le_left _ _)⟩
    rwa [hpOT s ⟨hs.1, hs.2.le⟩] at h'
  exact ⟨hbefore, hcross, hslopeRun, hsv1, hσ, ⟨R, rfl, rfl⟩, hpOT, hsolOT⟩

/-- `frameE2 ψ` is a unit vector. -/
theorem flow_shear_aux_frameE2_sq (ψ : ℝ) : inner ℝ (frameE2 ψ) (frameE2 ψ) = 1 := by
  simp only [frameE2, EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [Fin.sum_univ_two, dotProduct]
  nlinarith [Real.sin_sq_add_cos_sq ψ]

/-- Pythagoras in the frame `frameE2 ψ`, `frameE2 ψ^⊥`. -/
theorem flow_shear_aux_norm_sq (w : R2) (ψ : ℝ) :
    ‖w‖ ^ 2 = inner ℝ (frameE2 ψ) w ^ 2 + inner ℝ (perp (frameE2 ψ)) w ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [frameE2, perp, EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [Fin.sum_univ_two, dotProduct]
  nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (w 0), sq_nonneg (w 1)]

/-- A flow driven by a rotation plus a shear along `frameE2 ψ` grows at most by `1 + |∫ Ω|`. -/
private theorem flow_shear_bound {a b : ℝ} {ψ Ω : ℝ → ℝ} {Φ : ℝ → (R2 →L[ℝ] R2)} (s : ℝ)
    (hs : s ∈ Icc a b) (hψ : ∀ t ∈ Icc a b, DifferentiableAt ℝ ψ t) (hΩ : ContinuousOn Ω (Icc a b))
    (hinit : Φ s = ContinuousLinearMap.id ℝ R2)
    (heqn : ∀ t ∈ Icc a b, HasDerivWithinAt Φ
      (((deriv ψ t) • Jop + (Ω t) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (ψ t)))
        (perp (frameE2 (ψ t)))).comp (Φ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, ‖Φ t‖ ≤ 1 + |∫ τ in s..t, Ω τ| := by
  intro t ht
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set w : ℝ → R2 := fun τ ↦ Φ τ v with hw
  set ev : ℝ → R2 := fun τ ↦ frameE2 (ψ τ) with hev
  set α : ℝ → ℝ := fun τ ↦ inner ℝ (ev τ) (w τ) with hα
  set β : ℝ → ℝ := fun τ ↦ inner ℝ (perp (ev τ)) (w τ) with hβ
  set F : ℝ → ℝ := fun τ ↦ ∫ x in s..τ, Ω x with hF
  have hwd : ∀ τ ∈ Icc a b, HasDerivWithinAt w
      (deriv ψ τ • perp (w τ) + (Ω τ * inner ℝ (ev τ) (w τ)) • perp (ev τ)) (Icc a b) τ := by
    intro τ hτ
    have h := (heqn τ hτ).clm_apply (hasDerivWithinAt_const τ (Icc a b) v)
    refine h.congr_deriv ?_
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, smul_smul]
    rfl
  have hevd : ∀ τ ∈ Icc a b, HasDerivWithinAt ev (deriv ψ τ • perp (ev τ)) (Icc a b) τ := fun τ hτ ↦
    (base_drive_level_aux_frameE2_hasDerivAt (hψ τ hτ).hasDerivAt).hasDerivWithinAt
  have hpev : ∀ τ, perp (ev τ) = Jop (ev τ) :=
    fun τ ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
  have hpevd : ∀ τ ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ perp (ev τ)) (deriv ψ τ • perp (perp (ev τ))) (Icc a b) τ := by
    intro τ hτ
    have h2 : HasDerivWithinAt (fun τ ↦ Jop (ev τ)) (Jop (deriv ψ τ • perp (ev τ))) (Icc a b) τ :=
      (Jop.hasFDerivAt.comp_hasDerivWithinAt τ (hevd τ hτ))
    have hfun : (fun τ ↦ perp (ev τ)) = fun τ ↦ Jop (ev τ) := funext fun τ ↦ hpev τ
    rw [hfun]
    refine h2.congr_deriv ?_
    rw [map_smul, BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]
  have hαd : ∀ τ ∈ Icc a b, HasDerivWithinAt α 0 (Icc a b) τ := by
    intro τ hτ
    have h := (hevd τ hτ).inner ℝ (hwd τ hτ)
    refine h.congr_deriv ?_
    rw [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      inner_perp_left (ev τ) (w τ), frame2D_facts_aux_inner_self_perp]
    ring
  have hβd : ∀ τ ∈ Icc a b, HasDerivWithinAt β (Ω τ * α τ) (Icc a b) τ := by
    intro τ hτ
    have h := (hpevd τ hτ).inner ℝ (hwd τ hτ)
    refine h.congr_deriv ?_
    rw [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      reduced_dressed_prefix_aux_eps23_pp, reduced_dressed_prefix_aux_eps23_pp, hev,
        flow_shear_aux_frameE2_sq,
      inner_perp_left (perp (frameE2 (ψ τ))) (w τ),
        reduced_dressed_prefix_aux_eps23_pp]
    simp only [hα, hev]
    ring
  have hFd : ∀ τ ∈ Icc a b, HasDerivWithinAt F (Ω τ) (Icc a b) τ := by
    intro τ hτ
    have : Fact (τ ∈ Icc a b) := ⟨hτ⟩
    have hint : IntervalIntegrable Ω volume s τ :=
      (hΩ.mono (uIcc_subset_Icc hs hτ)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter Ω (nhdsWithin τ (Icc a b)) volume :=
      hΩ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ
    have hc : ContinuousWithinAt Ω (Icc a b) τ := hΩ τ hτ
    simpa using intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hc
  have hcontα : ContinuousOn α (Icc a b) := fun τ hτ ↦ (hαd τ hτ).continuousWithinAt
  set G : ℝ → ℝ := fun τ ↦ β τ - α τ * F τ
  have hGd : ∀ τ ∈ Icc a b, HasDerivWithinAt G 0 (Icc a b) τ := by
    intro τ hτ
    have h := (hβd τ hτ).sub ((hαd τ hτ).mul (hFd τ hτ))
    refine h.congr_deriv ?_; ring
  have hcontG : ContinuousOn G (Icc a b) := fun τ hτ ↦ (hGd τ hτ).continuousWithinAt
  have hconst : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc a b) →
      (∀ τ ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) τ) →
      ∀ τ ∈ Icc a b, f τ = f a := by
    intro f hfc hfd τ hτ
    exact constant_of_has_deriv_right_zero hfc (fun x hx ↦
      (hfd x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))) τ hτ
  have hαt : α t = α s := by rw [hconst α hcontα hαd t ht, hconst α hcontα hαd s hs]
  have hGt : G t = G s := by rw [hconst G hcontG hGd t ht, hconst G hcontG hGd s hs]
  have hFs : F s = 0 := by simp [hF]
  have hws : w s = v := by simp [hw, hinit]
  have hβt : β t = β s + α s * F t := by grind
  have hv2 : ‖v‖ ^ 2 = α s ^ 2 + β s ^ 2 := by
    have := flow_shear_aux_norm_sq v (ψ s); simp only [hα, hβ, hev, hws]; exact this
  have hw2 : ‖w t‖ ^ 2 = α s ^ 2 + (β s + α s * F t) ^ 2 := by
    have := flow_shear_aux_norm_sq (w t) (ψ t); rw [← hβt, ← hαt];
        simpa only [hα, hβ, hev] using this
  have hαle : |α s| ≤ ‖v‖ := by
    have h := abs_real_inner_le_norm (ev s) v
    have hn : ‖ev s‖ = 1 := by
      rw [hev]; simp only
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          flow_shear_aux_frameE2_sq, Real.sqrt_one]
    rw [hn, one_mul] at h
    change |inner ℝ (ev s) (w s)| ≤ ‖v‖
    rw [hws]; exact h
  have key : ‖w t‖ ≤ ‖v‖ + |α s| * |F t| := by
    set A := |α s| with hA
    set B := |β s| with hB
    set X := |α s| * |F t| with hX
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have hB0 : 0 ≤ B := abs_nonneg _
    have hvn : 0 ≤ ‖v‖ := norm_nonneg v
    have h0 : 0 ≤ ‖v‖ + X := by positivity
    have hv2' : ‖v‖ ^ 2 = A ^ 2 + B ^ 2 := by rw [hv2, hA, hB, sq_abs, sq_abs]
    have hβle : B ≤ ‖v‖ := by
      rw [← Real.sqrt_sq hvn, hv2']; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg A])
    have h3 : |β s + α s * F t| ≤ B + X := by
      rw [hB, hX, ← abs_mul]; exact abs_add_le _ _
    have h4 : (β s + α s * F t) ^ 2 ≤ (B + X) ^ 2 := by
      rw [← sq_abs (β s + α s * F t)]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h1 : ‖w t‖ ^ 2 ≤ (‖v‖ + X) ^ 2 := by
      rw [hw2, ← sq_abs (α s), ← hA]
      nlinarith [h4, hβle, hX0, hB0]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 h1
  calc ‖Φ t v‖ = ‖w t‖ := rfl
    _ ≤ ‖v‖ + |α s| * |F t| := key
    _ ≤ ‖v‖ + ‖v‖ * |F t| := by gcongr
    _ = (1 + |∫ τ in s..t, Ω τ|) * ‖v‖ := by simp only [hF]; ring

/-- On the base stage the integrated base vorticity equals the change of `⟨frameE2 ψ, ξ_1⟩`, the
component of layer 1's wave vector along the base. -/
theorem base_clock_identity {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr)
    (c : ControlMember flatScheme)
    (hκ : 0 < κ) (ht₀ : T₀.t 0 = 0) (hB : T.BaseOK) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80))
    (hψnn : ∀ u ∈ Icc 0 (T.t 1), 0 ≤ T.ψ u ∧ T.ψ u ≤ Real.pi) :
    (∀ u ∈ Icc 0 (T.t 1), 0 ≤ T.Om0 u) ∧
    inner ℝ (frameE2 (T.ψ 0)) (T.xiN 1 0) = 0 ∧
    ∀ s ∈ Icc 0 (T.t 1), ∀ u ∈ Icc 0 (T.t 1),
      ∫ τ in s..u, T.Om0 τ = inner ℝ (frameE2 (T.ψ u)) (T.xiN 1 u) -
        inner ℝ (frameE2 (T.ψ s)) (T.xiN 1 s) := by
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [ht₀] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hpr : IsPartialRun T₀ T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T₀ T 0 c (1 / 80) hrun (by rw [ht₀]) (T.t 1)
      ⟨by rw [ht₀]; exact ht1.le, le_rfl⟩
  have hlevel := base_drive_level T₀ T c (1 / 80) (T.t 1) hpr hB
  obtain ⟨R, hR⟩ : ∃ R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R :=
    hrun.kin 1 le_rfl le_rfl
  have hM : 1 ≤ (T.P 1).M := by
    unfold LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := (T.P 1).β_pos; positivity)
  have hdiff : ∀ s ∈ Icc 0 (T.t 1), DifferentiableAt ℝ T.ψ s := by
    intro s hs
    have hends := hrun.smooth_ends
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, ← ht₀]; exact hends.1
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]; exact hends.2.1
    exact ((hrun.smooth).differentiableOn (by simp) s hs).differentiableAt (Icc_mem_nhds h0 h1)
  have hψc : ContinuousOn T.ψ (Icc 0 (T.t 1)) := hrun.smooth.continuousOn
  have hΩ0 : ∀ u ∈ Icc 0 (T.t 1), 0 ≤ T.Om0 u := by
    intro u hu
    unfold TowerData.Om0
    refine mul_nonneg (by have := T.base.A0_ge; nlinarith)
        (intervalIntegral.integral_nonneg hu.1 fun x hx ↦ ?_)
    obtain ⟨h0, h1⟩ := hψnn x ⟨hx.1, hx.2.trans hu.2⟩
    exact Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have hΩc : ContinuousOn T.Om0 (Icc 0 (T.t 1)) := by
    have hfun : T.Om0 = fun t' ↦ κ * T.base.A0 * ∫ τ in (0 : ℝ)..t', Real.sin (T.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T.ψ τ)) (uIcc 0 (T.t 1)) volume := by
      rw [uIcc_of_le ht1.le]; exact (Real.continuous_sin.comp_continuousOn hψc).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le ht1.le] at hprim
    exact continuousOn_const.mul hprim
  have hUfun : ∀ s ∈ Icc 0 (T.t 1), (T.bg 1 (T.t 1)).U s = fun x ↦ T.uSt s x + T.uL 0 s x := by
    intro s hs; funext x
    change T.Ult 1 (min s (T.t 1)) x = _
    rw [min_eq_left hs.2]; unfold TowerData.Ult; simp
  have hU0all : ∀ s ∈ Icc (T.bg 1 (T.t 1)).tIn (T.bg 1 (T.t 1)).τ, (T.bg 1 (T.t 1)).U s 0 = 0 := by
    intro s hs
    have hs' : s ∈ Icc 0 (T.t 1) := by rw [← htIn]; exact hs
    have hSJ := TowerEstimates.TowerData.siteJets_base T hB (fun _ ↦ 0) rfl s hs'.1
    rw [hUfun s hs']
    change T.uSt s 0 + T.uL 0 s 0 = 0
    rw [hSJ.zeros.2.1, add_zero]
    unfold TowerData.uSt
    rw [TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH 0
        (by simp), map_zero, smul_zero]
  have hUd : ∀ s ∈ Icc 0 (T.t 1), DifferentiableAt ℝ ((T.bg 1 (T.t 1)).U s) 0 := by
    intro s hs
    have hSJ := TowerEstimates.TowerData.siteJets_base T hB (fun _ ↦ 0) rfl s hs.1
    rw [hUfun s hs]
    have h1 : DifferentiableAt ℝ (T.uSt s) 0 := by
      have hev : T.uSt s =ᶠ[nhds 0] ⇑((deriv T.ψ s) • Jop) := by
        filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
        rw [smul_apply, TowerData.uSt,
          TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
      exact (((deriv T.ψ s) • Jop).differentiableAt).congr_of_eventuallyEq hev
    exact h1.add hSJ.diffu
  set ev : ℝ → R2 := fun τ ↦ frameE2 (T.ψ τ) with hev
  set α : ℝ → ℝ := fun τ ↦ inner ℝ (ev τ) (T.xiN 1 τ)
  have hxi : ∀ u ∈ Icc (T.tIn 1) (T.t 1), T.xiN 1 u = Analysis.Poly.linVec (R.Xt u) := by
    intro u hu
    have hX : T.X 1 u = Analysis.Poly.eval (R.Xt u) := by funext x; exact (hR.X_eq u hu x).symm
    conv_rhs => rw [← Analysis.D3_1_jet_eval (T.P 1).M (R.Xt u)]
    rw [Evolution.Tower.historyOf_reads_aux_linVec_jet hM]
    simp [Tower.TowerData.xiN, hX]
  have hξd : ∀ τ ∈ Icc 0 (T.t 1), HasDerivWithinAt (T.xiN 1)
      (-(ContinuousLinearMap.adjoint ((T.bg 1 (T.t 1)).D τ) (T.xiN 1 τ))) (Icc 0 (T.t 1)) τ := by
    intro τ hτ
    have hτ' : τ ∈ Icc (T.tIn 1) (T.t 1) := by rw [htIn]; exact hτ
    have hLv := Analysis.LA6_linVec (T.P 1).M (T.P 1).M hM hM (T.bg 1 (T.t 1)).U
      (Icc (T.bg 1 (T.t 1)).tIn (T.bg 1 (T.t 1)).τ) hU0all R.Xt R.phase.solves τ hτ'
    rw [linField_jacobianAtZero_eq_neg_adjoint (T.bg 1 (T.t 1)) τ (hUd τ hτ)] at hLv
    have h : HasDerivWithinAt (T.xiN 1)
        (-(ContinuousLinearMap.adjoint ((T.bg 1 (T.t 1)).D τ) (T.xiN 1 τ)))
        (Icc (T.bg 1 (T.t 1)).tIn (T.bg 1 (T.t 1)).τ) τ :=
      (hLv.congr (fun u hu ↦ hxi u hu) (hxi τ hτ')).congr_deriv (by rw [hxi τ hτ'])
    have hset : Icc (T.bg 1 (T.t 1)).tIn (T.bg 1 (T.t 1)).τ = Icc 0 (T.t 1) := by
      change Icc (T.tIn 1) (T.t 1) = _; rw [htIn]
    rw [hset] at h; exact h
  have hevd : ∀ τ ∈ Icc 0 (T.t 1), HasDerivWithinAt ev (deriv T.ψ τ • perp (ev τ)) (Icc 0 (T.t 1))
      τ := fun τ hτ ↦
    (base_drive_level_aux_frameE2_hasDerivAt (hdiff τ hτ).hasDerivAt).hasDerivWithinAt
  have hαd : ∀ τ ∈ Icc 0 (T.t 1), HasDerivWithinAt α (T.Om0 τ) (Icc 0 (T.t 1)) τ := by
    intro τ hτ
    have h := (hevd τ hτ).inner ℝ (hξd τ hτ)
    refine h.congr_deriv ?_
    have hD := base_drive_level_aux_D T hB τ (T.t 1) hτ.1 hτ.2
    have hev0 : ev τ = T.xiN 0 τ := by simp only [hev]; unfold TowerData.xiN; rw [ite_eq_left rfl]
    have hL : inner ℝ (perp (T.xiN 1 τ)) (ev τ) = 1 := by
      rw [hev0]; exact hlevel τ (by rw [ht₀]; exact hτ)
    have hpx : inner ℝ (perp (frameE2 (T.ψ τ))) (T.xiN 1 τ) = -1 := by
      have h2 : inner ℝ (perp (ev τ)) (T.xiN 1 τ) = -1 := by
        rw [inner_perp_left, neg_eq_iff_eq_neg,
            neg_neg, real_inner_comm]; exact hL
      simpa only [hev] using h2
    have hq : inner ℝ (frameE2 (T.ψ τ)) (frameE2 (T.ψ τ)) = 1 := flow_shear_aux_frameE2_sq _
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, hD]
    simp only [hev, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, inner_add_left,
        real_inner_smul_left, hpx, hq]
    ring
  have hα0 : α 0 = 0 := by
    have hC := hrun.slope_in
    rw [ht₀] at hC
    have hX0 : TowerData.entryXOf (0 + 1) = 0 := by unfold TowerData.entryXOf; simp
    rw [hX0, zero_mul, neg_zero] at hC
    unfold TowerData.childC at hC
    have hn : ‖T.xiN 0 0‖ = 1 := by
      unfold TowerData.xiN; rw [ite_eq_left rfl];
          exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    have hL := hlevel 0 (by rw [ht₀]; exact ⟨le_rfl, ht1.le⟩)
    rw [hn, inv_one, one_smul, hL, div_one] at hC
    have hev0 : ev 0 = T.xiN 0 0 := by simp only [hev]; unfold TowerData.xiN; rw [ite_eq_left rfl]
    have hψ0 : T.psi0 1 ≠ 0 := by
      unfold TowerData.psi0 LayerParams.psi0; rw [hB.steer1,
          hB.units1, hB.normalisation]; positivity
    change inner ℝ (ev 0) (T.xiN 1 0) = 0
    rw [hev0, real_inner_comm]
    rcases mul_eq_zero.1 hC with h | h
    · exact absurd h hψ0
    · exact h
  have hcontα : ContinuousOn α (Icc 0 (T.t 1)) := fun τ hτ ↦ (hαd τ hτ).continuousWithinAt
  have hFTC : ∀ s ∈ Icc 0 (T.t 1), ∀ u ∈ Icc 0 (T.t 1), s ≤ u → ∫ y in s..u, T.Om0 y =
      α u - α s := by
    intro s hs u hu hsu
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hsu
        (hcontα.mono (Icc_subset_Icc hs.1 hu.2))
      (fun x hx ↦ (hαd x ⟨hs.1.trans hx.1.le, hx.2.le.trans hu.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGT (hx.2.trans_le hu.2))
          (Icc_subset_Icc (hs.1.trans hx.1.le) le_rfl)))
      ((hΩc.mono (by rw [uIcc_of_le hsu]; exact Icc_subset_Icc hs.1 hu.2)).intervalIntegrable)
  refine ⟨hΩ0, hα0, fun s hs u hu ↦ ?_⟩
  rcases le_total s u with h | h
  · exact hFTC s hs u hu h
  · rw [intervalIntegral.integral_symm, hFTC u hu s hs h]; ring

/-- On the base stage the integrated base vorticity is at most `10 / psi0 1 - 1`. -/
private theorem base_child_records_aux_clockInt {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hdrive : BaseDrive T₀ T (T.t 1))
    (hexc : ∀ u ∈ Icc (T.manStart 1) (T.t 1), 0 ≤ T.ψ u ∧ T.ψ u ≤ 1.35 * T.psi0 1) :
    ∀ s ∈ Icc 0 (T.t 1), ∀ u ∈ Icc 0 (T.t 1), |∫ τ in s..u, T.Om0 τ| ≤ 10 / T.psi0 1 - 1 := by
  obtain ⟨hκ, -, -, -, -⟩ := id hb
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hpr : IsPartialRun T₀ T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T₀ T 0 c (1 / 80) hrun (by rw [hB₀.t_zero]) (T.t 1)
      ⟨by rw [hB₀.t_zero]; exact ht1.le, le_rfl⟩
  have hwin := (base_drive_window T₀ T c (1 / 80) (T.t 1) hpr hB).1
  have hκA : κ * T.base.A0 = 1e5 := hB.normalisation
  have hψ' : T.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1, hκA]
  have hψpos : 0 < T.psi0 1 := by rw [hψ']; positivity
  have hψsmall : T.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact base_drive_aux_psi0_small
  have hψnn : ∀ u ∈ Icc 0 (T.t 1), 0 ≤ T.ψ u ∧ T.ψ u ≤ Real.pi := by
    intro u hu
    rcases le_or_gt u (T.manStart 1) with h | h
    · rw [(hwin u ⟨by rw [hB₀.t_zero]; exact hu.1, le_min hu.2 h⟩).1];
          exact ⟨le_rfl, Real.pi_pos.le⟩
    · obtain ⟨h1, h2⟩ := hexc u ⟨h.le, hu.2⟩
      exact ⟨h1, by nlinarith [Real.pi_gt_three]⟩
  obtain ⟨hΩ0, hα0, hint⟩ := base_clock_identity T₀ T c hκ hB₀.t_zero hB hrun hψnn
  have hmono : ∀ s ∈ Icc 0 (T.t 1), ∀ u ∈ Icc 0 (T.t 1), s ≤ u →
      inner ℝ (frameE2 (T.ψ s)) (T.xiN 1 s) ≤ inner ℝ (frameE2 (T.ψ u)) (T.xiN 1 u) := by
    intro s hs u hu hsu
    have h := hint s hs u hu
    have hnn : 0 ≤ ∫ τ in s..u, T.Om0 τ :=
      intervalIntegral.integral_nonneg hsu fun x hx ↦ hΩ0 x ⟨hs.1.trans hx.1, hx.2.trans hu.2⟩
    linarith
  have hαle : ∀ u ∈ Icc 0 (T.t 1), inner ℝ (frameE2 (T.ψ u)) (T.xiN 1 u) ≤ 8 / T.psi0 1 := by
    intro u hu
    have h := abs_real_inner_le_norm (frameE2 (T.ψ u)) (T.xiN 1 u)
    rw [BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, one_mul] at h
    exact ((le_abs_self _).trans h).trans (hdrive.1 u hu).2.2.2.2.2
  have hαge : ∀ u ∈ Icc 0 (T.t 1), 0 ≤ inner ℝ (frameE2 (T.ψ u)) (T.xiN 1 u) := by grind
  intro s hs u hu
  rw [hint s hs u hu, abs_le]
  have h10 : 8 / T.psi0 1 ≤ 10 / T.psi0 1 - 1 := by
    have : 1 ≤ 2 / T.psi0 1 := by rw [le_div_iff₀ hψpos]; linarith
    have h2 : 10 / T.psi0 1 = 8 / T.psi0 1 + 2 / T.psi0 1 := by ring
    linarith
  constructor
  · linarith [hαle s hs, hαge u hu]
  · linarith [hαle u hu, hαge s hs]

/-- The Jacobian of layer 1 grows at most by `1 + |∫ Om0|`. -/
private theorem base_child_records_aux_flow_shear {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hdrive : BaseDrive T₀ T (T.t 1)) :
    ∀ s ∈ Icc 0 (T.t 1), ∀ u ∈ Icc 0 (T.t 1), ‖T.Phi 1 u s‖ ≤ 1 + |∫ τ in s..u, T.Om0 τ| := by
  obtain ⟨hκ, -, -, -, -⟩ := id hb
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  obtain ⟨R, hR⟩ : ∃ R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R :=
    hrun.kin 1 le_rfl le_rfl
  have hdiff : ∀ t ∈ Icc (T.tIn 1) (T.t 1), DifferentiableAt ℝ T.ψ t := fun t ht ↦
    (hdrive.1 t (by rw [htIn] at ht; exact ht)).2.2.1.1
  have hψc : ContinuousOn T.ψ (Icc 0 (T.t 1)) := hrun.smooth.continuousOn
  have ht1 : 0 ≤ T.t 1 := by have h := hrun.tD_gt; rw [hB₀.t_zero] at h; linarith [h.1, h.2]
  have hΩc : ContinuousOn T.Om0 (Icc (T.tIn 1) (T.t 1)) := by
    rw [htIn]
    have hfun : T.Om0 = fun t' ↦ κ * T.base.A0 * ∫ τ in (0 : ℝ)..t', Real.sin (T.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T.ψ τ)) (uIcc 0 (T.t 1)) volume := by
      rw [uIcc_of_le ht1]
      exact (Real.continuous_sin.comp_continuousOn hψc).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le ht1] at hprim
    exact continuousOn_const.mul hprim
  intro s hs u hu
  have hs' : s ∈ Icc (T.tIn 1) (T.t 1) := by rw [htIn]; exact hs
  have hu' : u ∈ Icc (T.tIn 1) (T.t 1) := by rw [htIn]; exact hu
  have key := flow_shear_bound (a := T.tIn 1) (b := T.t 1) (ψ := T.ψ) (Ω := T.Om0)
      (Φ := fun τ ↦ R.Phi τ s) s hs'
    hdiff hΩc (R.flow.init s hs') (fun t ht ↦ by
      have h := R.flow.eqn s hs' t ht
      rw [base_drive_level_aux_D T hB t (T.t 1) (by rw [htIn] at ht; exact ht.1) ht.2] at h
      exact h)
  rw [← hR.Phi_eq s hs' u hu']
  exact key u hu'

/-- The Jacobian of layer 1 has norm at most `10 / psi0 1`. -/
private theorem base_child_records_aux_flow {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hdrive : BaseDrive T₀ T (T.t 1))
    (hexc : ∀ u ∈ Icc (T.manStart 1) (T.t 1), 0 ≤ T.ψ u ∧ T.ψ u ≤ 1.35 * T.psi0 1) :
    ∀ s ∈ Icc 0 (T.t 1), ∀ u ∈ Icc 0 (T.t 1), ‖T.Phi 1 u s‖ ≤ 10 / T.psi0 1 := by
  intro s hs u hu
  have h1 := base_child_records_aux_flow_shear T₀ T hB₀ hb c hrun hB hdrive s hs u hu
  have h2 := base_child_records_aux_clockInt T₀ T hB₀ hb c hrun hB hdrive hexc s hs u hu
  linarith

/-- Layer 1's wave vector stays at most `6.5 / psi0 1` long on the base stage. -/
private theorem base_child_records_aux_stretch_hi {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hexc : ∀ u ∈ Icc (T.manStart 1) (T.t 1), 0 ≤ T.ψ u ∧ T.ψ u ≤ 1.35 * T.psi0 1)
    (hW3 : T.psi0 1 * ‖T.xiN 1 (T.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7) :
    ∀ u ∈ Icc 0 (T.t 1), ‖T.xiN 1 u‖ ≤ 6.5 / T.psi0 1 := by
  obtain ⟨hκ, -, -, -, -⟩ := id hb
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hpr : IsPartialRun T₀ T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T₀ T 0 c (1 / 80) hrun (by rw [hB₀.t_zero]) (T.t 1)
      ⟨by rw [hB₀.t_zero]; exact ht1.le, le_rfl⟩
  have hwin := (base_drive_window T₀ T c (1 / 80) (T.t 1) hpr hB).1
  have hκA : κ * T.base.A0 = 1e5 := hB.normalisation
  have hψ' : T.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1, hκA]
  have hψpos : 0 < T.psi0 1 := by rw [hψ']; positivity
  have hψnn : ∀ u ∈ Icc 0 (T.t 1), 0 ≤ T.ψ u ∧ T.ψ u ≤ Real.pi := by
    intro u hu
    rcases le_or_gt u (T.manStart 1) with h | h
    · rw [(hwin u ⟨by rw [hB₀.t_zero]; exact hu.1, le_min hu.2 h⟩).1];
          exact ⟨le_rfl, Real.pi_pos.le⟩
    · obtain ⟨h1, h2⟩ := hexc u ⟨h.le, hu.2⟩
      have hψsmall : T.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact base_drive_aux_psi0_small
      exact ⟨h1, by nlinarith [Real.pi_gt_three]⟩
  obtain ⟨hΩ0, hα0, hint⟩ := base_clock_identity T₀ T c hκ hB₀.t_zero hB hrun hψnn
  have hlevel := base_drive_level T₀ T c (1 / 80) (T.t 1) hpr hB
  have hmono : ∀ s ∈ Icc 0 (T.t 1), ∀ u ∈ Icc 0 (T.t 1), s ≤ u →
      inner ℝ (frameE2 (T.ψ s)) (T.xiN 1 s) ≤ inner ℝ (frameE2 (T.ψ u)) (T.xiN 1 u) := by
    intro s hs u hu hsu
    have h := hint s hs u hu
    have hnn : 0 ≤ ∫ τ in s..u, T.Om0 τ :=
      intervalIntegral.integral_nonneg hsu fun x hx ↦ hΩ0 x ⟨hs.1.trans hx.1, hx.2.trans hu.2⟩
    linarith
  have hαge : ∀ u ∈ Icc 0 (T.t 1), 0 ≤ inner ℝ (frameE2 (T.ψ u)) (T.xiN 1 u) := by grind
  have hsq : ∀ u ∈ Icc 0 (T.t 1), ‖T.xiN 1 u‖ ^ 2 =
      inner ℝ (frameE2 (T.ψ u)) (T.xiN 1 u) ^ 2 + 1 := by
    intro u hu
    have h := base_drive_aux_norm_sq (T.xiN 1 u) (T.ψ u)
    have he : T.xiN 0 u = frameE2 (T.ψ u) := by unfold TowerData.xiN; rw [ite_eq_left rfl]
    have hL := hlevel u ⟨by rw [hB₀.t_zero]; exact hu.1, hu.2⟩
    rw [he] at hL
    rw [h, hL, real_inner_comm]; ring
  intro u hu
  have ht1m : T.t 1 ∈ Icc 0 (T.t 1) := ⟨ht1.le, le_rfl⟩
  have hαu := hαge u hu
  have hm := hmono u hu (T.t 1) ht1m hu.2
  have h2 : ‖T.xiN 1 u‖ ^ 2 ≤ ‖T.xiN 1 (T.t 1)‖ ^ 2 := by rw [hsq u hu, hsq _ ht1m]; nlinarith
  have hle : ‖T.xiN 1 u‖ ≤ ‖T.xiN 1 (T.t 1)‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have h57 : ‖T.xiN 1 (T.t 1)‖ ≤ 5.7 / T.psi0 1 := by
    rw [le_div_iff₀ hψpos, mul_comm]; exact hW3.2
  calc ‖T.xiN 1 u‖ ≤ ‖T.xiN 1 (T.t 1)‖ := hle
    _ ≤ 5.7 / T.psi0 1 := h57
    _ ≤ 6.5 / T.psi0 1 := div_le_div_of_nonneg_right (by norm_num) hψpos.le

/-- `‖hypRot x‖ ≤ e^|x|`. -/
theorem base_child_records_aux_hypRot_norm (x : ℝ) : ‖hypRot x‖ ≤ Real.exp |x| := by
  unfold hypRot
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, ampGen_opNorm, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
      max_self, mul_one,
    abs_of_pos (Real.cosh_pos x)]
  have h1 : Real.cosh x * ‖ContinuousLinearMap.id ℝ R2‖ ≤ Real.cosh x :=
    mul_le_of_le_one_right (Real.cosh_pos _).le ContinuousLinearMap.norm_id_le
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.2 hx), ← Real.cosh_add_sinh]; linarith
  · rw [abs_of_neg hx, abs_of_neg (Real.sinh_neg_iff.2 hx), ← Real.cosh_sub_sinh]; linarith

/-- On its ramp, the amplitude propagator of layer 1 is at most `e^3`. -/
private theorem base_child_records_aux_ramp {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (hT₀ : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀ =
      baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr)
    (hB : T.BaseOK) (hbase : T.base = T₀.base)
    (hag : RunsAgreeUpTo T₀ T 0 (T₀.manStart 1)) :
    ∀ t' ∈ Icc (T.tIn 1) (T.tIn 1 + (T.base.N0)⁻¹), ‖T.Rhat 1 t' (T.tIn 1)‖ ≤ Real.exp 3 := by
  obtain ⟨hκ, hκ', Lfw, hL, hT⟩ := hT₀
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact hB.t_zero
  have htIn₀ : T₀.tIn 1 = 0 := by change T₀.t 0 = 0; exact hB₀.t_zero
  have hκA : κ * T₀.base.A0 = 1e5 := hB₀.normalisation
  have hN0 : T.base.N0 = Real.sqrt 1e5 := by rw [hbase, hT]; rfl
  have hms : T₀.manStart 1 = Lfw / Real.sqrt 1e5 := by
    rw [hB₀.manStart1, hκA]; rw [hT]; rfl
  have hσpos : 0 < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
  have hRhat₀ : ∀ t s, T₀.Rhat 1 t s = hypRot (Real.sqrt (κ * T₀.base.A0) * (t - s)) := by
    intro t s; rw [hT]; rfl
  intro t' ht'
  rw [htIn, zero_add, hN0] at ht'
  have ht'ms : t' ≤ T₀.manStart 1 := by
    rw [hms]
    have h1 : (Real.sqrt 1e5)⁻¹ ≤ Lfw / Real.sqrt 1e5 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by linarith) hσpos.le
    exact ht'.2.trans h1
  have hag' := (hag.2.2.1 1 le_rfl le_rfl t' ⟨by rw [htIn₀]; exact ht'.1, ht'ms⟩).2 0
    ⟨by rw [htIn₀], by rw [hms]; positivity⟩
  rw [htIn, ← hag'.2, hRhat₀, hκA, sub_zero]
  refine (base_child_records_aux_hypRot_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [abs_of_nonneg (mul_nonneg hσpos.le ht'.1)]
  have : Real.sqrt 1e5 * t' ≤ Real.sqrt 1e5 * (Real.sqrt 1e5)⁻¹ :=
    mul_le_mul_of_nonneg_left ht'.2 hσpos.le
  rw [mul_inv_cancel₀ hσpos.ne'] at this
  linarith

/-- The unit wave vector of a matching recipe is that of layer 1. -/
private theorem base_child_records_aux_xiN {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (τ' : ℝ)
    (R : RecipeKin κ (T.P 1).M (T.bg 1 τ')) (hR : T.IsKinOn 1 τ' R) (hM : 1 ≤ (T.P 1).M) :
    ∀ u ∈ Icc (T.tIn 1) τ', Layer.xiN R.Xt u = T.xiN 1 u := by
  intro u hu
  have hX : T.X 1 u = Analysis.Poly.eval (R.Xt u) := by funext x; exact (hR.X_eq u hu x).symm
  unfold Layer.xiN
  conv_lhs => rw [← Analysis.D3_1_jet_eval (T.P 1).M (R.Xt u)]
  rw [Evolution.Tower.historyOf_reads_aux_linVec_jet hM]
  simp [Tower.TowerData.xiN, hX]

/-- The growth of layer 1 increases on the manoeuvre while `whatD` is positive. -/
private theorem base_child_records_aux_growth_monotone {κ : ℝ} {Pr : Profiles}
    (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hwpos : ∀ u ∈ Ico (T.manStart 1) (T.t 1), 0 < T.whatD 1 u) :
    MonotoneOn (T.growth 1) (Icc (T.manStart 1) (T.t 1)) := by
  obtain ⟨hκ, -, -, -, -⟩ := id hb
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  obtain ⟨R, hR⟩ : ∃ R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R :=
    hrun.kin 1 le_rfl le_rfl
  have hpr : IsPartialRun T₀ T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T₀ T 0 c (1 / 80) hrun (by rw [hB₀.t_zero]) (T.t 1)
      ⟨by rw [hB₀.t_zero]; linarith [hms.1, hms.2], le_rfl⟩
  have hβ1 : (T.P 1).β = 1 / 80 := hrun.beta
  have hM : 1 ≤ (T.P 1).M := by
    unfold LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := (T.P 1).β_pos; positivity)
  have htInmem : T.tIn 1 ∈ Icc (T.tIn 1) (T.t 1) := ⟨le_rfl, by rw [htIn]; linarith [hms.1, hms.2]⟩
  have hY : ∀ τ ∈ Icc (T.tIn 1) (T.t 1), HasDerivWithinAt (fun τ ↦ R.Rhat τ (T.tIn 1) (e 0))
      (((T.bg 1 (T.t 1)).sigma κ • ampGen (aCoef (T.bg 1 (T.t 1)) R.Xt τ) (bCoef R.Xt τ))
        (R.Rhat τ (T.tIn 1) (e 0)))
      (Icc (T.tIn 1) (T.t 1)) τ := by
    intro τ hτ
    have h := (R.prop.eqn (T.tIn 1) htInmem τ hτ).clm_apply (hasDerivWithinAt_const τ _ (e 0 : R2))
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply] at h
    exact h
  have hgrowth_eq : ∀ τ ∈ Icc (T.tIn 1) (T.t 1), T.growth 1 τ = R.Rhat τ (T.tIn 1) (e 0) 0 := by
    intro τ hτ; unfold TowerData.growth; rw [hR.Rhat_eq (T.tIn 1) htInmem τ hτ]
  have hwhat_eq : ∀ τ ∈ Icc (T.tIn 1) (T.t 1), T.whatD 1 τ = R.Rhat τ (T.tIn 1) (e 0) 1 := by
    intro τ hτ; unfold TowerData.whatD; rw [hR.Rhat_eq (T.tIn 1) htInmem τ hτ]
  have hG : ∀ τ ∈ Icc (T.tIn 1) (T.t 1), HasDerivWithinAt (fun τ ↦ R.Rhat τ (T.tIn 1) (e 0) 0)
      ((T.bg 1 (T.t 1)).sigma κ * (aCoef (T.bg 1 (T.t 1)) R.Xt τ * T.whatD 1 τ))
        (Icc (T.tIn 1) (T.t 1)) τ := by
    intro τ hτ
    have h :=
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hY τ hτ))
    refine h.congr_deriv ?_
    change (((T.bg 1 (T.t 1)).sigma κ • ampGen (aCoef (T.bg 1 (T.t 1)) R.Xt τ) (bCoef R.Xt τ))
        (R.Rhat τ (T.tIn 1) (e 0))) 0 = _
    rw [smul_apply, PiLp.smul_apply, smul_eq_mul, (ampGen_opNorm_apply_aux _ _ _).1, hwhat_eq τ hτ]
  have ha : ∀ τ ∈ Icc (T.tIn 1) (T.t 1), 0 ≤ aCoef (T.bg 1 (T.t 1)) R.Xt τ := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := by rw [htIn] at hτ; exact hτ.1
    have hSJ := TowerEstimates.TowerData.siteJets_base T hB (fun _ ↦ 0) rfl τ hτ0
    have hgrad := hSJ.theta
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hgrad
    have hTh : (T.bg 1 (T.t 1)).Th τ = T.θL 0 τ := by
      funext x; change T.Thlt 1 (min τ (T.t 1)) x = _
      rw [min_eq_left hτ.2]; unfold TowerData.Thlt; simp
    have hGeq : (T.bg 1 (T.t 1)).G τ = T.Theta 0 τ • T.xi 0 τ := by
      unfold Background.G; rw [hTh]; exact hgrad
    have hΘ : T.Theta 0 τ = -(T.base.A0 / T.base.N0) := by simp [TowerData.Theta, BaseParams.Theta0]
    have hξ0 : T.xi 0 τ = T.base.N0 • T.xiN 0 τ := by simp [TowerData.xi, TowerData.N]
    have hlev : inner ℝ (perp (T.xiN 1 τ)) (T.xiN 0 τ) = 1 :=
      base_drive_level T₀ T c (1 / 80) (T.t 1) hpr hB τ (by rw [hB₀.t_zero, ← htIn]; exact hτ)
    have hxi := base_child_records_aux_xiN T (T.t 1) R hR hM τ hτ
    unfold aCoef
    rw [hxi, hGeq, hΘ, hξ0, smul_smul, real_inner_smul_right, hlev, mul_one]
    have hN0 : 0 < T.base.N0 := T.base.N0_pos
    have hA0 : 0 ≤ T.base.A0 := zero_le_one.trans T.base.A0_ge
    have hnum : 0 ≤ -(-(T.base.A0 / T.base.N0) * T.base.N0) := by
      rw [neg_mul, neg_neg]; positivity
    exact div_nonneg hnum (mul_nonneg (sq_nonneg _)
        (by unfold Background.Aflat; exact norm_nonneg _))
  have hσ0 : 0 ≤ (T.bg 1 (T.t 1)).sigma κ := Real.sqrt_nonneg _
  have hsub : Icc (T.manStart 1) (T.t 1) ⊆ Icc (T.tIn 1) (T.t 1) :=
    Icc_subset_Icc (by rw [htIn]; exact hms.1.le) le_rfl
  have hcont : ContinuousOn (T.growth 1) (Icc (T.manStart 1) (T.t 1)) := by
    have hc : ContinuousOn (fun τ ↦ R.Rhat τ (T.tIn 1) (e 0) 0) (Icc (T.tIn 1) (T.t 1)) :=
      fun τ hτ ↦
      (hG τ hτ).continuousWithinAt
    exact (hc.mono hsub).congr fun τ hτ ↦ hgrowth_eq τ (hsub hτ)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
    (f' := fun τ ↦ (T.bg 1 (T.t 1)).sigma κ * (aCoef (T.bg 1 (T.t 1)) R.Xt τ * T.whatD 1 τ)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc (T.tIn 1) (T.t 1) := hsub ⟨hx.1.le, hx.2.le⟩
    have hint : Ioo (T.manStart 1) (T.t 1) ⊆ Icc (T.tIn 1) (T.t 1) :=
      fun y hy ↦ hsub ⟨hy.1.le, hy.2.le⟩
    rw [interior_Icc]
    exact ((hG x hx').mono hint).congr (fun y hy ↦ hgrowth_eq y (hint hy)) (hgrowth_eq x hx')
  · intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc (T.tIn 1) (T.t 1) := hsub ⟨hx.1.le, hx.2.le⟩
    exact mul_nonneg hσ0 (mul_nonneg (ha x hx') (hwpos x ⟨hx.1.le, hx.2⟩).le)

/-- `θseed e^Λ = θpark`. -/
theorem base_child_records_aux_thetaPark (p : LayerParams) : p.thetaSeed * Real.exp p.Λ =
    p.thetaPark := by
  have hNpos : 0 < p.N := Real.exp_pos _
  have hden : 0 < (p.m0 : ℝ) + p.β := by have := p.β_pos; positivity
  have hNpow : p.N ^ ((p.m0 : ℝ) + p.β) = Real.exp p.Λ := by
    unfold LayerParams.N; rw [← Real.exp_mul, div_mul_cancel₀ _ hden.ne']
  rw [← hNpow]; unfold LayerParams.thetaSeed LayerParams.thetaPark
  rw [← Real.rpow_add hNpos]; congr 1; ring

/-- The base tilt is at least `0.0057`. -/
theorem base_child_records_aux_psi0_ge :
    (0.0057 : ℝ) ≤ 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hs2 : Real.sqrt 2 ≤ 1.415 := by cega
  have h1 : 0.45 / 1.415 ≤ 0.45 / Real.sqrt 2 := by gcongr
  have h2 : 1 / 46.5 ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by cega
  calc (0.0057 : ℝ) ≤ 0.45 / 1.415 * (1 / 46.5) := by norm_num
    _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)

/-- Layer 1 satisfies the propagator bound `H1m` with a constant at most `2e7`. -/
private theorem base_child_records_aux_H1const {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK) (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (hT₀ : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀ =
      baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr)
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hbase : T.base = T₀.base)
    (hag : RunsAgreeUpTo T₀ T 0 (T₀.manStart 1))
    (hdrive : BaseDrive T₀ T (T.t 1)) (hland : T.whatD 1 (T.t 1) = 0)
    (hwpos : ∀ u ∈ Ico (T.manStart 1) (T.t 1), 0 < T.whatD 1 u) :
    ∃ CR' : ℝ, 0 < CR' ∧ CR' ≤ 2e7 ∧ T.H1m 1 CR' (T.t 1) := by
  obtain ⟨tv, _, _, hhab⟩ := base_hab hW T₀ T hB₀ hψ₀ hb hT₀ c hrun hB hbase hag hdrive hland hwpos
  obtain ⟨hκ, hκ', Lfw, hL, hT⟩ := hT₀
  have ht₀ : T₀.t 0 = 0 := hB₀.t_zero
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  have htIn₀ : T₀.tIn 1 = 0 := by change T₀.t 0 = 0; exact ht₀
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [ht₀] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hmsEq : T₀.manStart 1 = T.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hκA : κ * T.base.A0 = 1e5 := hB.normalisation
  have hA0pos : 0 < T.base.A0 := lt_of_lt_of_le one_pos T.base.A0_ge
  obtain ⟨hψ₀', -, -, -, _, -⟩ := base_drive_aux_scalars T hB
  have hψpos : 0 < T.psi0 1 := by rw [hψ₀']; positivity
  have hψge : (0.0057 : ℝ) ≤ T.psi0 1 := by rw [hψ₀']; exact base_child_records_aux_psi0_ge
  have hψsmall : T.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact base_drive_aux_psi0_small
  set σ₀ := Real.sqrt (κ * T.base.A0) with hσ₀
  have hσ : σ₀ = Real.sqrt 1e5 := by rw [hσ₀, hκA]
  have hσpos : 0 < σ₀ := by rw [hσ]; positivity
  have hL1 : T.base.firstFreeLength = Lfw := by rw [hbase, hT]; rfl
  have hmsval : T.manStart 1 = Lfw / σ₀ := by rw [hB.manStart1, hL1]
  set s' := 2 / σ₀ with hs'
  have hs'pos : 0 < s' := by positivity
  have hs'ms : s' ≤ T.manStart 1 := by
    rw [hmsval, hs']; exact div_le_div_of_nonneg_right hL hσpos.le
  have hRfree : ∀ u ∈ Icc 0 (T.manStart 1), ∀ s ∈ Icc 0 (T.manStart 1), T.Rhat 1 u s =
      hypRot (σ₀ * (u - s)) := by
    intro u hu s hs
    have h :=
      ((hag.2.2.1 1 le_rfl le_rfl u ⟨by rw [htIn₀]; exact hu.1, by rw [hmsEq]; exact hu.2⟩).2 s
      ⟨by rw [htIn₀]; exact hs.1, by rw [hmsEq]; exact hs.2⟩).2
    rw [← h, hT, hσ₀, hbase, hT]; rfl
  have hGfree : ∀ u ∈ Icc 0 (T.manStart 1), T.growth 1 u = Real.cosh (σ₀ * u) :=
    fun u hu ↦ (hB.free_growth u hu).1
  have hRfree_norm : ∀ u ∈ Icc 0 (T.manStart 1), ∀ s ∈ Icc 0 u, u - s ≤ s' →
      ‖T.Rhat 1 u s‖ ≤ Real.exp 2 := by
    intro u hu s hs hus
    rw [hRfree u hu s ⟨hs.1, hs.2.trans hu.2⟩]
    refine (base_child_records_aux_hypRot_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [abs_of_nonneg (mul_nonneg hσpos.le (by linarith [hs.2]))]
    calc σ₀ * (u - s) ≤ σ₀ * s' := mul_le_mul_of_nonneg_left hus hσpos.le
      _ = 2 := by rw [hs']; field_simp
  have hGmono : ∀ s ∈ Icc 0 (T.manStart 1), ∀ u ∈ Icc s (T.manStart 1), T.growth 1 s ≤
      T.growth 1 u := by
    intro s hs u hu
    rw [hGfree s hs, hGfree u ⟨hs.1.trans hu.1, hu.2⟩, Real.cosh_le_cosh,
        abs_of_nonneg (mul_nonneg hσpos.le hs.1),
      abs_of_nonneg (mul_nonneg hσpos.le (hs.1.trans hu.1))]
    exact mul_le_mul_of_nonneg_left hu.1 hσpos.le
  obtain ⟨R, hK⟩ := hrun.kin 1 le_rfl le_rfl
  obtain ⟨hab, hsel⟩ := hhab R hK
  have hBtIn : (T.bg 1 (T.t 1)).tIn = 0 := htIn
  have hBτ : (T.bg 1 (T.t 1)).τ = T.t 1 := rfl
  have hBσ : (T.bg 1 (T.t 1)).sigma κ = σ₀ := by
    unfold Background.sigma Background.Aflat
    rw [hBtIn, (base_reduced_aux_site T hB 0 (T.t 1) le_rfl ht1.le).2.2.1, norm_neg, norm_smul,
      Real.norm_of_nonneg hA0pos.le,
        BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2,
        mul_one]
  have hRhat : ∀ s ∈ Icc 0 (T.t 1), ∀ u ∈ Icc 0 (T.t 1), R.Rhat u s = T.Rhat 1 u s :=
    fun s hs u hu ↦
    hK.Rhat_eq s (by rw [htIn]; exact hs) u (by rw [htIn]; exact hu)
  have hgrowth : ∀ u ∈ Icc 0 (T.t 1), R.growth u = T.growth 1 u := by
    intro u hu
    unfold RecipeKin.growth TowerData.growth
    rw [hBtIn, htIn]; rw [hRhat 0 ⟨le_rfl, ht1.le⟩ u hu]
  have h44 : ∀ s ∈ Icc s' (T.t 1), ∀ u ∈ Icc s (T.t 1),
      ‖T.Rhat 1 u s‖ * T.growth 1 s ≤ 30 / T.psi0 1 ^ 2 * T.growth 1 u ∧ 0 < T.growth 1 u := by
    intro s hs u hu
    have hs0 : 0 ≤ s := hs'pos.le.trans hs.1
    have h := Layer.propagator_growth_le R (T.psi0 1) _ tv (T.t 1) (T.t 1) hab hsel s u
        (by rw [hBtIn, hBσ, zero_add]; exact hs.1) hu.1
      (by rw [hBτ]; exact hu.2)
    rw [hRhat s ⟨hs0, hs.2⟩ u ⟨hs0.trans hu.1, hu.2⟩, hgrowth s ⟨hs0, hs.2⟩,
        hgrowth u ⟨hs0.trans hu.1, hu.2⟩] at h
    exact ⟨h.1, h.2.2⟩
  obtain ⟨-, -, hcc⟩ := hrun.kin_cont 1 le_rfl le_rfl
  have hcoc : ∀ s ∈ Icc 0 (T.t 1), ∀ τ ∈ Icc 0 (T.t 1), ∀ u ∈ Icc 0 (T.t 1),
      T.Rhat 1 u s = (T.Rhat 1 u τ).comp (T.Rhat 1 τ s) := by
    intro s hs τ hτ u hu
    have hI : ∀ x ∈ Icc 0 (T.t 1), x ∈ Icc (T.tIn 1) (T.t (0 + 1)) := fun x hx ↦ by
      rw [htIn]; exact hx
    have e1 := (hcc s (hI s hs) u (hI u hu)).2.2.2
    have e2 := (hcc τ (hI τ hτ) u (hI u hu)).2.2.2
    have e3 := (hcc s (hI s hs) τ (hI τ hτ)).2.2.2
    have hunit := (hcc τ (hI τ hτ) τ (hI τ hτ)).2.2.1
    rw [e1, e2, e3]
    simp only [← ContinuousLinearMap.mul_def]
    rw [mul_assoc, ← mul_assoc (Ring.inverse _) (T.Rhat 1 τ (T.tIn 1)),
        Ring.inverse_mul_cancel _ hunit, one_mul]
  have he2 : Real.exp 2 ≤ 7.4 := by cega
  have he2' : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.2 (by norm_num)
  have hK0 : (1 : ℝ) ≤ 30 / T.psi0 1 ^ 2 := by cega
  refine ⟨Real.exp 2 * (30 / T.psi0 1 ^ 2), by positivity, ?_, ?_⟩
  · have h1 : 30 / T.psi0 1 ^ 2 ≤ 30 / 0.0057 ^ 2 := by cega
    calc Real.exp 2 * (30 / T.psi0 1 ^ 2) ≤ 7.4 * (30 / 0.0057 ^ 2) :=
          mul_le_mul he2 h1 (by positivity) (by norm_num)
      _ ≤ 2e7 := by norm_num
  · intro s hs u hu
    rw [htIn] at hs
    have hu0 : 0 ≤ u := hs.1.trans hu.1
    rcases le_or_gt s' s with h1 | h1
    · obtain ⟨h, hGu⟩ := h44 s ⟨h1, hs.2⟩ u hu
      calc ‖T.Rhat 1 u s‖ * T.growth 1 s ≤ 30 / T.psi0 1 ^ 2 * T.growth 1 u := h
        _ ≤ Real.exp 2 * (30 / T.psi0 1 ^ 2) * T.growth 1 u := by
          rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) he2'
    · rcases le_or_gt u s' with h2 | h2
      · have hums : u ≤ T.manStart 1 := h2.trans hs'ms
        have hR := hRfree_norm u ⟨hu0, hums⟩ s ⟨hs.1, hu.1⟩ (by linarith [hs.1])
        have hG := hGmono s ⟨hs.1, hu.1.trans hums⟩ u ⟨hu.1, hums⟩
        have hGs : 0 < T.growth 1 s := by
          rw [hGfree s ⟨hs.1, hu.1.trans hums⟩]; exact Real.cosh_pos _
        have hGu : 0 < T.growth 1 u := by rw [hGfree u ⟨hu0, hums⟩]; exact Real.cosh_pos _
        calc ‖T.Rhat 1 u s‖ * T.growth 1 s ≤
              Real.exp 2 * T.growth 1 u := mul_le_mul hR hG hGs.le (by positivity)
          _ ≤ Real.exp 2 * (30 / T.psi0 1 ^ 2) * T.growth 1 u := by
            rw [mul_assoc]; gcongr; exact le_mul_of_one_le_left hGu.le hK0
      · have hs'I : s' ∈ Icc 0 (T.t 1) := ⟨hs'pos.le, h2.le.trans hu.2⟩
        rw [hcoc s ⟨hs.1, hs.2⟩ s' hs'I u ⟨hu0, hu.2⟩]
        obtain ⟨h44', _⟩ := h44 s' ⟨le_rfl, hs'I.2⟩ u ⟨h2.le, hu.2⟩
        have hR := hRfree_norm s' ⟨hs'pos.le, hs'ms⟩ s ⟨hs.1, h1.le⟩ (by linarith [hs.1])
        have hG := hGmono s ⟨hs.1, h1.le.trans hs'ms⟩ s' ⟨h1.le, hs'ms⟩
        have hGs : 0 ≤ T.growth 1 s := by
          rw [hGfree s ⟨hs.1, h1.le.trans hs'ms⟩]; exact (Real.cosh_pos _).le
        calc ‖(T.Rhat 1 u s').comp (T.Rhat 1 s' s)‖ * T.growth 1 s
            ≤ ‖T.Rhat 1 u s'‖ * ‖T.Rhat 1 s' s‖ * T.growth 1 s :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hGs
          _ ≤ ‖T.Rhat 1 u s'‖ * Real.exp 2 * T.growth 1 s' := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hR hG hGs (by positivity)) (norm_nonneg _)
          _ = Real.exp 2 * (‖T.Rhat 1 u s'‖ * T.growth 1 s') := by ring
          _ ≤ Real.exp 2 * (30 / T.psi0 1 ^ 2 * T.growth 1 u) :=
            mul_le_mul_of_nonneg_left h44' (by positivity)
          _ = Real.exp 2 * (30 / T.psi0 1 ^ 2) * T.growth 1 u := by ring

/-- The stage records of layer 1 on a landed base run: recipe, layer bounds, propagator bounds,
birth record, growth bounds, a stirrer speed at most `1` and a base vorticity at most
`3.3 sqrt (κ A0)`. -/
theorem base_child_records {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK) (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (hT₀ : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀ =
      baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr)
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hbase : T.base = T₀.base)
    (hag : RunsAgreeUpTo T₀ T 0 (T₀.manStart 1))
    (hdrive : BaseDrive T₀ T (T.t 1)) (hland : T.whatD 1 (T.t 1) = 0)
    (hwpos : ∀ u ∈ Ico (T.manStart 1) (T.t 1), 0 < T.whatD 1 u)
    (hexc : ∀ u ∈ Icc (T.manStart 1) (T.t 1), 0 ≤ T.ψ u ∧ T.ψ u ≤ 1.35 * T.psi0 1)
    (hW3 : T.psi0 1 * ‖T.xiN 1 (T.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7) :
    (T.P 1).Λ = Real.log (T.growth 1 (T.t 1)) ∧
    (∃ CR' : ℝ, 0 < CR' ∧ CR' ≤ 2e7 ∧ T.H1m 1 CR' (T.t 1)) ∧
    T.H2m 1 (T.t 1) ∧ T.IntervalL 1 0 (T.t 1) ∧
    (∃ tv : ℝ, (T.tIn 1 < tv ∧ tv < T.t 1) ∧
      (∀ t' ∈ Icc (T.tIn 1) (T.tIn 1 + (T.base.N0)⁻¹), ‖T.Rhat 1 t' (T.tIn 1)‖ ≤ Real.exp 3) ∧
      (MonotoneOn (T.growth 1) (Icc tv (T.t 1)) ∧ (∀ t' ∈ Ico tv (T.t 1), 0 < T.whatD 1 t') ∧
        T.whatD 1 (T.t 1) = 0) ∧
      ∀ u ∈ Icc (T.tIn 1) (T.t 1), 0 ≤ T.growth 1 u ∧ T.growth 1 u * (T.P 1).thetaSeed ≤
        2 * (T.P 1).thetaPark) ∧
    (∀ u ∈ Icc 0 (T.t 1), |deriv T.ψ u| ≤ 1) ∧
    (∀ u ∈ Icc 0 (T.t 1), |T.Om0 u| ≤ 3.3 * Real.sqrt (κ * T.base.A0)) := by
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  have hκA : κ * T.base.A0 = 1e5 := hB.normalisation
  have hψ' : T.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1, hκA]
  have hψpos : 0 < T.psi0 1 := by rw [hψ']; positivity
  have hflow := base_child_records_aux_flow T₀ T hB₀ hb c hrun hB hdrive hexc
  have hH1 := base_child_records_aux_H1const hW T₀ T hB₀ hψ₀ hb hT₀ c hrun hB hbase hag
      hdrive hland hwpos
  have hstretch := base_child_records_aux_stretch_hi T₀ T hB₀ hb c hrun hB hexc hW3
  have hburn := base_child_records_aux_ramp T₀ T hB₀ hT₀ hB hbase hag
  have hmono := base_child_records_aux_growth_monotone T₀ T hB₀ hb c hrun hB hwpos
  have hWpos := hwpos
  have hrate : ∀ u ∈ Icc 0 (T.t 1), |deriv T.ψ u| ≤ 1 := fun u hu ↦ (hdrive.1 u hu).2.2.1.2
  have hΩ : ∀ u ∈ Icc 0 (T.t 1), |T.Om0 u| ≤ 3.3 * Real.sqrt (κ * T.base.A0) := fun u hu ↦ by
    have h := (hdrive.1 u hu).2.2.2.1; rw [show (3.3 : ℝ) = 33 / 10 by norm_num]; exact h
  have hlow : ∀ u ∈ Icc 0 (T.t 1), (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.xiN 1 u‖ :=
    fun u hu ↦ (hdrive.1 u hu).2.2.2.2.1
  have hN1 : T.N 1 = (T.P 1).N := by unfold TowerData.N; rw [ite_eq_right one_ne_zero]
  have hNpos : 0 < T.N 1 := by rw [hN1]; exact Real.exp_pos _
  have hγ : (T.P 1).gammaStar = 10 / T.psi0 1 := rfl
  have hxi : ∀ u, ‖T.xi 1 u‖ = T.N 1 * ‖T.xiN 1 u‖ := fun u ↦ by
    unfold TowerData.xi; rw [norm_smul, Real.norm_of_nonneg hNpos.le]
  have hGfree : ∀ u ∈ Icc 0 (T.manStart 1), T.growth 1 u =
      Real.cosh (Real.sqrt (κ * T.base.A0) * u) := fun u hu ↦
    (hB.free_growth u hu).1
  have hGms_pos : 0 < T.growth 1 (T.manStart 1) := by
    rw [hGfree _ ⟨hms.1.le, le_rfl⟩]; exact Real.cosh_pos _
  have hGle : ∀ u ∈ Icc 0 (T.t 1), 0 < T.growth 1 u ∧ T.growth 1 u ≤ T.growth 1 (T.t 1) := by
    intro u hu
    rcases le_or_gt u (T.manStart 1) with h | h
    · have hσ : 0 ≤ Real.sqrt (κ * T.base.A0) := Real.sqrt_nonneg _
      have hmon : T.growth 1 u ≤ T.growth 1 (T.manStart 1) := by
        rw [hGfree u ⟨hu.1, h⟩, hGfree _ ⟨hms.1.le, le_rfl⟩, Real.cosh_le_cosh,
            abs_of_nonneg (mul_nonneg hσ hu.1),
          abs_of_nonneg (mul_nonneg hσ hms.1.le)]
        exact mul_le_mul_of_nonneg_left h hσ
      have h2 : T.growth 1 (T.manStart 1) ≤ T.growth 1 (T.t 1) :=
        hmono ⟨le_rfl, hms.2.le⟩ ⟨hms.2.le, le_rfl⟩ hms.2.le
      exact ⟨by rw [hGfree u ⟨hu.1, h⟩]; exact Real.cosh_pos _, hmon.trans h2⟩
    · have h1 : T.growth 1 (T.manStart 1) ≤
          T.growth 1 u := hmono ⟨le_rfl, hms.2.le⟩ ⟨h.le, hu.2⟩ h.le
      have h2 : T.growth 1 u ≤ T.growth 1 (T.t 1) := hmono ⟨h.le, hu.2⟩ ⟨hms.2.le, le_rfl⟩ hu.2
      exact ⟨hGms_pos.trans_le h1, h2⟩
  have hexpΛ : Real.exp (T.P 1).Λ = T.growth 1 (T.t 1) := by
    rw [hrun.lam, Real.exp_log (hGle _ ⟨by linarith [hms.1, hms.2], le_rfl⟩).1]
  have hpark : 0 < (T.P 1).thetaPark := by
    unfold LayerParams.thetaPark; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hseed : 0 < (T.P 1).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  refine ⟨hrun.lam, hH1, ⟨?_, ?_⟩, ?_,
      ⟨T.manStart 1, ⟨by rw [htIn]; exact hms.1, hms.2⟩, hburn,
        ⟨hmono, hWpos, hland⟩, ?_⟩, hrate, hΩ⟩
  · intro s hs u hu; rw [htIn] at hs hu; exact hflow s hs u hu
  · intro u hu; rw [htIn] at hu
    rw [hxi]
    refine ⟨?_, ?_⟩
    · have := hlow u hu; nlinarith
    · have := hstretch u hu
      calc T.N 1 * ‖T.xiN 1 u‖ ≤ T.N 1 * (6.5 / T.psi0 1) := mul_le_mul_of_nonneg_left this hNpos.le
        _ = 6.5 * T.N 1 / T.psi0 1 := by ring
  · exact
      { A_window := fun u hu htu ↦ by
          have hut : u = T.t 1 := le_antisymm hu.2 htu
          subst hut
          have hA : T.Aflat 1 = T.Agrad 1 (T.t 1) := rfl
          have hA0 : 0 ≤ T.Aflat 1 := by rw [hA]; unfold TowerData.Agrad; positivity
          rw [← hA]; constructor <;> linarith
        Omega_le := fun u hu htu ↦ by
          have hut : u = T.t 1 := le_antisymm hu.2 htu
          subst hut
          have hΩ1 : T.Omega 1 (T.t 1) = 0 := by
            unfold TowerData.Omega; rw [ite_eq_right one_ne_zero, hland]; simp
          rw [hΩ1, abs_zero]; unfold TowerData.sigmaFlat; positivity
        stretch := fun u hu ↦ by
          rw [hxi, hγ, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ hNpos.le
          have h8 := (hdrive.1 u hu).2.2.2.2.2
          have : 8 / T.psi0 1 ≤ 10 / T.psi0 1 := div_le_div_of_nonneg_right (by norm_num) hψpos.le
          exact h8.trans this
        deform := fun u hu v hv ↦ by rw [hγ]; exact hflow u hu v hv }
  · intro u hu; rw [htIn] at hu
    obtain ⟨hg0, hgle⟩ := hGle u hu
    refine ⟨hg0.le, ?_⟩
    calc T.growth 1 u * (T.P 1).thetaSeed ≤ T.growth 1 (T.t 1) * (T.P 1).thetaSeed :=
          mul_le_mul_of_nonneg_right hgle hseed.le
      _ = (T.P 1).thetaPark := by rw [← hexpΛ, mul_comm]; exact base_child_records_aux_thetaPark _
      _ ≤ 2 * (T.P 1).thetaPark := by linarith

end Tower
end BoussinesqBlowup
