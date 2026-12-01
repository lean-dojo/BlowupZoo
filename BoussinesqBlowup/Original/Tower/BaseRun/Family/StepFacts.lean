/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.StageStep.ControlSmooth
import BoussinesqBlowup.Original.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.Original.StageStep.NextStage.ChildLayer.Hypotheses
import BoussinesqBlowup.Original.TowerEstimates.PDE
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.CovectorRates
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Tower.BaseRun.Selection
import CAS.CEGA

/-!
# The step facts of the base stage

The jets of the background of layer 1 at the origin are bounded (`base_velocity_siteJets`): its
velocity jets by `KJ (|ψ'| + |Om0|)` and its temperature gradient by `A0`. With uniform kinematic
bounds for layer 1 (`base_stepFacts_aux_kin`), the region facts of the history and the coast bound
`base_stepFacts_aux_svCoast`, the base stage supplies the step facts `BaseStepFacts` for every
partial run that has its drive records and has not overshot (`base_stepFacts`). Past `t 1` the
stirrer of such a run follows the window law of layer 1 (`base_hold_is_window_law`).
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup
namespace Tower

open Layer PDE

/-- Every iterated partial of `d₀ cos ⟨ξ, x⟩` at the origin is at most `|d₀| ‖ξ‖^order`. -/
private theorem base_velocity_siteJets_aux_jet_cos (ξ : R2) (d₀ : ℝ) (w : List (Fin 2)) :
    |iteratedPartialDeriv w (fun x : R2 ↦ d₀ * Real.cos (inner ℝ ξ x)) 0| ≤
        |d₀| * ‖ξ‖ ^ w.length := by
  obtain ⟨c, d, hcd, heq⟩ := TowerEstimates.backgroundRows_above_aux_iter_trig ξ 0 d₀ w
  have hf : (fun x : R2 ↦ d₀ * Real.cos (inner ℝ ξ x)) = fun x ↦
      0 * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x) := by
    norm_num
  rw [hf, heq]
  simp only [inner_zero_right, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add]
  rw [abs_zero, zero_add] at hcd
  exact (le_add_of_nonneg_left (abs_nonneg c)).trans hcd

/-- The background temperature gradient of layer 1 at the origin is `-A0 frameE2 ψ`. -/
private theorem base_velocity_siteJets_aux_G {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (hB' : T'.BaseOK) (t t₁ : ℝ)
    (ht0 : 0 ≤ t) (ht : t ≤ t₁) : (T'.bg 1 t₁).G t = -(T'.base.A0 • frameE2 (T'.ψ t)) := by
  have hN0 : 0 < T'.base.N0 := T'.base.N0_pos
  have hSJ := (TowerEstimates.TowerData.siteJets_base T' hB' (fun _ ↦ 0) rfl t ht0).theta
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hSJ
  have hTh0 : T'.Theta 0 t = T'.base.Theta0 := by simp [TowerData.Theta]
  have hxi : T'.xi 0 t = T'.base.N0 • frameE2 (T'.ψ t) := by
    simp [TowerData.xi, TowerData.N, TowerData.xiN]
  have hTh : (T'.bg 1 t₁).Th t = T'.θL 0 t := by
    funext x; simp [TowerData.bg, TowerData.Thlt, min_eq_left ht]
  unfold Background.G
  rw [hTh, hSJ, hTh0, hxi, BaseParams.Theta0, smul_smul,
      show -(T'.base.A0 / T'.base.N0) * T'.base.N0 = -T'.base.A0 by field_simp,
    neg_smul]

/-- The jets of the background of layer 1 at the origin: its velocity jets are at most
`KJ (|ψ'| + |Om0|)`, its temperature gradient at most `A0`, and its flat value lies in `[1, A0]`. -/
private theorem base_velocity_siteJets (Pr : Profiles) (b₀ : BaseParams) (Mmax : ℕ) :
    ∃ KJ : ℝ, 0 ≤ KJ ∧ ∀ {κ : ℝ} (T' : TowerData κ Pr), T'.BaseOK → T'.base = b₀ →
      (∀ t, 0 ≤ t → DifferentiableAt ℝ T'.ψ t →
        T'.Ult 1 t 0 = 0 ∧
        ∀ (q : Fin 2) (a b : ℕ), a + b ≤ Mmax →
          ContDiff ℝ ∞ (fun x ↦ T'.Ult 1 t x q) ∧
          |Analysis.mixedPartial a b (fun x ↦ T'.Ult 1 t x q) 0| ≤
              KJ * (|deriv T'.ψ t| + |T'.Om0 t|)) ∧
      (∀ t, 0 ≤ t → ‖T'.Glt 1 t‖ ≤ b₀.A0) ∧
      (∀ t₁, 0 ≤ t₁ → 1 ≤ (T'.bg 1 t₁).Aflat ∧ (T'.bg 1 t₁).Aflat ≤ b₀.A0) := by
  set N1 : ℝ := max 1 b₀.N0
  have hN1ge : 1 ≤ N1 := le_max_left _ _
  have hN0pos : 0 < b₀.N0 := b₀.N0_pos
  set KJ : ℝ := 1 + N1 ^ (Mmax + 1) / b₀.N0 ^ 2 with hKJ
  have hKJ0 : 0 ≤ N1 ^ (Mmax + 1) / b₀.N0 ^ 2 := by positivity
  refine ⟨KJ, by linarith, ?_⟩
  intro κ T' hB' hbase
  have hA0 : 1 ≤ T'.base.A0 := T'.base.A0_ge
  have hN0 : T'.base.N0 = b₀.N0 := by rw [hbase]
  have hfn : ∀ u, ‖frameE2 (T'.ψ u)‖ = 1 :=
    fun u ↦ TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  refine ⟨fun t ht _ ↦ ?_, fun t ht ↦ ?_, fun t₁ ht₁ ↦ ?_⟩
  · set d : ℝ := deriv T'.ψ t with hd
    set ξ : R2 := T'.xi 0 t with hξ
    set d₀ : ℝ := -(T'.Om0 t / T'.base.N0 ^ 2) with hd₀
    set g : R2 → ℝ := fun x ↦ d₀ * Real.cos (inner ℝ ξ x) with hg
    have hξn : ‖ξ‖ = T'.base.N0 := by
      rw [hξ]; simp [TowerData.xi, TowerData.N, TowerData.xiN, norm_smul, hfn,
          abs_of_pos T'.base.N0_pos]
    have hball : IsOpen (Metric.ball (0 : R2) 2) := Metric.isOpen_ball
    have h0ball : (0 : R2) ∈ Metric.ball (0 : R2) 2 := Metric.mem_ball_self (by norm_num)
    have hΨg : EqOn (T'.basePsi t) g (Metric.ball 0 2) := by
      intro x hx
      have hr : ‖rot (-(T'.ψ t)) x‖ = ‖x‖ := TowerEstimates.TowerData.siteJets_base_aux_norm_rot _ _
      have hχ : Pr.χ0 (rot (-(T'.ψ t)) x) = 1 :=
        Pr.hχ.one_on_core _ (by rw [hr]; exact (mem_ball_zero_iff.1 hx).le)
      change T'.basePsi t x = d₀ * Real.cos (inner ℝ ξ x)
      unfold TowerData.basePsi; rw [hχ, mul_one]
    have hgs : ContDiff ℝ ∞ g := by
      rw [hg]; exact contDiff_const.mul (Real.contDiff_cos.comp (innerSL ℝ ξ).contDiff)
    have hpd : ∀ i, EqOn (pd i (T'.basePsi t)) (pd i g) (Metric.ball 0 2) := by
      intro i x hx
      unfold pd
      rw [Filter.EventuallyEq.fderiv_eq (hΨg.eventuallyEq_of_mem (hball.mem_nhds hx))]
    have hpd0 : ∀ i, pd i g 0 = 0 := by
      intro i
      have h := congrFun (TowerEstimates.backgroundRows_above_aux_pd_trig ξ 0 d₀ i) 0
      have hg' : g = fun x ↦ 0 * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x) := by
        funext x; rw [hg]; ring
      change ∂[i] g 0 = 0
      rw [hg', h]; simp
    have hH : ∀ x ∈ Metric.ball (0 : R2) 2, perpGrad Pr.H x = Jop x := fun x hx ↦
      TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH x (mem_ball_zero_iff.1 hx)
    have hJ : ∀ v : R2, (Jop v) 0 = -(v 1) ∧ (Jop v) 1 = v 0 := fun v ↦ by
      rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]; constructor <;> simp [perp, e]
    have hpdH : ∀ i, ContDiff ℝ ∞ (pd i Pr.H) := fun i ↦ by
      unfold pd; exact (Pr.hH.smooth.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
    have hpg : ContDiff ℝ ∞ (perpGrad Pr.H) := by
      unfold perpGrad; exact ((hpdH 1).neg.smul contDiff_const).add ((hpdH 0).smul contDiff_const)
    have huSt : ContDiff ℝ ∞ (T'.uSt t) := by
      change ContDiff ℝ ∞ (fun x ↦ deriv T'.ψ t • perpGrad Pr.H x)
      exact (contDiff_const : ContDiff ℝ ∞ (fun _ : R2 ↦ deriv T'.ψ t)).smul hpg
    have huL : ContDiff ℝ ∞ (T'.uL 0 t) := (stepFacts_suppliers_aux_base_smooth T' hB' t ht).1
    have hU : T'.Ult 1 t = fun x ↦ T'.uSt t x + T'.uL 0 t x := by funext x; simp [TowerData.Ult]
    have hUs : ContDiff ℝ ∞ (T'.Ult 1 t) := by rw [hU]; exact huSt.add huL
    have huL0 : ∀ x, T'.uL 0 t x = perpGrad (T'.basePsi t) x := hB'.u0 t ht
    have hlin0 : (fun x : R2 ↦ (Jop x) 0) = fun x ↦ (-1 : ℝ) * Analysis.monom 0 1 x := by
      funext x; rw [(hJ x).1]; simp [Analysis.monom]
    have hlin1 : (fun x : R2 ↦ (Jop x) 1) = fun x ↦ (1 : ℝ) * Analysis.monom 1 0 x := by
      funext x; rw [(hJ x).2]; simp [Analysis.monom]
    refine ⟨?_, fun q a b hab ↦ ⟨?_, ?_⟩⟩
    · rw [hU]
      change T'.uSt t 0 + T'.uL 0 t 0 = 0
      have h1 : T'.uSt t 0 = 0 := by
        change deriv T'.ψ t • perpGrad Pr.H 0 = 0
        rw [hH 0 h0ball, map_zero, smul_zero]
      have h2 : T'.uL 0 t 0 = 0 := by
        rw [huL0, perpGrad, hpd 1 h0ball, hpd 0 h0ball, hpd0, hpd0]; simp
      rw [h1, h2, add_zero]
    · exact (contDiff_euclidean.1 hUs) q
    · set w : List (Fin 2) := List.replicate a (0 : Fin 2) ++ List.replicate b (1 : Fin 2) with hw
      have hwlen : w.length = a + b := by simp [hw]
      set sq : ℝ := if q = 0 then -1 else 1 with hsq
      set iq : Fin 2 := if q = 0 then 1 else 0 with hiq
      set F : R2 → ℝ := fun x ↦ d * ((Jop x) q) + sq * pd iq g x with hF
      have hEq : EqOn (fun x ↦ T'.Ult 1 t x q) F (Metric.ball 0 2) := by
        intro x hx
        change (T'.Ult 1 t x) q = F x
        rw [hU]
        change (T'.uSt t x + T'.uL 0 t x) q = _
        rw [PiLp.add_apply, show T'.uSt t x = d • perpGrad Pr.H x from rfl, hH x hx, huL0 x,
            PiLp.smul_apply, smul_eq_mul,
          hF]
        fin_cases q
        · simp [hsq, hiq, perpGrad, e, hpd 1 hx]
        · simp [hsq, hiq, perpGrad, e, hpd 0 hx]
      have hmono : ContDiff ℝ ∞ (fun x : R2 ↦ (Jop x) q) :=
        (EuclideanSpace.proj q).contDiff.comp Jop.contDiff
      have hpdg : ContDiff ℝ ∞ (pd iq g) := by
        change ContDiff ℝ ∞ (∂[iq] g)
        have := contDiff_top_iteratedPartialDeriv (indices := [iq]) hgs
        simpa [iteratedPartialDeriv_word] using this
      have hFs : ContDiff ℝ ∞ F := by
        rw [hF]; exact (contDiff_const.mul hmono).add (contDiff_const.mul hpdg)
      have hmp : Analysis.mixedPartial a b (fun x ↦ T'.Ult 1 t x q) 0 =
          Analysis.mixedPartial a b F 0 := by
        unfold Analysis.mixedPartial
        exact BoussinesqBlowup.Evolution.iterPartial_congr hball hEq _ h0ball
      rw [hmp, hF]
      unfold Analysis.mixedPartial
      have h1n : ContDiff ℝ (w.length : ℕ∞) (fun x : R2 ↦ d * (Jop x) q) :=
        (contDiff_const.mul hmono).of_le (by exact_mod_cast le_top)
      have h2n : ContDiff ℝ (w.length : ℕ∞) (fun x : R2 ↦ sq * pd iq g x) :=
        (contDiff_const.mul hpdg).of_le (by exact_mod_cast le_top)
      rw [← hw, Analysis.iterPartial_add h1n h2n w le_rfl]
      simp only
      rw [Analysis.iterPartial_const_mul d (fun x : R2 ↦ (Jop x) q) w,
          Analysis.iterPartial_const_mul sq (pd iq g) w]
      have hst : |d * iteratedPartialDeriv w (fun x : R2 ↦ (Jop x) q) 0| ≤ |d| := by
        rw [abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        fin_cases q
        · change |iteratedPartialDeriv w (fun x : R2 ↦ (Jop x) 0) 0| ≤ 1
          rw [hlin0, hw, ← Analysis.mixedPartial, Analysis.mixedPartial_const_mul_monom_zero]
          split_ifs <;> simp
        · change |iteratedPartialDeriv w (fun x : R2 ↦ (Jop x) 1) 0| ≤ 1
          rw [hlin1, hw, ← Analysis.mixedPartial, Analysis.mixedPartial_const_mul_monom_zero]
          split_ifs <;> simp
      have hpw : |sq * iteratedPartialDeriv w (pd iq g) 0| ≤
          |T'.Om0 t| * (N1 ^ (Mmax + 1) / b₀.N0 ^ 2) := by
        rw [abs_mul, show |sq| = 1 by rw [hsq]; split_ifs <;> simp, one_mul]
        have hpdeq : pd iq g = iteratedPartialDeriv [iq] g := by funext x; rfl
        rw [hpdeq, ← congrFun (Analysis.iterPartial_append w [iq] g) 0]
        refine (base_velocity_siteJets_aux_jet_cos ξ d₀ (w ++ [iq])).trans ?_
        rw [List.length_append, hwlen, List.length_singleton, hξn, hN0, hd₀, abs_neg,
            abs_div, abs_pow,
          abs_of_pos T'.base.N0_pos, hN0]
        rw [div_mul_eq_mul_div, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right ?_ (by positivity)) (abs_nonneg _)
        calc b₀.N0 ^ (a + b + 1) ≤
              N1 ^ (a + b + 1) := pow_le_pow_left₀ hN0pos.le (le_max_right _ _) _
          _ ≤ N1 ^ (Mmax + 1) := pow_le_pow_right₀ hN1ge (by omega)
      calc |d * iteratedPartialDeriv w (fun x : R2 ↦ (Jop x) q) 0 +
            sq * iteratedPartialDeriv w (pd iq g) 0|
          ≤ |d| + |T'.Om0 t| * (N1 ^ (Mmax + 1) / b₀.N0 ^ 2) :=
            (abs_add_le _ _).trans (add_le_add hst hpw)
        _ ≤ KJ * (|deriv T'.ψ t| + |T'.Om0 t|) := by
            rw [hKJ, hd]
            have h1 : 0 ≤ |deriv T'.ψ t| := abs_nonneg _
            have h2 : 0 ≤ |T'.Om0 t| := abs_nonneg _
            nlinarith
  · unfold TowerData.Glt
    rw [base_velocity_siteJets_aux_G T' hB' t t ht le_rfl, norm_neg, norm_smul, hfn, mul_one,
      Real.norm_of_nonneg (by linarith), hbase]
  · have htIn : (T'.bg 1 t₁).tIn = 0 := by
      change T'.tIn 1 = 0; unfold TowerData.tIn; rw [show 1 - 1 = 0 from rfl]; exact hB'.t_zero
    unfold Background.Aflat
    rw [htIn, base_velocity_siteJets_aux_G T' hB' 0 t₁ le_rfl ht₁, norm_neg,
        norm_smul, hfn, mul_one,
      Real.norm_of_nonneg (by linarith), hbase]
    exact ⟨by rw [← hbase]; exact hA0, le_rfl⟩

/-- Increasing parking times from `t 0 = 0` are nonnegative. -/
private theorem stepFacts_suppliers_aux_t_nonneg_of_times {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (ht0 : T.t 0 = 0) (htm : ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j) :
    ∀ j : ℕ, j ≤ k → 0 ≤ T.t j := by grind

/-- The entry times of the frame lie in `[0, Te]`, from the times alone. -/
private theorem stepFacts_suppliers_aux_tIn_mem_of_times {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (ht0 : T.t 0 = 0) (htm : ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j)
    (βnext Te : ℝ) (hTe : T.t k ≤ Te) :
    ∀ m : ℕ, m ≤ k + 1 → (Evolution.Tower.frameOf T k βnext Te).tIn m ∈ Icc 0 Te := by
  intro m _
  change T.tIn (min m (k + 1)) ∈ Icc 0 Te
  unfold TowerData.tIn
  have h1 : min m (k + 1) - 1 ≤ k := by omega
  exact ⟨stepFacts_suppliers_aux_t_nonneg_of_times ht0 htm _ h1, (htm _ k h1 le_rfl).trans hTe⟩

/-- The entry times of the frame increase, from the times alone. -/
private theorem stepFacts_suppliers_aux_tIn_mono_of_times {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (htm : ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j)
    (βnext Te : ℝ) : ∀ j n : ℕ, j ≤ n → (Evolution.Tower.frameOf T k βnext Te).tIn j ≤
      (Evolution.Tower.frameOf T k βnext Te).tIn n := by
  intro j n hjn
  change T.tIn (min j (k + 1)) ≤ T.tIn (min n (k + 1))
  unfold TowerData.tIn
  exact htm _ _ (by omega) (by omega)

/-- The frame passes `FrameOK`, from the times alone. -/
private theorem stepFacts_suppliers_aux_frameOK_of_times {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (ht0 : T.t 0 = 0) (htm : ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j)
    (hκ : 0 < κ) (βnext Te : ℝ) (hTe : T.t k ≤ Te) {R γ c : ℝ} (hR : 0 ≤ R)
    (hγ : 1 ≤ γ) (hc : 0 < c)
    {r₀ : Fin (k + 1) → ℝ} (hrad : ∀ i : Fin (k + 1), 0 < r₀ i)
    (hγL1 : ∀ i : Fin (k + 1), 1 ≤ Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i)
    (hγLle : ∀ i : Fin (k + 1),
      Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i ≤ γ) :
    Evolution.Tower.FrameOK (Evolution.Tower.frameOf T k βnext Te) κ Te R γ c r₀ := by
  exact { tIn_mem := stepFacts_suppliers_aux_tIn_mem_of_times ht0 htm βnext Te hTe
          tIn_mono := stepFacts_suppliers_aux_tIn_mono_of_times htm βnext Te
          κ_pos := hκ, R_nonneg := hR, γ_one := hγ, c_pos := hc, radii := hrad, γL_one :=
            hγL1, γL_le := hγLle
          N0_pos := T.base.N0_pos }

/-- Uniform kinematic bounds for layer 1 on the base stage: phase, Jacobian and propagator within
constants `KX`, `γΦ`, `γR` and a wave vector of length at least `1 / sqrt 2`. -/
private theorem base_stepFacts_aux_kin (Pr : Profiles) (b₀ : BaseParams) (Mb : ℕ)
    (KJ Tm : ℝ) (hKJ : 0 ≤ KJ)
    (hTm : 0 ≤ Tm) :
    ∃ KX γΦ γR KD : ℝ, 1 ≤ KX ∧ 1 ≤ γΦ ∧ 1 ≤ γR ∧ 0 ≤ KD ∧
    ∀ {κ : ℝ} (T₀ T' : TowerData κ Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T'.BaseOK → T'.base = b₀ → (T'.P 1).M = Mb → 0 < t₁ → t₁ ≤ Tm →
      IsPartialRun T₀ T' 0 c (1 / 80) t₁ →
      (∀ t, 0 ≤ t → DifferentiableAt ℝ T'.ψ t → T'.Ult 1 t 0 = 0 ∧
        ∀ (q : Fin 2) (a b : ℕ), a + b ≤ Mb →
          ContDiff ℝ ∞ (fun x ↦ T'.Ult 1 t x q) ∧
          |Analysis.mixedPartial a b (fun x ↦ T'.Ult 1 t x q) 0| ≤
              KJ * (|deriv T'.ψ t| + |T'.Om0 t|)) →
      (∀ t, 0 ≤ t → ‖T'.Glt 1 t‖ ≤ b₀.A0) → (1 ≤ (T'.bg 1 t₁).Aflat ∧ (T'.bg 1 t₁).Aflat ≤ b₀.A0) →
      (∀ s ∈ Icc 0 t₁, (DifferentiableAt ℝ T'.ψ s ∧ |deriv T'.ψ s| ≤ 1) ∧
        |T'.Om0 s| ≤ 33 / 10 * Real.sqrt (κ * T'.base.A0) ∧
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.xiN 1 s‖ ∧ ‖T'.xiN 1 s‖ ≤ 8 / T'.psi0 1)) →
      ∃ Rw : RecipeKin κ (T'.P 1).M (T'.bg 1 t₁), T'.IsKinOn 1 t₁ Rw ∧
        (∀ t ∈ Icc (T'.tIn 1) t₁, ‖(T'.bg 1 t₁).D t‖ ≤ KD ∧ (T'.bg 1 t₁).U t 0 = 0 ∧
          DifferentiableAt ℝ ((T'.bg 1 t₁).U t) 0) ∧
        ∀ t ∈ Icc (T'.tIn 1) t₁,
          ‖Rw.Xt t‖ ≤ KX ∧
          (IsUnit (Rw.Phi t (T'.tIn 1)) ∧ ‖Rw.Phi t (T'.tIn 1)‖ ≤ γΦ ∧
            ‖Ring.inverse (Rw.Phi t (T'.tIn 1))‖ ≤ γΦ) ∧
          (IsUnit (Rw.Rhat t (T'.tIn 1)) ∧ ‖Rw.Rhat t (T'.tIn 1)‖ ≤ γR ∧
            ‖Ring.inverse (Rw.Rhat t (T'.tIn 1))‖ ≤ γR) ∧
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖ := by
  set σ₀ : ℝ := Real.sqrt 1e5 with hσ₀
  set KD : ℝ := 1 + 33 / 10 * σ₀ with hKD
  have hσ₀0 : 0 ≤ σ₀ := Real.sqrt_nonneg _
  have hKD0 : 0 ≤ KD := by rw [hKD]; positivity
  set KU : ℝ := KJ * KD with hKU
  have hKU0 : 0 ≤ KU := mul_nonneg hKJ hKD0
  set KX : ℝ := max 1 (Real.exp (2 * ((Mb : ℝ) + 1) ^ 2 * (Mb.factorial : ℝ) ^ 2 * KU * Tm))
  set γΦ : ℝ := Real.exp (KD * Tm) with hγΦ
  set γR : ℝ :=
    Real.exp (σ₀ * (max b₀.A0 0 * Real.exp (2 * (KD * Tm)) + Real.exp (KD * Tm)) * Tm) with hγR
  have hγΦ1 : 1 ≤ γΦ := Real.one_le_exp (by positivity)
  have hγR1 : 1 ≤ γR := Real.one_le_exp (by positivity)
  refine ⟨KX, γΦ, γR, KD, le_max_left _ _, hγΦ1, hγR1, hKD0, ?_⟩
  intro κ T₀ T' c t₁ hB' hbase hMb ht₁ ht₁Tm hrun hjets hG hAf hdrive
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hkin⟩ := id hrun
  obtain ⟨R, hR, -⟩ := hkin 1 le_rfl le_rfl
  refine ⟨R, hR, ?_⟩
  have htIn : T'.tIn 1 = 0 := by
    unfold TowerData.tIn; rw [show 1 - 1 = 0 from rfl]; exact hB'.t_zero
  rw [htIn]
  have hM1 : 1 ≤ (T'.P 1).M := BoussinesqBlowup.Evolution.reg_solOp_size_aux_M (T'.P 1)
  have hnormκ : κ * T'.base.A0 = 1e5 := hB'.normalisation
  have hκ : 0 < κ := by
    have hA0 : 1 ≤ T'.base.A0 := T'.base.A0_ge
    by_contra h; push Not at h
    have : κ * T'.base.A0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    linarith
  have hsqrt : Real.sqrt (κ * T'.base.A0) = σ₀ := by rw [hnormκ]
  have hBtIn : (T'.bg 1 t₁).tIn = 0 := htIn
  have hBτ : (T'.bg 1 t₁).τ = t₁ := rfl
  have hIcc : Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ = Icc 0 t₁ := by rw [hBtIn, hBτ]
  have hU : ∀ t ∈ Icc (0 : ℝ) t₁, (T'.bg 1 t₁).U t = T'.Ult 1 t := fun t ht ↦ by
    funext x; simp [TowerData.bg, min_eq_left ht.2]
  have hJnorm : ‖(Jop : R2 →L[ℝ] R2)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, one_mul]
    have : ‖perp v‖ = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      simp [Fin.sum_univ_two, perp, e, Real.norm_eq_abs, sq_abs]; ring
    rw [this]
  have hT : ∀ f : R2, ‖f‖ = 1 → ‖ContinuousLinearMap.smulRight (innerSL ℝ f) (perp f)‖ ≤ 1 := by
    intro f hf
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, one_mul]
    have hp : ‖perp f‖ = 1 := by
      rw [← hf, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      simp [Fin.sum_univ_two, perp, e, Real.norm_eq_abs, sq_abs]; ring
    rw [hp, mul_one]
    calc ‖inner ℝ f v‖ ≤ ‖f‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = ‖v‖ := by rw [hf, one_mul]
  have hD : ∀ t ∈ Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ, ‖(T'.bg 1 t₁).D t‖ ≤ KD := by
    rw [hIcc]; intro t ht
    obtain ⟨⟨-, hψ1⟩, hΩ, -, -⟩ := hdrive t ht
    rw [hsqrt] at hΩ
    rw [base_drive_level_aux_D T' hB' t t₁ ht.1 ht.2]
    have hf : ‖frameE2 (T'.ψ t)‖ = 1 := TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    calc ‖deriv T'.ψ t • (Jop : R2 →L[ℝ] R2) + T'.Om0 t • ContinuousLinearMap.smulRight (innerSL
        ℝ (frameE2 (T'.ψ t)))
          (perp (frameE2 (T'.ψ t)))‖
        ≤ ‖deriv T'.ψ t • (Jop : R2 →L[ℝ] R2)‖ + ‖T'.Om0 t • ContinuousLinearMap.smulRight
          (innerSL ℝ (frameE2 (T'.ψ t)))
          (perp (frameE2 (T'.ψ t)))‖ := norm_add_le _ _
      _ ≤ |deriv T'.ψ t| * 1 + |T'.Om0 t| * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_left hJnorm (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hT _ hf) (abs_nonneg _))
      _ ≤ KD := by rw [hKD]; linarith
  have h0 : ∀ t ∈ Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ, (T'.bg 1 t₁).U t 0 = 0 := by
    rw [hIcc]; intro t ht; rw [hU t ht]; exact (hjets t ht.1 (hdrive t ht).1.1).1
  have hd : ∀ t ∈ Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ, DifferentiableAt ℝ ((T'.bg 1 t₁).U t) 0 := by
    rw [hIcc]; intro t ht; rw [hU t ht]
    have hc := fun q : Fin 2 ↦ ((hjets t ht.1 (hdrive t ht).1.1).2 q 0 0 (Nat.zero_le _)).1
    rw [show T'.Ult 1 t = fun x ↦ T'.Ult 1 t x from rfl, differentiableAt_euclidean]
    exact fun q ↦ (hc q).differentiable (by simp) |>.differentiableAt
  have hera : (T'.bg 1 t₁).tIn ≤ (T'.bg 1 t₁).τ := by rw [hBtIn, hBτ]; exact ht₁.le
  have hlen : (T'.bg 1 t₁).τ - (T'.bg 1 t₁).tIn ≤ Tm := by rw [hBtIn, hBτ, sub_zero]; exact ht₁Tm
  obtain ⟨hPhi, hxi, hRhat⟩ := child_kin_bounds R hM1 hera KD Tm hKD0 hD hlen h0 hd
  have hXin : (T'.bg 1 t₁).Xin = 0 := by simp [TowerData.bg, TowerData.entryXOf]
  obtain ⟨hdat, hlin, hseedn⟩ :=
    stepFacts_suppliers_aux_phaseDatum_facts (T'.bg 1 t₁) (T'.P 1).M hM1
  rw [hXin] at hdat hseedn
  norm_num at hdat hseedn
  have hxi0 : ‖Layer.xiN R.Xt (T'.bg 1 t₁).tIn‖ = 1 := by
    rw [Layer.xiN_tIn_eq_seedDir (T'.bg 1 t₁) (T'.P 1).M hM1 R.Xt R.phase, hseedn]
  have hX0 : ‖R.Xt (T'.bg 1 t₁).tIn‖ ≤ 1 := by rw [R.phase.datum]; exact hdat
  have hGB : ∀ t ∈ Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ, ‖(T'.bg 1 t₁).G t‖ ≤ max b₀.A0 0 := by
    rw [hIcc]; intro t ht
    have hGeq : (T'.bg 1 t₁).G t = T'.Glt 1 t := by
      simp only [TowerData.Glt, Background.G, TowerData.bg, min_self, min_eq_left ht.2]
    rw [hGeq]; exact (hG t ht.1).trans (le_max_left _ _)
  have hκA : κ * (T'.bg 1 t₁).Aflat ≤ σ₀ ^ 2 := by
    rw [hσ₀, Real.sq_sqrt (by norm_num), ← hnormκ, hbase]
    exact mul_le_mul_of_nonneg_left hAf.2 hκ.le
  have hRh := hRhat (max b₀.A0 0) σ₀ (le_max_right _ _) hσ₀0 hGB hAf.1 hκA
      (by rw [hxi0]; exact one_pos)
  have hKUt : ∀ t ∈ Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ, ∀ (q : Fin 2) (a b : ℕ),
      a + b ≤ (T'.P 1).M →
      |Analysis.mixedPartial a b (fun x ↦ (T'.bg 1 t₁).U t x q) 0| ≤ KU := by
    rw [hIcc]; intro t ht q a b hab
    obtain ⟨⟨hdψ, hψ1⟩, hΩ, -, -⟩ := hdrive t ht
    rw [hsqrt] at hΩ
    rw [hU t ht]
    refine (((hjets t ht.1 hdψ).2 q a b (hMb ▸ hab)).2).trans ?_
    rw [hKU, hKD]
    exact mul_le_mul_of_nonneg_left (by linarith) hKJ
  have hXt := child_Xt_bound R KU Tm hKU0 hKUt hlen
  refine ⟨fun t ht ↦ ⟨hD t (by rw [hIcc]; exact ht), h0 t (by rw [hIcc]; exact ht),
      hd t (by rw [hIcc]; exact ht)⟩, ?_⟩
  rw [hIcc] at hPhi hxi hRh hXt
  rw [hBtIn] at hRh hXt hxi0 hX0
  intro t ht
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) t₁ := ⟨le_rfl, ht₁.le⟩
  obtain ⟨hPu, hPinv, hPn⟩ := hPhi t ht 0 h0I
  obtain ⟨-, -, hPn'⟩ := hPhi 0 h0I t ht
  obtain ⟨hRu, _, hRn, hRin⟩ := hRh t ht
  refine ⟨?_, ⟨hPu, hPn.trans (le_of_eq hγΦ.symm),
      by rw [hPinv]; exact hPn'.trans (le_of_eq hγΦ.symm)⟩, ⟨hRu, ?_, ?_⟩, ?_⟩
  · calc ‖R.Xt t‖ ≤ Real.exp
          (2 * (((T'.P 1).M : ℝ) + 1) ^ 2 * (((T'.P 1).M).factorial : ℝ) ^ 2 * KU * Tm) *
          ‖R.Xt 0‖ :=
          hXt t ht
      _ ≤ Real.exp (2 * ((Mb : ℝ) + 1) ^ 2 * (Mb.factorial : ℝ) ^ 2 * KU * Tm) * 1 := by
          have e1 : (((T'.P 1).M : ℕ) : ℝ) = (Mb : ℝ) := by exact_mod_cast hMb
          have e2 : ((((T'.P 1).M).factorial : ℕ) : ℝ) = ((Mb.factorial : ℕ) : ℝ) := by rw [hMb]
          rw [e1, e2]; exact mul_le_mul_of_nonneg_left hX0 (Real.exp_pos _).le
      _ ≤ KX := by rw [mul_one]; exact le_max_right _ _
  · rw [hxi0, div_one, mul_one] at hRn; rw [hγR]; exact hRn
  · rw [hxi0, div_one, mul_one] at hRin; rw [hγR]; exact hRin
  · have hlv : Analysis.Poly.linVec (R.Xt t) = T'.xiN 1 t := by
      have hX : Analysis.Poly.eval (R.Xt t) = T'.X 1 t := by
        funext x; exact hR.X_eq t (by rw [htIn]; exact ht) x
      rw [TowerData.xiN, ite_eq_right one_ne_zero, ← hX,
          ← TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec]
    rw [hlv]; exact (hdrive t ht).2.2.1

/-- The history of a base run satisfies `HistOK` and has odd phase blocks. -/
private theorem base_stepFacts_aux_region {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ) (ht₁ : 0 < t₁)
    (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁) (hB' : T'.BaseOK)
    {KX γΦ γR Bψ : ℝ} (hKX : 1 ≤ KX)
    (Rw : RecipeKin κ (T'.P 1).M (T'.bg 1 t₁)) (hRw : T'.IsKinOn 1 t₁ Rw)
    (hkin : ∀ t ∈ Icc (T'.tIn 1) t₁,
      ‖Rw.Xt t‖ ≤ KX ∧
      (IsUnit (Rw.Phi t (T'.tIn 1)) ∧ ‖Rw.Phi t (T'.tIn 1)‖ ≤ γΦ ∧
        ‖Ring.inverse (Rw.Phi t (T'.tIn 1))‖ ≤ γΦ) ∧
      (IsUnit (Rw.Rhat t (T'.tIn 1)) ∧ ‖Rw.Rhat t (T'.tIn 1)‖ ≤ γR ∧
        ‖Ring.inverse (Rw.Rhat t (T'.tIn 1))‖ ≤ γR) ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖)
    (hsteer : ∀ s ∈ Icc 0 t₁, |T'.ψ s| ≤ Bψ ∧ |T'.Om0 s| ≤ Bψ)
    (hAf : 1 ≤ (T'.bg 1 t₁).Aflat ∧ (T'.bg 1 t₁).Aflat ≤ T'.base.A0)
    (Te R cR γ ρ : ℝ) (r₀ : Fin (0 + 1) → ℝ)
    (hR : 2 * max (max KX γR) (max T'.base.A0 Bψ) ≤ R) (hc' : 2 * cR ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hγL : ∀ i, 2 * γΦ ≤ Evolution.Tower.γL (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) r₀ i)
    (hρ : ∀ z₀ ∈ RegionHalf (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) R cR r₀, ∀ r, 0 < r → r ≤ ρ →
      closedBall z₀ r ⊆ Evolution.Tower.Region
        (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) R γ cR r₀) :
    ContinuousOn (Evolution.Tower.historyOf T₀ T' 0 (1 / 80) Te) (Icc 0 t₁) ∧
    (∀ s ∈ Icc 0 t₁, Evolution.Tower.historyOf T₀ T' 0 (1 / 80) Te s ∈
      RegionHalf (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) R cR r₀) ∧
    (∀ r, 0 < r → r ≤ ρ → ∀ s ∈ Icc 0 t₁,
      closedBall (Evolution.Tower.historyOf T₀ T' 0 (1 / 80) Te s) r ⊆
        Evolution.Tower.Region (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) R γ cR r₀) ∧
    Evolution.Tower.HistOK (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) κ Pr
      (Evolution.Tower.historyOf T₀ T' 0 (1 / 80) Te) t₁ R ∧
    (∀ s ∈ Icc 0 t₁, ∀ i : Fin (0 + 1),
      Analysis.IsOdd (Analysis.Poly.eval
        ((Evolution.Tower.historyOf T₀ T' 0 (1 / 80) Te s).2.2 i).1)) := by
  obtain ⟨hA, hβ, -, _, -, -, -, -, -, hsmooth, ⟨-, hdifft₁, -⟩, -, -, -⟩ := id hrun
  have ht0 : T₀.t 0 = 0 := hB₀.t_zero
  have ht0' : T'.t 0 = 0 := hB'.t_zero
  have htm : ∀ i j : ℕ, i ≤ j → j ≤ 0 → T₀.t i ≤ T₀.t j := fun i j hij hj ↦ by grind
  have htk : T₀.t 0 ≤ t₁ := by rw [ht0]; exact ht₁.le
  have htIn' : T'.tIn 1 = 0 := by unfold TowerData.tIn; rw [show 1 - 1 = 0 from rfl, ht0']
  have htIn₀ : T₀.tIn 1 = 0 := by unfold TowerData.tIn; rw [show 1 - 1 = 0 from rfl, ht0]
  have hKXR : KX ≤ R / 2 := by
    have := le_max_left (max KX γR) (max T'.base.A0 Bψ); have := le_max_left KX γR; linarith
  have hγRR : γR ≤ R / 2 := by
    have := le_max_left (max KX γR) (max T'.base.A0 Bψ); have := le_max_right KX γR; linarith
  have hA0R : T'.base.A0 ≤ R / 2 := by
    have := le_max_right (max KX γR) (max T'.base.A0 Bψ); have :=
      le_max_left T'.base.A0 Bψ; linarith
  have hBψR : Bψ ≤ R / 2 := by
    have := le_max_right (max KX γR) (max T'.base.A0 Bψ); have :=
      le_max_right T'.base.A0 Bψ; linarith
  have hcont := stepFacts_suppliers_aux_cont_of_times T₀ T' 0 c (1 / 80) t₁ Te hrun ht0 htm
  have hhalf : ∀ s ∈ Icc 0 t₁, Evolution.Tower.historyOf T₀ T' 0 (1 / 80) Te s ∈
      RegionHalf (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) R cR r₀ := by
    refine stepFacts_suppliers_aux_halfRegion_of_data T₀ T' 0 (1 / 80) Te t₁ R cR r₀ hA hβ
        (fun m hm ↦ ?_)
      (fun s hs ↦ ⟨(hsteer s hs).1.trans hBψR, (hsteer s hs).2.trans hBψR⟩) (fun i ↦ ?_)
    · have : T₀.tIn m = 0 := by
        unfold TowerData.tIn
        have hm0 : m - 1 = 0 := by omega
        rw [hm0, ht0]
      rw [this]; exact ht₁.le
    · obtain ⟨i, hi⟩ := i
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨Rw, hRw, fun t ht ↦ ?_⟩
      obtain ⟨hX, ⟨hPu, hPn, hPin⟩, ⟨hRu, hRn, hRin⟩, hlv⟩ := hkin t ht
      have hγi : γΦ ≤ Evolution.Tower.γL (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te)
          r₀ ⟨0, hi⟩ / 2 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by rw [mul_comm]; exact hγL ⟨0, hi⟩)
      exact ⟨hX.trans hKXR, ⟨hPu, hPn.trans hγi, hPin.trans hγi⟩,
        ⟨hRu, hRn.trans hγRR, hRin.trans hγRR⟩, fun h ↦ absurd h (by simp), hc'.trans hlv⟩
  have hmem : ∀ r, 0 < r → r ≤ ρ → ∀ s ∈ Icc 0 t₁,
      closedBall (Evolution.Tower.historyOf T₀ T' 0 (1 / 80) Te s) r ⊆
        Evolution.Tower.Region (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) R γ cR r₀ :=
    fun r hr hrρ s hs ↦ hρ _ (hhalf s hs) r hr hrρ
  have hhist : Evolution.Tower.HistOK (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) κ Pr
      (Evolution.Tower.historyOf T₀ T' 0 (1 / 80) Te) t₁ R := by
    refine stepFacts_suppliers_aux_histOK_of_data_of_times T₀ T' 0 c (1 / 80) t₁ Te hrun
        hB' ht0 htm htk
      (fun i hi s hs hs0 ↦ ?_) (fun n hn1 hn ↦ ?_)
    · have hi0 : i = 0 := Nat.le_zero.1 hi
      subst hi0
      exact stepFacts_suppliers_aux_base_smooth T' hB' s hs0
    · have hn1' : n = 1 := by omega
      subst hn1'
      exact ⟨hAf.1, hAf.2.trans (by linarith)⟩
  have hwf : (T'.bg 1 t₁).WellFormed := wf_base T' hB' t₁ ht₁ hsmooth hdifft₁
  have hodd : ∀ i : Fin (0 + 1), ∀ t ∈ Icc (T₀.tIn (i.val + 1)) t₁,
      Analysis.IsOdd (T'.X (i.val + 1) t) ∧ ∀ n : ℕ, ContDiff ℝ n (T'.X (i.val + 1) t) := by
    intro i t ht
    obtain ⟨i, hi⟩ := i
    have hi0 : i = 0 := by omega
    subst hi0
    have ht' : t ∈ Icc (T'.tIn 1) t₁ := by
      rw [htIn']; rw [show ((⟨0, hi⟩ : Fin (0 + 1)).val + 1) = 1 from rfl, htIn₀] at ht; exact ht
    have hXeq : T'.X 1 t = Analysis.Poly.eval (Rw.Xt t) := by
      funext x; exact (hRw.X_eq t ht' x).symm
    have htB : t ∈ Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ := ht'
    refine ⟨?_, fun n ↦ ?_⟩
    · change Analysis.IsOdd (T'.X 1 t)
      intro x
      have h := Layer.X_neg Rw hwf t htB x
      rw [hXeq]; exact h
    · change ContDiff ℝ n (T'.X 1 t)
      rw [hXeq]; exact (Analysis.D3_2_equiv_aux2 _).of_le (by exact_mod_cast le_top)
  have hoddH := stepFacts_suppliers_aux_histOdd_of_data_of_times (T := T₀) (T' := T')
      (k := 0) htm (1 / 80) Te t₁ htk hodd
  exact ⟨hcont, hhalf, hmem, hhist, hoddH⟩

/-- On the base stage every crossing comes at slow time at least `1`. -/
theorem base_stepFacts_aux_svCoast {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr) (t₁ : ℝ)
    (ht₀ : T₀.t 0 = 0)
    (hSD : ∀ s ∈ Icc 0 t₁, StageDrive T₀ T' 0 s) (hms : 0 < T'.manStart 1)
    (hϖ : 0 < T'.varpiS 0) (hψ : 0 < T'.psi0 1) (hψ' : T'.psi0 1 ≤ 1 / 100) :
    ∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv → T'.ofSlow 0 sv ≤ t₁ → 1 ≤ sv := by
  intro sv hsv hsvt
  by_contra hlt
  push Not at hlt
  have hofs : T'.manStart 1 ≤ T'.ofSlow 0 sv := by
    unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hsv.1.le hϖ.le)
  have hslow : T'.slow 0 (T'.ofSlow 0 sv) = sv := by
    change T'.varpiS 0 * (T'.manStart (0 + 1) + sv / T'.varpiS 0 - T'.manStart (0 + 1)) = sv
    field_simp; ring
  have hu : T'.ofSlow 0 sv ∈ Icc 0 t₁ := ⟨hms.le.trans hofs, hsvt⟩
  have hcoast := (hSD _ hu).2.2.2.2.2.2.2.1 (T'.ofSlow 0 sv) ⟨by rw [ht₀]; exact hu.1, le_rfl⟩ hofs
    (by rw [hslow]; exact hlt.le)
  have hcross := hsv.2.2
  unfold overTilt at hcross
  have hp := ReducedSystem.flatRealizedControl_smooth_step_aux sv
  have hψpi : T'.psi0 1 < Real.pi / 2 := by linarith only [hψ', Real.pi_gt_three]
  have htanψ : Real.tan (T'.psi0 1) ≤ 4 / 3 * T'.psi0 1 := by
    have h := stepFacts_suppliers_aux_tan _ hψ hψ'
    have htpos : 0 < Real.tan (T'.psi0 1) := Real.tan_pos_of_pos_of_lt_pi_div_two hψ hψpi
    rw [le_div_iff₀ htpos] at h; linarith only [h]
  have htan_le : Real.tan (T'.psi0 1 * flatControl sv) ≤ Real.tan (T'.psi0 1) := by
    unfold flatControl
    have h0 : 0 ≤ T'.psi0 1 * flatStep sv := mul_nonneg hψ.le hp.1
    have h1 : T'.psi0 1 * flatStep sv ≤ T'.psi0 1 := by nlinarith only [hp.2, hψ]
    rcases eq_or_lt_of_le h1 with he | hl
    · rw [he]
    · exact (Real.strictMonoOn_tan ⟨by linarith only [Real.pi_pos, h0], by linarith only [h1, hψpi]⟩
        ⟨by linarith only [Real.pi_pos, hψ], hψpi⟩ hl).le
  have htan0 : 0 ≤ Real.tan (T'.psi0 1 * flatControl sv) := by
    unfold flatControl
    apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg hψ.le hp.1)
    nlinarith only [hp.1, hp.2, hψpi.le, hψ]
  have hval : T'.childC 0 (T'.ofSlow 0 sv) * Real.tan (T'.psi0 1 * flatControl sv) /
      T'.psi0 1 ≤ 4 / 5 := by
    rw [div_le_iff₀ hψ]
    rcases le_or_gt 0 (T'.childC 0 (T'.ofSlow 0 sv)) with _ | hC0
    · calc T'.childC 0 (T'.ofSlow 0 sv) * Real.tan (T'.psi0 1 * flatControl sv)
          ≤ 3 / 5 * Real.tan (T'.psi0 1) := mul_le_mul hcoast htan_le htan0 (by norm_num)
        _ ≤ 4 / 5 * T'.psi0 1 := by nlinarith only [htanψ, hψ]
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hC0.le htan0, hψ]
  linarith only [hval, hcross]

/-- A bound on the hump slope `σv` of the base stage from the kinematic bounds of layer 1. -/
private theorem base_stepFacts_aux_slope {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (t₁ tx : ℝ)
    (htx : T'.tIn 1 < tx)
    (htx' : tx ≤ t₁) (Rw : RecipeKin κ (T'.P 1).M (T'.bg 1 t₁)) (hRw : T'.IsKinOn 1 t₁ Rw)
    (hM1 : 1 ≤ (T'.P 1).M)
    {KD KD' BC ℓ : ℝ} (hKD'1 : 1 ≤ KD') (hKD'ge : KD ≤ KD') (hℓ0 : 0 < ℓ)
    (hbg : ∀ t ∈ Icc (T'.tIn 1) t₁, ‖(T'.bg 1 t₁).D t‖ ≤ KD ∧ (T'.bg 1 t₁).U t 0 = 0 ∧
      DifferentiableAt ℝ ((T'.bg 1 t₁).U t) 0)
    (hψd : DifferentiableAt ℝ T'.ψ tx) (hψ1 : |deriv T'.ψ tx| ≤ 1)
    (hlevt : ℓ ≤ inner ℝ (perp (T'.xiN 1 tx)) (T'.xiN 0 tx)) (hBCtx : ‖T'.xiN 1 tx‖ ≤ BC)
    (hψ : 0 < T'.psi0 1) (hψ' : T'.psi0 1 ≤ 1 / 100) (hϖ : 0 < T'.varpiS 0)
    (hCval : |T'.childC 0 tx| ≤ 7)
    {sv σv : ℝ} (htxdef : tx = T'.ofSlow 0 sv)
    (hβd : HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s))) σv (Iic sv) sv) :
    |σv| ≤ 1 * (KD' + KD') * (BC * 1 / ℓ) * (1 + BC * 1 / ℓ) / T'.varpiS 0 * (4 / 3) +
        7 * (Real.exp (-4) / flatZ) * 2 := by
  have htI : tx ∈ Icc (T'.tIn 1) t₁ := ⟨htx.le, htx'⟩
  have hxiN0 : ∀ s, ‖T'.xiN 0 s‖ = 1 := fun s ↦ by
    unfold TowerData.xiN; rw [ite_eq_left rfl];
        exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  obtain ⟨hDb, _, hUd⟩ := hbg tx htI
  have hU0all : ∀ s ∈ Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ, (T'.bg 1 t₁).U s 0 = 0 :=
    fun s hs ↦ (hbg s hs).2.1
  have hLv := Analysis.LA6_linVec (T'.P 1).M (T'.P 1).M hM1 hM1 (T'.bg 1 t₁).U
      (Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ)
    hU0all Rw.Xt Rw.phase.solves tx htI
  rw [linField_jacobianAtZero_eq_neg_adjoint (T'.bg 1 t₁) tx hUd] at hLv
  have hxi : ∀ u ∈ Icc (T'.tIn 1) t₁, T'.xiN 1 u = Analysis.Poly.linVec (Rw.Xt u) := by
    intro u hu
    have hX : T'.X 1 u = Analysis.Poly.eval (Rw.Xt u) := by funext x; exact (hRw.X_eq u hu x).symm
    conv_rhs => rw [← Analysis.D3_1_jet_eval (T'.P 1).M (Rw.Xt u)]
    rw [Evolution.Tower.historyOf_reads_aux_linVec_jet hM1]
    simp [Tower.TowerData.xiN, hX]
  have hnhds : Icc (T'.tIn 1) t₁ ∈ nhdsWithin tx (Iic tx) :=
    Filter.mem_of_superset (Icc_mem_nhdsLE htx) (Icc_subset_Icc_right htx')
  have hξ : HasDerivWithinAt (T'.xiN 1)
      (-(ContinuousLinearMap.adjoint ((T'.bg 1 t₁).D tx) (T'.xiN 1 tx)))
      (Iic tx) tx := by
    have h : HasDerivWithinAt (T'.xiN 1)
        (-(ContinuousLinearMap.adjoint ((T'.bg 1 t₁).D tx) (T'.xiN 1 tx)))
        (Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ) tx :=
      (hLv.congr (fun u hu ↦ hxi u hu) (hxi tx htI)).congr_deriv (by rw [hxi tx htI])
    exact h.mono_of_mem_nhdsWithin hnhds
  have hξ' : ‖-(ContinuousLinearMap.adjoint ((T'.bg 1 t₁).D tx) (T'.xiN 1 tx))‖ ≤
      KD' * ‖T'.xiN 1 tx‖ := by
    rw [norm_neg]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (hDb.trans hKD'ge) (norm_nonneg _)
  have hη : HasDerivWithinAt (T'.xiN 0) (deriv T'.ψ tx • perp (frameE2 (T'.ψ tx))) (Iic tx) tx := by
    have h1 : HasDerivAt (fun u ↦ frameE2 (T'.ψ u)) (deriv T'.ψ tx • perp (frameE2 (T'.ψ tx))) tx :=
      (Evolution.Tower.Cof_deriv_along_aux_frameE2 (T'.ψ tx)).scomp tx hψd.hasDerivAt
    have hfun : T'.xiN 0 = fun u ↦ frameE2 (T'.ψ u) := by rfl
    rw [hfun]; exact h1.hasDerivWithinAt
  have hη' : ‖deriv T'.ψ tx • perp (frameE2 (T'.ψ tx))‖ ≤ KD' * ‖T'.xiN 0 tx‖ := by
    rw [norm_smul, stepFacts_suppliers_aux_perp_facts.2,
        BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, hxiN0,
      Real.norm_eq_abs]
    linarith only [hψ1, hKD'1]
  obtain ⟨C', hC, hb⟩ := childC_deriv_bound (s := Iic tx) (T'.psi0 1) ℓ KD' KD' hξ hη hlevt
      hℓ0 hξ' hη' hψ.le
  have hCfun : T'.childC 0 = fun u ↦ T'.psi0 1 * inner ℝ (T'.xiN 1 u) (T'.xiN 0 u) /
      inner ℝ (perp (T'.xiN 1 u)) (T'.xiN 0 u) := by
    funext u; unfold TowerData.childC; rw [hxiN0, inv_one, one_smul]
  have hC1 : HasDerivWithinAt (T'.childC 0) C' (Iic tx) tx := by rw [hCfun]; exact hC
  have hq : ‖T'.xiN 1 tx‖ * ‖T'.xiN 0 tx‖ / ℓ ≤ BC * 1 / ℓ := by
    rw [hxiN0]; exact div_le_div_of_nonneg_right (by nlinarith only [hBCtx]) hℓ0.le
  have hq0 : 0 ≤ ‖T'.xiN 1 tx‖ * ‖T'.xiN 0 tx‖ / ℓ :=
    div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hℓ0.le
  have hKC0 : 0 ≤ 1 * (KD' + KD') * (BC * 1 / ℓ) * (1 + BC * 1 / ℓ) := by
    have : 0 ≤ BC * 1 / ℓ := hq0.trans hq
    positivity
  have hC'' : |C'| ≤ 1 * (KD' + KD') * (BC * 1 / ℓ) * (1 + BC * 1 / ℓ) := by
    refine hb.trans ?_
    have h3 : T'.psi0 1 * (KD' + KD') ≤ 1 * (KD' + KD') := by
      have : T'.psi0 1 ≤ 1 := hψ'.trans (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact mul_le_mul (mul_le_mul h3 hq hq0 (by positivity)) (by linarith) (by linarith)
      (mul_nonneg (by positivity) (hq0.trans hq))
  have hC1' : HasDerivWithinAt (T'.childC 0) C' (Iic (T'.manStart 1 + sv / T'.varpiS 0))
      (T'.manStart 1 + sv / T'.varpiS 0) := by
    have e : tx = T'.manStart 1 + sv / T'.varpiS 0 := htxdef
    rw [← e]; exact hC1
  have hCval' : |T'.childC 0 (T'.manStart 1 + sv / T'.varpiS 0)| ≤ 7 := by
    have e : tx = T'.manStart 1 + sv / T'.varpiS 0 := htxdef
    rw [← e]; exact hCval
  exact stepFacts_suppliers_aux_slope_core (C := T'.childC 0) (t₀ := T'.manStart 1)
      (ϖ := T'.varpiS 0)
    hϖ hψ hψ' hKC0 (by norm_num : (0 : ℝ) ≤ 7) hC1' hC'' hCval' hβd

/-- The base stage supplies the step facts `BaseStepFacts` for every partial run that has its drive
records and has not overshot, with step constants uniform in the era length. -/
theorem base_stepFacts {κ : ℝ} {Pr : Profiles} (T₀ : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.manStart 1), (∀ x, T₀.X 1 t' x = x 0) ∧ T₀.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.xiN 1 t')) (T₀.xiN 0 t') = 1) :
    ∃ ΓOf : ℝ → Evolution.Tower.StepConsts 0,
      (∀ Te Te' : ℝ, (ΓOf Te).r = (ΓOf Te').r ∧ (ΓOf Te).R = (ΓOf Te').R ∧
        (ΓOf Te).γ = (ΓOf Te').γ ∧
        (ΓOf Te).c = (ΓOf Te').c ∧ (ΓOf Te).r₀ = (ΓOf Te').r₀) ∧
      (∀ Te : ℝ, 0 < (ΓOf Te).r ∧ (0 ≤ Te → (ΓOf Te).box.Tera = Te ∧ (ΓOf Te).box.Valid)) ∧
      ∀ (c : ControlMember flatScheme) (T' : TowerData κ Pr) (t₁ Te : ℝ), T₀.manStart 1 ≤ t₁ →
        IsPartialRun T₀ T' 0 c (1 / 80) t₁ → T'.BaseOK → RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1) →
        BaseDrive T₀ T' t₁ → (∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv →
          T'.slow 0 t₁ ≤ sv + c.D + 1 / 20) →
        t₁ + (ΓOf Te).r ≤ Te →
        BaseStepFacts T₀ T' (1 / 80) c t₁ (ΓOf Te) := by
  obtain ⟨hκ, hκ', Lfw, _, _⟩ := hb
  have ht₀ : T₀.t 0 = 0 := hB₀.t_zero
  have htm : ∀ i j : ℕ, i ≤ j → j ≤ 0 → T₀.t i ≤ T₀.t j := fun i j hij hj0 ↦ by grind
  have hκA : κ * T₀.base.A0 = 1e5 := hB₀.normalisation
  obtain ⟨σ₀, hσ₀⟩ : ∃ x : ℝ, x = Real.sqrt 1e5 := ⟨_, rfl⟩
  obtain ⟨ψ₀, hψ₀def⟩ : ∃ x : ℝ, x = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨ϖ, hϖdef⟩ : ∃ x : ℝ, x = ψ₀ * σ₀ := ⟨_, rfl⟩
  have hσ₀pos : 0 < σ₀ := by rw [hσ₀]; exact Real.sqrt_pos.2 (by norm_num)
  have hψ₀pos : 0 < ψ₀ := by rw [hψ₀def]; positivity
  have hψ₀small : ψ₀ ≤ 1 / 100 := by rw [hψ₀def]; exact base_drive_aux_psi0_small
  have hϖpos : 0 < ϖ := by rw [hϖdef]; positivity
  obtain ⟨hψ₀T', _, -, -, hmsT', htInT⟩ := base_drive_aux_scalars T₀ hB₀
  have hψ₀T : T₀.psi0 1 = ψ₀ := by rw [hψ₀def]; exact hψ₀T'
  obtain ⟨ms, hmsdef⟩ : ∃ x : ℝ, x = T₀.manStart 1 := ⟨_, rfl⟩
  have hmsT : ms = T₀.base.firstFreeLength / σ₀ := by rw [hmsdef, hmsT', hσ₀]
  have hms_pos : 0 < ms := by rw [hmsT]; exact div_pos T₀.base.firstFreeLength_pos hσ₀pos
  obtain ⟨Tm, hTmdef⟩ : ∃ x : ℝ, x = ms + 4 / ϖ := ⟨_, rfl⟩
  have hTm0 : 0 ≤ Tm := by rw [hTmdef]; positivity
  obtain ⟨KJ, hKJ0, hKJ⟩ := base_velocity_siteJets Pr T₀.base (Evolution.Tower.pNorm (1 / 80)).M
  obtain ⟨KX, γΦ, γR, KD, hKX, hγΦ, _, _, hkinall⟩ :=
    base_stepFacts_aux_kin Pr T₀.base (Evolution.Tower.pNorm (1 / 80)).M KJ Tm hKJ0 hTm0
  obtain ⟨Bψ, hBψ⟩ : ∃ x : ℝ, x = (1 / 4 + 2 * ψ₀) + 33 / 10 * σ₀ := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ x : ℝ, x = 2 * max (max KX γR) (max T₀.base.A0 Bψ) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have : KX ≤ max (max KX γR) (max T₀.base.A0 Bψ) := (le_max_left _ _).trans (le_max_left _ _)
    rw [hRdef]; linarith
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hRpos : 0 < R := one_pos.trans_le hR1
  obtain ⟨cst, hcst⟩ : ∃ x : ℝ, x = 1 / 4 := ⟨_, rfl⟩
  have hcst0 : (0 : ℝ) < cst := by rw [hcst]; norm_num
  have hcst' : 2 * cst ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hcst, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
        le_inv_comm₀ (by norm_num) (Real.sqrt_pos.2 (by norm_num))]
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
      _ = (1 / 2)⁻¹ := by norm_num
  obtain ⟨γ, hγdef⟩ : ∃ x : ℝ, x = 2 * γΦ := ⟨_, rfl⟩
  have hγ1 : 1 ≤ γ := by rw [hγdef]; linarith
  obtain ⟨r₀, hr₀⟩ : ∃ f : Fin (0 + 1) → ℝ, f = fun _ ↦
      2 * (Evolution.Tower.pNorm (1 / 80)).ell * (2 * γΦ) ^ 2 := ⟨_, rfl⟩
  have hell : 0 < (Evolution.Tower.pNorm (1 / 80)).ell := by
    unfold LayerParams.ell; exact Real.rpow_pos_of_pos
        (by unfold LayerParams.N; exact Real.exp_pos _) _
  have hr₀pos : ∀ i, 0 < r₀ i := fun i ↦ by rw [hr₀]; positivity
  have hP1 : ∀ Te, (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te).P 1 =
      Evolution.Tower.pNorm (1 / 80) := fun Te ↦ by
    rfl
  have hγL : ∀ Te, ∀ i : Fin (0 + 1),
      Evolution.Tower.γL (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) r₀ i = γ := by
    intro Te i
    unfold Evolution.Tower.γL
    have hi : i.val = 0 := by have := i.isLt; omega
    rw [show i.val + 1 = 1 by rw [hi], hP1 Te, hr₀, hγdef]
    rw [show 2 * (Evolution.Tower.pNorm (1 / 80)).ell * (2 * γΦ) ^ 2 /
        (2 * (Evolution.Tower.pNorm (1 / 80)).ell) =
        (2 * γΦ) ^ 2 by
      field_simp]
    exact Real.sqrt_sq (by linarith)
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ > 0, ∀ γ',
      (∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T₀ 0 (1 / 80) 0) r₀ i ≤ γ') →
      ∀ z₀ ∈ RegionHalf (Evolution.Tower.frameOf T₀ 0 (1 / 80) 0) R cst r₀,
      ∀ r, 0 < r → r ≤ ρ → closedBall z₀ r ⊆
        Evolution.Tower.Region (Evolution.Tower.frameOf T₀ 0 (1 / 80) 0) R γ' cst r₀ :=
    stepFacts_suppliers_aux_margin (Evolution.Tower.frameOf T₀ 0 (1 / 80) 0) r₀ hRpos
      hcst0 (fun i ↦ by
      rw [hγL 0 i]; linarith)
  have hρT : ∀ Te, ∀ γ' : ℝ,
      (∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) r₀ i ≤ γ') →
      ∀ z₀ ∈ RegionHalf (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) R cst r₀, ∀ r, 0 < r → r ≤ ρ →
        closedBall z₀ r ⊆ Evolution.Tower.Region
          (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) R γ' cst r₀ :=
          fun _ ↦ hρ
  obtain ⟨Kr, hKr⟩ : ∃ x : ℝ, x = 7 / ψ₀ := ⟨_, rfl⟩
  obtain ⟨cC, hcC⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hcC0 : 0 < cC := by rw [hcC]; positivity
  obtain ⟨BC, hBC⟩ : ∃ x : ℝ, x = 8 / ψ₀ := ⟨_, rfl⟩
  have hBCpos : 0 < BC := by rw [hBC]; positivity
  have hBC0 : 0 ≤ BC := hBCpos.le
  obtain ⟨ℓ, hℓ⟩ : ∃ x : ℝ, x = cC * 1 / Real.sqrt (1 + Kr ^ 2) / 2 := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  obtain ⟨KD', hKD'⟩ : ∃ x : ℝ, x = max KD 1 := ⟨_, rfl⟩
  have hKD'1 : 1 ≤ KD' := by rw [hKD']; exact le_max_right _ _
  have hKD'ge : KD ≤ KD' := by rw [hKD']; exact le_max_left _ _
  obtain ⟨KC, hKC⟩ : ∃ x : ℝ, x = 1 * (KD' + KD') * (BC * 1 / ℓ) * (1 + BC * 1 / ℓ) := ⟨_, rfl⟩
  have hKC0 : 0 ≤ KC := by rw [hKC]; positivity
  have hZ := ReducedSystem.flatZ_pos
  obtain ⟨σH, hσH⟩ : ∃ x : ℝ, x = KC / ϖ * (4 / 3) + 7 * (Real.exp (-4) / flatZ) * 2 := ⟨_, rfl⟩
  have hσH0 : 0 ≤ σH := by rw [hσH]; positivity
  set box : ℝ → Evolution.Tower.PhaseBox := fun Te ↦
    { psiLo := ψ₀, psiHi := ψ₀, varpiLo := ϖ, varpiHi := ϖ, Tera := Te, sigLo := -σH, sigHi := σH,
      Dlo := flatScheme.u0, Dhi := flatScheme.Dhi, Cfloor := 1 / 4, Chi := 9, levFloor := ℓ / 2,
      TcrossHi := Te + 1 / ϖ }
  have hboxOK : ∀ Te, 0 ≤ Te → (box Te).Valid := by
    intro Te hTe
    have hu0 : flatScheme.u0 = (0.2 : ℝ) := rfl
    exact
      { psi := by change 0 < ψ₀; exact hψ₀pos
        psiHi := by change ψ₀ ≤ 1; linarith
        varpi := by change 0 < ϖ; exact hϖpos
        D := by change 0 < flatScheme.u0; rw [hu0]; norm_num
        Du0 := by
          change ReducedSystem.u0 ≤ flatScheme.u0; unfold ReducedSystem.u0; rw [hu0]; norm_num
        C := by change (0 : ℝ) < 1 / 4; norm_num
        CC := by change (1 / 4 : ℝ) ≤ 9; norm_num
        lev := by change 0 < ℓ / 2; positivity
        T := hTe
        sig := by change -σH ≤ σH; linarith
        varpiLoHi := by change ϖ ≤ ϖ; exact le_rfl
        Tx := by change Te + 1 / ϖ ≤ Te + 1 / ϖ; exact le_rfl }
  obtain ⟨ra1, hra1⟩ : ∃ x : ℝ, x = cC * 1 / Real.sqrt (1 + Kr ^ 2) / (8 * (BC + 1 + 2)) := ⟨_, rfl⟩
  obtain ⟨ra2, hra2⟩ : ∃ x : ℝ, x = (ℓ / 8) / (2 * (BC + 1 + 2)) := ⟨_, rfl⟩
  obtain ⟨ra3, hra3⟩ : ∃ x : ℝ, x = (ℓ ^ 2 / 8) / (2 * (BC * 1) * (BC + 1 + 2)) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ x : ℝ, x = min 1 (min ρ (min ra1 (min ra2 ra3))) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]; simp only [lt_min_iff]
    refine ⟨one_pos, hρ0, ?_, ?_, ?_⟩
    · rw [hra1]; positivity
    · rw [hra2]; positivity
    · rw [hra3]; positivity
  have hr1 : r ≤ 1 := by rw [hrdef]; exact min_le_left _ _
  have hrρ : r ≤ ρ := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hr_a1 : r ≤ ra1 := by
    rw [hrdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_a2 : r ≤ ra2 := by cas
  have hr_a3 : r ≤ ra3 := by cas
  have hδ1 : 2 * r * (BC + 1 + 2) ≤ ℓ / 8 := by
    have h := hr_a2; rw [hra2, le_div_iff₀ (by positivity)] at h; linarith
  have hδ2 : BC * 1 * (2 * r * (BC + 1 + 2)) ≤ ℓ ^ 2 / 8 := by
    have h := hr_a3; rw [hra3, le_div_iff₀ (by positivity)] at h
    calc BC * 1 * (2 * r * (BC + 1 + 2)) = r * (2 * (BC * 1) * (BC + 1 + 2)) := by ring
      _ ≤ ℓ ^ 2 / 8 := h
  have hrlev : r ≤ cC * 1 / Real.sqrt (1 + Kr ^ 2) / (8 * (BC + 1 + 2)) := by
    rw [← hra1]; exact hr_a1
  have hℓle : ℓ ≤ cC * 1 / Real.sqrt (1 + Kr ^ 2) / 2 := by rw [hℓ]
  refine ⟨fun Te ↦ ⟨R, γ, cst, r₀, r, box Te⟩, fun Te Te' ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun Te ↦ ⟨hr0, fun hTe ↦ ⟨rfl, hboxOK Te hTe⟩⟩, ?_⟩
  intro c T' t₁ Te hmst hrun hB' hag hdrive _ hroom
  have hroom' : t₁ + r ≤ Te := hroom
  have hmst' : ms ≤ t₁ := by rw [hmsdef]; exact hmst
  have hA : T₀.AgreesUpTo T' 0 := hrun.1
  have hbase' : T'.base = T₀.base := hA.base
  have hβ' : (T'.P 1).β = 1 / 80 := hrun.2.1
  obtain ⟨hψ₀', hϖ', hψS', hsteer', hms'0, htIn'⟩ := base_drive_aux_scalars T' hB'
  have hψ₀'' : T'.psi0 1 = ψ₀ := by rw [hψ₀def]; exact hψ₀'
  have hϖ'' : T'.varpiS 0 = ϖ := by rw [hϖdef, hψ₀def, hσ₀]; exact hϖ'
  have hψS'' : T'.psi0Sched 1 = ψ₀ := by rw [hψ₀def]; exact hψS'
  have hms' : T'.manStart 1 = ms := by rw [hms'0, hbase', hmsT, hσ₀]
  have ht₁pos : 0 < t₁ := hms_pos.trans_le hmst'
  have hTe : 0 ≤ Te := by linarith
  have ht₁Tm : t₁ ≤ Tm := by have h := hdrive.2; rw [hms', hϖ''] at h; rw [hTmdef]; exact h
  have hM : (T'.P 1).M = (Evolution.Tower.pNorm (1 / 80)).M := by
    unfold LayerParams.M Evolution.Tower.pNorm; rw [dite_eq_left ⟨by norm_num, le_rfl⟩, hβ']
  have hSD : ∀ s ∈ Icc 0 t₁, StageDrive T₀ T' 0 s := fun s hs ↦ (hdrive.1 s hs).1
  have hψabs : ∀ s ∈ Icc 0 t₁, |T'.ψ s| ≤ 1 / 4 + 2 * ψ₀ := fun s hs ↦ by
    have h := (hdrive.1 s hs).2.1; rwa [hψS''] at h
  have hψdiff : ∀ s ∈ Icc 0 t₁, DifferentiableAt ℝ T'.ψ s ∧ |deriv T'.ψ s| ≤ 1 :=
    fun s hs ↦ (hdrive.1 s hs).2.2.1
  have hΩabs : ∀ s ∈ Icc 0 t₁, |T'.Om0 s| ≤ 33 / 10 * σ₀ := fun s hs ↦ by
    have h := (hdrive.1 s hs).2.2.2.1; rwa [hB'.normalisation, ← hσ₀] at h
  have hstretch : ∀ s ∈ Icc 0 t₁, cC ≤ ‖T'.xiN 1 s‖ ∧ ‖T'.xiN 1 s‖ ≤ BC := fun s hs ↦ by
    have h := (hdrive.1 s hs).2.2.2.2; rwa [hψ₀'', ← hcC, ← hBC] at h
  have hsteerB : ∀ s ∈ Icc 0 t₁, |T'.ψ s| ≤ Bψ ∧ |T'.Om0 s| ≤ Bψ := fun s hs ↦
    ⟨(hψabs s hs).trans
      (by rw [hBψ]; linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 33 / 10) hσ₀pos.le]),
      (hΩabs s hs).trans (by rw [hBψ]; linarith)⟩
  obtain ⟨hjets, hGlt, hAfl⟩ := hKJ T' hB' hbase'
  obtain ⟨Rw, hRw, hbg, hkin⟩ :=
    hkinall T₀ T' c t₁ hB' hbase' hM ht₁pos ht₁Tm hrun hjets hGlt (hAfl t₁ ht₁pos.le)
    (fun s hs ↦ ⟨hψdiff s hs, (hdrive.1 s hs).2.2.2.1, (hdrive.1 s hs).2.2.2.2⟩)
  have hAf : 1 ≤ (T'.bg 1 t₁).Aflat ∧ (T'.bg 1 t₁).Aflat ≤ T'.base.A0 := by
    rw [hbase']; exact hAfl t₁ ht₁pos.le
  have hRle : 2 * max (max KX γR) (max T'.base.A0 Bψ) ≤ R := by rw [hbase', hRdef]
  have hγL' : ∀ i, 2 * γΦ ≤ Evolution.Tower.γL (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) r₀ i :=
    fun i ↦ ((hγL Te i).trans hγdef).ge
  have hγL'' : ∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) r₀ i ≤ γ :=
    fun i ↦ (hγL Te i).le
  obtain ⟨hcont, _, hmemρ, hhist, hodd⟩ :=
    base_stepFacts_aux_region T₀ T' hB₀ c t₁ ht₁pos hrun hB' hKX
    Rw hRw hkin hsteerB hAf Te R cst γ ρ r₀ hRle hcst' hγL' (hρT Te γ hγL'')
  have hxiN0 : ∀ s, ‖T'.xiN 0 s‖ = 1 := fun s ↦ by
    unfold TowerData.xiN; rw [ite_eq_left rfl];
        exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hlev : ∀ s ∈ Icc (T₀.t 0) t₁, 0 < inner ℝ (perp (T'.xiN 1 s)) (T'.xiN 0 s) := fun s hs ↦
    (hSD s (by rwa [ht₀] at hs)).2.2.2.1
  have hX0 : TowerData.entryXOf 1 = 0 := by unfold TowerData.entryXOf; simp
  have hClow : ∀ s ∈ Icc 0 t₁, -1 ≤ T'.childC 0 s := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := (hSD s hs).2.2.2.2.2.2.1 s ⟨by rw [ht₀]; exact hs.1, le_rfl⟩
    rcases lt_or_ge s (T'.manStart 1) with hlt | hge
    · have h := h1 hlt
      rw [hX0] at h
      linarith
    · exact h2 hge
  have hCcap : ∀ s ∈ Icc 0 t₁, ms ≤ s → T'.childC 0 s ≤ 7 := fun s hs hm ↦
    (hSD s hs).2.2.2.2.1 (by rw [hms']; exact hm)
  have hfree : ∀ s ∈ Icc 0 t₁, s ≤ ms → T'.childC 0 s = 0 ∧
      inner ℝ (perp (T'.xiN 1 s)) (T'.xiN 0 s) = 1 := by
    intro s hs hsm
    rw [hmsdef] at hsm
    have hsI : s ∈ Icc 0 (T₀.manStart 1) := ⟨hs.1, hsm⟩
    obtain ⟨_, hC0, hL1⟩ := hfw₀ s hsI
    have hψeq : T'.ψ s = T₀.ψ s := (hag.1 s hsm).symm
    have hXeq : T'.X 1 s = T₀.X 1 s := by
      funext x
      have htI0 : T₀.tIn 1 = 0 := htInT
      exact ((hag.2.2.1 1 le_rfl le_rfl s ⟨by rw [htI0]; exact hs.1, hsm⟩).1 x).symm
    have hxi1 : T'.xiN 1 s = T₀.xiN 1 s := by
      unfold TowerData.xiN; rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, hXeq]
    have hxi0 : T'.xiN 0 s = T₀.xiN 0 s := by
      unfold TowerData.xiN; rw [ite_eq_left rfl, ite_eq_left rfl, hψeq]
    refine ⟨?_, by rw [hxi1, hxi0]; exact hL1⟩
    have h := hC0
    unfold TowerData.childC at h ⊢
    rw [hxi1, hxi0, hψ₀'', ← hψ₀T]; exact h
  have hCabs : ∀ s ∈ Icc 0 t₁, |T'.childC 0 s| ≤ 7 := fun s hs ↦
    abs_le.2 ⟨by linarith [hClow s hs], by
      rcases le_or_gt ms s with h | h
      · exact hCcap s hs h
      · rw [(hfree s hs h.le).1]; norm_num⟩
  have hCform : ∀ s, T'.childC 0 s = ψ₀ * inner ℝ (T'.xiN 1 s) (T'.xiN 0 s) /
      inner ℝ (perp (T'.xiN 1 s)) (T'.xiN 0 s) := by
    intro s; unfold TowerData.childC; rw [hxiN0, inv_one, one_smul, hψ₀'']
  have hrel : ∀ s ∈ Icc (T₀.t 0) t₁,
      |inner ℝ (T'.xiN 1 s) (T'.xiN 0 s)| ≤ Kr * inner ℝ (perp (T'.xiN 1 s)) (T'.xiN 0 s) := by
    intro s hs
    have hs' : s ∈ Icc 0 t₁ := by rwa [ht₀] at hs
    have hL := hlev s hs
    have h7 := hCabs s hs'
    rw [hCform s, abs_div, abs_mul, abs_of_pos hψ₀pos, abs_of_pos hL, div_le_iff₀ hL] at h7
    rw [hKr, div_mul_eq_mul_div, le_div_iff₀ hψ₀pos]
    linarith
  have hnC : ∀ s ∈ Icc (T₀.t 0) t₁, cC ≤ ‖T'.xiN 1 s‖ ∧ ‖T'.xiN 1 s‖ ≤ BC := fun s hs ↦
    hstretch s (by rwa [ht₀] at hs)
  have hnP : ∀ s ∈ Icc (T₀.t 0) t₁, (1 : ℝ) ≤ ‖T'.xiN 0 s‖ ∧ ‖T'.xiN 0 s‖ ≤ 1 := fun s _ ↦
    ⟨(hxiN0 s).ge, (hxiN0 s).le⟩
  have hlevBall : ∀ s ∈ Icc (T₀.t 0) t₁,
      ∀ z ∈ closedBall (Evolution.Tower.historyOf T₀ T' 0 (1 / 80) Te s) r,
      ℓ ≤ Evolution.Tower.level (Evolution.Tower.frameOf T₀ 0 (1 / 80) Te) z :=
    stepFacts_suppliers_aux_level_of_data_of_times T₀ T' 0 (1 / 80) t₁ htm one_pos hBC0 zero_le_one
      hlev hrel hnC hnP ℓ hℓ0 hℓle r hr0 hr1 hrlev Te
  have hϖrun : 0 < T'.varpiS 0 := by rw [hϖ'']; exact hϖpos
  have hψrun : 0 < T'.psi0 1 := by rw [hψ₀'']; exact hψ₀pos
  have hψrun' : T'.psi0 1 ≤ 1 / 100 := by rw [hψ₀'']; exact hψ₀small
  have hslow_eq : ∀ u, T'.slow 0 u = T'.varpiS 0 * (u - T'.manStart (0 + 1)) := fun u ↦ by rfl
  have hso : ∀ s, T'.slow 0 (T'.ofSlow 0 s) = s := fun s ↦ by
    rw [hslow_eq]; unfold TowerData.ofSlow; field_simp; ring
  have hofs_ge : ∀ s, 0 ≤ s → ms ≤ T'.ofSlow 0 s := fun s hs ↦ by
    rw [← hms']; unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖrun.le)
  have hslow_mono : ∀ a b, a ≤ b → T'.slow 0 a ≤ T'.slow 0 b := fun a b hab ↦ by
    rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖrun.le
  have hCpost : ∀ sv, Evolution.Tower.Crossed T' 0 sv → ∀ u ∈ Icc (T'.ofSlow 0 sv) t₁,
      3 / 4 ≤ T'.childC 0 u ∧ T'.childC 0 u ≤ 7 := by
    intro sv hsv u hu
    have hofs := hofs_ge sv hsv.1.le
    have hu' : u ∈ Icc 0 t₁ := ⟨hms_pos.le.trans (hofs.trans hu.1), hu.2⟩
    have hmu : T'.manStart 1 ≤ u := by rw [hms']; exact hofs.trans hu.1
    refine ⟨?_, hCcap u hu' (hofs.trans hu.1)⟩
    have hsl : sv ≤ T'.slow 0 u := by have := hslow_mono _ _ hu.1; rwa [hso] at this
    have hfl := (hSD u hu').2.2.1 hmu ⟨sv, ⟨hsv.1.le, hsl⟩, hsv.2.2⟩
    exact (stepFacts_suppliers_aux_tan _ hψrun hψrun').trans hfl
  exact
    { boxOK := hboxOK Te hTe
      r_pos := hr0
      frameOK := stepFacts_suppliers_aux_frameOK_of_times ht₀ htm hκ (1 / 80) Te
          (by rw [ht₀]; exact hTe) hR0 hγ1 hcst0
        hr₀pos (fun i ↦ by rw [hγL]; exact hγ1) hγL''
      tk_nonneg := by rw [ht₀]
      room := hroom'
      cont := hcont
      mem := hmemρ r hr0 hrρ
      histOK := hhist
      psi0 := fun _ ↦ ⟨le_of_eq hψ₀''.symm, le_of_eq hψ₀''⟩
      varpi := fun _ ↦ ⟨le_of_eq hϖ''.symm, le_of_eq hϖ''⟩
      manStart := fun _ ↦ by rw [hms']; exact hms_pos.le
      D := ⟨c.lo, c.le⟩
      level := fun s hs z hz ↦ lt_of_lt_of_le (by change ℓ / 2 < ℓ; linarith) (hlevBall s hs z hz)
      growth := fun s _ z _ ↦ by
        unfold Evolution.Tower.growthOf
        rw [dite_eq_left
            (show (Evolution.Tower.frameOf T₀ 0 (1 / 80) (box Te).Tera).k = 0 from rfl)]
        exact one_pos
      histOdd := hodd
      steer_pos := by rw [hsteer']; positivity
      tmono := le_rfl
      svCoast := base_stepFacts_aux_svCoast T₀ T' t₁ ht₀ hSD (by rw [hms']; exact hms_pos)
          hϖrun hψrun hψrun'
      psiAtSwitch := by
        intro s _ z _
        have hAg : Evolution.Tower.AgradOf (Evolution.Tower.frameOf T₀ 0 (1 / 80) (box Te).Tera) z =
            T₀.base.A0 := by
          rfl
        rw [hAg, hsteer', hκA]
        change ψ₀ ≤ 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧
            0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ψ₀
        rw [← hψ₀def]; exact ⟨le_rfl, le_rfl⟩
      reads := by
        intro sv hsv _ s hs z hz
        have hofs := hofs_ge sv hsv.1.le
        have hS : Icc (T'.ofSlow 0 sv) t₁ ⊆ Ici (T₀.t 0) := fun u hu ↦ by
          change T₀.t 0 ≤ u; rw [ht₀]; exact hms_pos.le.trans (hofs.trans hu.1)
        have hI : ∀ u ∈ Icc (T'.ofSlow 0 sv) t₁, u ∈ Icc (T₀.t 0) t₁ := fun u hu ↦ ⟨hS hu, hu.2⟩
        have hψ1 : 0 < T'.psi0 1 ∧ T'.psi0 1 ≤ 1 := ⟨hψrun, hψrun'.trans (by norm_num)⟩
        have h := stepFacts_suppliers_aux_reads_of_data_of_times T₀ T' 0 (1 / 80) htm
            (Icc (T'.ofSlow 0 sv) t₁) hS hℓ0
          hr0 hr1 hBC0 zero_le_one hψ1 (fun u hu ↦ (hnC u (hI u hu)).2)
            (fun u hu ↦ (hnP u (hI u hu)).2)
          (hCpost sv hsv) Te (fun u hu w hw ↦ hlevBall u (hI u hu) w hw) hδ1 hδ2 s hs z hz
        exact ⟨lt_of_lt_of_le (by change (1 / 4 : ℝ) < 1 / 2; norm_num) h.1,
          lt_of_le_of_lt h.2 (by change (8 : ℝ) < 9; norm_num)⟩
      slope := by
        intro sv σv hsv hsvt hβd
        have hofs : ms ≤ T'.ofSlow 0 sv := hofs_ge sv hsv.1.le
        have hmstx : ms < T'.ofSlow 0 sv := by
          have h : (0 : ℝ) < sv / T'.varpiS 0 := div_pos hsv.1 hϖrun
          have e : T'.ofSlow 0 sv = T'.manStart 1 + sv / T'.varpiS 0 := rfl
          rw [e, ← hms']; linarith only [h]
        have htmem : T'.ofSlow 0 sv ∈ Icc 0 t₁ := ⟨hms_pos.le.trans hofs, hsvt⟩
        have htmem' : T'.ofSlow 0 sv ∈ Icc (T₀.t 0) t₁ := ⟨by rw [ht₀]; exact htmem.1, hsvt⟩
        have hM1 : 1 ≤ (T'.P 1).M := by
          rw [hM]; unfold LayerParams.M
          exact Nat.one_le_ceil_iff.2
              (by have := (Evolution.Tower.pNorm (1 / 80)).β_pos; positivity)
        obtain ⟨hψd, hψ1⟩ := hψdiff _ htmem
        have hlevt : ℓ ≤ inner ℝ (perp (T'.xiN 1 (T'.ofSlow 0 sv)))
            (T'.xiN 0 (T'.ofSlow 0 sv)) := by
          have h := hlevBall _ htmem' _ (mem_closedBall_self hr0.le)
          obtain ⟨-, -, hl, -⟩ := Evolution.Tower.historyOf_reads T₀ T' 0 (1 / 80) Te
              (T'.ofSlow 0 sv)
            (by simpa [TowerData.tIn, ht₀] using htmem.1)
              (by simpa [TowerData.tIn, ht₀] using htmem.1)
          rwa [hl] at h
        have hCval : |T'.childC 0 (T'.ofSlow 0 sv)| ≤ 7 := by
          obtain ⟨h1, h2⟩ := hCpost sv hsv _ ⟨le_rfl, hsvt⟩
          rw [abs_le]; constructor <;> linarith only [h1, h2]
        have hσ := base_stepFacts_aux_slope T' t₁ (T'.ofSlow 0 sv)
            (by rw [htIn']; exact hms_pos.trans hmstx) hsvt Rw hRw hM1
          hKD'1 hKD'ge hℓ0 hbg hψd hψ1 hlevt (hnC _ htmem').2 hψrun hψrun' hϖrun hCval rfl hβd
        rw [hϖ'', ← hKC] at hσ
        obtain ⟨hle1, hle2⟩ := abs_le.1 hσ
        change -σH ≤ σv ∧ σv ≤ σH
        rw [hσH]; exact ⟨hle1, hle2⟩ }

/-- On a base run past `t 1` with its drive records, the stirrer follows the window law of layer 1.
-/
theorem base_hold_is_window_law {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80))
    (hpart : IsPartialRun T₀ T 0 c (1 / 80) t₁) (hB : T.BaseOK) (ht₁ : T.t 1 < t₁)
    (hdrive : BaseDrive T₀ T t₁) :
    ∀ t' ∈ Icc (T.t 1) t₁, HasDerivWithinAt T.ψ (-(T.Strue 1 t')) (Icc (T.t 1) t₁) t' := by
  have hpart' := hpart
  obtain ⟨hagree, _, -, _, hkms, -, -, -, -, hsmooth, ⟨-, hdifft₁, -⟩, -, hman, hkin⟩ := hpart
  obtain ⟨hms1, hms2⟩ := hrun.tD_gt
  have hT0 : T.t 0 = T₀.t 0 := (hagree.times 0 le_rfl).1
  have ht00 : T₀.t 0 = 0 := hB₀.t_zero
  have hmst₁ : T.manStart 1 ≤ t₁ := (hms2.trans ht₁).le
  have hin := inner_coord
  have hdiff : ∀ t' ∈ Icc (0 : ℝ) t₁, DifferentiableAt ℝ T.ψ t' :=
    fun t' ht' ↦ ((hdrive.1 t' ht').2.2.1).1
  obtain ⟨-, ψref, pe, C, SD, hinit, hrefder, hexc, hCψ⟩ := hman hmst₁
  obtain ⟨ψref₀, _, -, hexc₀⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv, hbefore, hcross, -, hpe, hSD⟩ := hexc
  obtain ⟨sv₀, σv₀, hsv₀, hbefore₀, hcross₀, -, -, hSD₀⟩ := hexc₀
  have hD : (0.2 : ℝ) ≤ c.D := c.lo
  have hslow_eq : ∀ t, T.slow 0 t = T.varpiS 0 * (t - T.manStart 1) := fun t ↦ rfl
  have hϖ : 0 < T.varpiS 0 := by
    have h1 : 0 < T.slow 0 (T.t 1) := by rw [hSD₀]; linarith
    rw [hslow_eq] at h1
    rcases mul_pos_iff.1 h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · linarith
  have hψ₀pos : 0 < T.psi0 1 := by
    have h : T.varpiS 0 = T.psi0 1 * Real.sqrt (κ * T.Agrad 0 (T.manStart 1)) := rfl
    rw [h] at hϖ
    rcases mul_pos_iff.1 hϖ with ⟨h', -⟩ | ⟨-, h'⟩
    · exact h'
    · exact absurd h' (not_lt.2 (Real.sqrt_nonneg _))
  have hψ₀0 : T.psi0 1 ≠ 0 := hψ₀pos.ne'
  have hψ₀le : T.psi0 1 ≤ 0.01 := by
    have h : T.psi0 1 = 0.45 / Real.sqrt 2 * (κ * T.base.A0) ^ (-(1 / 3 : ℝ)) := by
      unfold TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1]
    rw [h, hB.normalisation]
    have hs2 : (1.4142 : ℝ) ≤ Real.sqrt 2 := by cega
    have hcube : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 46 := by cega
    have ha : 0.45 / Real.sqrt 2 ≤ 0.32 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 0.32 * (1 / 46) :=
          mul_le_mul ha hcube (by positivity) (by norm_num)
      _ ≤ 0.01 := by norm_num
  have hinv : ∀ t, T.ofSlow 0 (T.slow 0 t) = t := by
    intro t
    have hϖ' := hϖ.ne'
    unfold TowerData.varpiS at hϖ'
    unfold TowerData.ofSlow TowerData.slow TowerData.varpiS
    rw [mul_div_cancel_left₀ _ hϖ']
    ring
  have hinv' : ∀ s, T.slow 0 (T.ofSlow 0 s) = s := by
    intro s
    rw [hslow_eq]
    unfold TowerData.ofSlow
    field_simp
    ring
  have hslow_le : ∀ t t', t ≤ t' → T.slow 0 t ≤ T.slow 0 t' := fun t t' h ↦ by cas
  have hCagree : ∀ s ∈ Icc 0 (T.slow 0 t₁), C s = T.childC 0 (T.ofSlow 0 s) := by
    intro s hs
    have hlo : T.manStart 1 ≤ T.ofSlow 0 s := by
      unfold TowerData.ofSlow; have := div_nonneg hs.1 hϖ.le; linarith
    have hhi : T.ofSlow 0 s ≤ t₁ := by
      have h : T.ofSlow 0 s ≤ T.ofSlow 0 (T.slow 0 t₁) := by
        unfold TowerData.ofSlow
        have := div_le_div_of_nonneg_right hs.2 hϖ.le
        linarith
      rwa [hinv] at h
    have h := (hCψ (T.ofSlow 0 s) ⟨hlo, hhi⟩).1
    rwa [hinv'] at h
  have hsvt₁ : sv₀ ≤ T.slow 0 t₁ := by
    have hslowt := hslow_le _ _ ht₁.le
    rw [hSD₀] at hslowt
    linarith only [hslowt, hD]
  have hsv_eq : sv = sv₀ := by grind
  have hSD' : SD = T.slow 0 (T.t 1) := by rw [hSD, hsv_eq, hSD₀]
  have hpe_hold : ∀ t ∈ Icc (T.t 1) t₁, pe (T.slow 0 t) =
      Real.arctan (T.psi0 1 / T.childC 0 t) := by
    intro t ht
    have hmt : T.manStart 1 ≤ t := hms2.le.trans ht.1
    have hCt := (hCψ t ⟨hmt, ht.2⟩).1
    have hge : sv + c.D ≤ T.slow 0 t := by rw [← hSD, hSD']; exact hslow_le _ _ ht.1
    have hs0 : 0 ≤ T.slow 0 t := by linarith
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
  obtain ⟨-, hrefzero⟩ := base_drive_window T₀ T c (1 / 80) t₁ hpart' hB
  have hψe : ∀ t ∈ Icc (T.t 1) t₁, T.ψ t = Real.arctan (T.psi0 1 / T.childC 0 t) := by
    intro t ht
    have hmt : T.manStart 1 ≤ t := hms2.le.trans ht.1
    rw [(hCψ t ⟨hmt, ht.2⟩).2, hrefzero hmst₁ ψref hinit hrefder t ⟨hmt, ht.2⟩,
        zero_add, hpe_hold t ht]
  have htilt : ∀ t ∈ Icc (T.t 1) t₁, Real.tan (T.tauTilt 0 t) = -(T.xiN 0 t 0) / T.xiN 0 t 1 := by
    intro t _
    unfold TowerData.tauTilt TowerData.zc
    rw [Complex.tan_arg]
    simp
  have htan1 : ∀ t ∈ Icc (T.t 1) t₁, Real.tan (T.tauTilt 0 t) = T.psi0 1 / T.childC 0 t := by
    intro t ht
    rw [htilt t ht]
    have hx : T.xiN 0 t = frameE2 (T.ψ t) := by simp [TowerData.xiN]
    rw [hx]
    simp only [frameE2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero, zero_add,
        neg_neg, zero_ne_one]
    rw [← Real.tan_eq_sin_div_cos, hψe t ht, Real.tan_arctan]
  have hvert : ∀ t ∈ Icc (T.t 1) t₁, T.xiN 1 t 0 = 0 ∧ T.xiN 1 t 1 ≠ 0 := by
    intro t ht
    have hmt : T.manStart 1 ≤ t := hms2.le.trans ht.1
    have htI : t ∈ Icc (0 : ℝ) t₁ := ⟨by linarith [hkms, hT0, ht00], ht.2⟩
    obtain ⟨hdr, -, -, -, -⟩ := hdrive.1 t htI
    obtain ⟨-, -, hfloor, hlevel, -⟩ := hdr
    have hfl : T.psi0 1 / Real.tan (T.psi0 1) ≤ T.childC 0 t := by
      apply hfloor hmt
      refine ⟨sv₀, ⟨hsv₀.le, ?_⟩, hcross₀⟩
      have hslowt := hslow_le _ _ ht.1
      rw [hSD₀] at hslowt
      linarith only [hslowt, hD]
    have htanψ : 0 < Real.tan (T.psi0 1) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀pos (by linarith [Real.pi_gt_three])
    have hCpos : 0 < T.childC 0 t := lt_of_lt_of_le (div_pos hψ₀pos htanψ) hfl
    have hx0 : T.xiN 1 t 0 = 0 :=
      hold_is_window_law_aux_vertical (T.xiN 1 t) (T.xiN 0 t) (T.psi0 1) _ hψ₀0 hlevel
        (by unfold TowerData.childC at hCpos; exact hCpos)
        (by have h := htan1 t ht; unfold TowerData.childC at h; exact h)
        (htilt t ht)
    refine ⟨hx0, fun h1 ↦ ?_⟩
    rw [hin, (frame2D_facts_aux_perp_coord _).1,
        (frame2D_facts_aux_perp_coord _).2, hx0, h1] at hlevel
    simp at hlevel
  have h0t₁ : 0 < t₁ := by linarith [hkms, hT0, ht00, hms2]
  have hwf : (T.bg 1 t₁).WellFormed := wf_base T hB t₁ h0t₁ hsmooth hdifft₁
  obtain ⟨R, hK, -⟩ := hkin 1 le_rfl le_rfl
  have hM : 1 ≤ (T.P 1).M := BoussinesqBlowup.Evolution.reg_solOp_size_aux_M (T.P 1)
  have htrans := hasDerivWithinAt_xiN (T.bg 1 t₁) hwf (T.P 1).M hM R.Xt R.phase
  have hxiR : ∀ t ∈ Icc (T.t 0) t₁, Layer.xiN R.Xt t = T.xiN 1 t := by
    intro t ht
    have hX : Analysis.Poly.eval (R.Xt t) = T.X 1 t := funext fun x ↦ hK.X_eq t ht x
    rw [TowerData.xiN, ite_eq_right one_ne_zero, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have hD_eq : ∀ t ∈ Icc (T.t 0) t₁, (T.bg 1 t₁).D t = T.Dlt 1 t := by
    intro t ht
    change fderiv ℝ (fun x ↦ T.Ult 1 (min t t₁) x) 0 = fderiv ℝ (fun x ↦ T.Ult 1 (min t t) x) 0
    rw [min_eq_left ht.2, min_self]
  have hξ : ∀ t ∈ Icc (T.t 0) t₁, HasDerivWithinAt (T.xiN 1)
      (-(ContinuousLinearMap.adjoint (T.Dlt 1 t) (T.xiN 1 t))) (Icc (T.t 0) t₁) t := by
    intro t ht
    have h := htrans t ht
    rw [hxiR t ht, hD_eq t ht] at h
    exact h.congr_of_mem (fun s hs ↦ (hxiR s hs).symm) ht
  have hξ0 : ∀ t ∈ Icc (T.t 0) t₁, HasDerivWithinAt (fun s ↦ T.xiN 1 s 0)
      (-(ContinuousLinearMap.adjoint (T.Dlt 1 t) (T.xiN 1 t)) 0) (Icc (T.t 0) t₁) t := by
    intro t ht
    exact (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t (hξ t ht)
  have hcoord : ∀ t, (ContinuousLinearMap.adjoint (T.Dlt 1 t) (T.xiN 1 t)) 0 =
      inner ℝ (T.Dlt 1 t (e 0)) (T.xiN 1 t) := by
    intro t
    have h1 := EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ)
      (ContinuousLinearMap.adjoint (T.Dlt 1 t) (T.xiN 1 t))
    simp only [map_one, one_mul] at h1
    rw [← h1, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hshear : ∀ t ∈ Icc (T.t 1) t₁,
      -(ContinuousLinearMap.adjoint (T.Dlt 1 t) (T.xiN 1 t)) 0 = 0 → (T.Dlt 1 t (e 0)) 1 = 0 := by
    intro t ht h
    obtain ⟨hx0, hx1⟩ := hvert t ht
    rw [hcoord, hin, hx0] at h
    have : (T.Dlt 1 t (e 0)) 1 * T.xiN 1 t 1 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hx1
  have hStrue : ∀ t ∈ Icc (T.t 1) t₁, (T.Dlt 1 t (e 0)) 1 = 0 → T.Strue 1 t = -(deriv T.ψ t) := by
    intro t ht hD1
    obtain ⟨hx0, hx1⟩ := hvert t ht
    unfold TowerData.Strue
    exact hold_is_window_law_aux_strue _ _ _ hx0 hx1 hD1
  have htk1 : T.t 0 < T.t 1 := by rw [hT0]; exact hms1.trans hms2
  intro t' ht'
  have hI : t' ∈ Icc (T.t 0) t₁ := ⟨(htk1.le.trans ht'.1), ht'.2⟩
  have hsub : Icc (T.t 1) t₁ ⊆ Icc (T.t 0) t₁ := Icc_subset_Icc htk1.le le_rfl
  have hg0 : HasDerivWithinAt (fun s ↦ T.xiN 1 s 0) 0 (Icc (T.t 1) t₁) t' :=
    (hasDerivWithinAt_const t' (Icc (T.t 1) t₁) (0 : ℝ)).congr_of_mem
      (fun s hs ↦ (hvert s hs).1) ht'
  have hg1 : HasDerivWithinAt (fun s ↦ T.xiN 1 s 0)
      (-(ContinuousLinearMap.adjoint (T.Dlt 1 t') (T.xiN 1 t')) 0) (Icc (T.t 1) t₁) t' :=
        (hξ0 t' hI).mono hsub
  have heq := (uniqueDiffOn_Icc ht₁ t' ht').eq_deriv _ hg0 hg1
  have hD1 := hshear t' ht' heq.symm
  rw [hStrue t' ht' hD1, neg_neg]
  exact (hdiff t' ⟨le_trans (by rw [hT0, ht00]) hI.1, ht'.2⟩).hasDerivAt.hasDerivWithinAt

end Tower
end BoussinesqBlowup
