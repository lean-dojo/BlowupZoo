/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.OverTiltProfile
import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.Original.ReducedSystem.Prufer
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.Landing.Prefix
import CAS.CEGA

/-!
# The dressed prefix as a pre-crossing run

Bounds the excursion of the parent (`excursion_le`) and the slope of the realised over-tilt control
before and after the crossing (`dressed_pre_slope`, `dressed_post_slope`). `DressedRun` collects
the facts of a run that the dressed manoeuvre proofs use, and the dressed prefix of a stage is a
pre-crossing run of the dressed system (`dressed_prefix_is_preCrossing`). The crossing comes by
slow time `2.1` (`dressed_prefix_cross21`), after which `C` and `Φ` stay above their crossing
values and grow at bounded rates (`dressed_post_monotone`, `dressed_post_cap`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer ReducedSystem

/-- For `x ≥ 0`, `0 ≤ arctan x ≤ x`. -/
theorem excursion_le_aux_arctan (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.arctan x ∧ Real.arctan x ≤ x := by
  have h0 : 0 ≤ Real.arctan x := Real.arctan_nonneg.2 hx
  refine ⟨h0, ?_⟩
  calc Real.arctan x ≤ Real.tan (Real.arctan x) := Real.le_tan h0 (Real.arctan_lt_pi_div_two x)
    _ = x := Real.tan_arctan x

/-- For `0 < ψ0 ≤ 0.01`, a hump length `D ≤ 1.60`, an initial slope `σv ≤ 1.4112` and a child tilt
above `ψ0 / tan ψ0` after the crossing, the realised over-tilt angle `ψ0 p` stays in `[0, 1.35 ψ0]`.
-/
theorem excursion_le (ψ₀ D sv σv : ℝ) (hψ₀ : 0 < ψ₀) (hψ₀' : ψ₀ ≤ 0.01)
    (hD : 0 < D ∧ D ≤ 1.60) (C : ℝ → ℝ)
    (hσv : 0 ≤ σv ∧ σv ≤ 1.4112) (hC : ∀ s, sv ≤ s → ψ₀ / Real.tan ψ₀ ≤ C s) :
    ∀ s, 0 ≤ s → 0 ≤ ψ₀ * flatRealizedControl ψ₀ σv D sv C s ∧
      ψ₀ * flatRealizedControl ψ₀ σv D sv C s ≤ 1.35 * ψ₀ := by
  intro s _
  obtain ⟨htan, _, htanle⟩ := excursion_le_aux_tan ψ₀ hψ₀ hψ₀'
  have hpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have hCv : 0 < ψ₀ / Real.tan ψ₀ := div_pos hψ₀ htan
  have hCpos : ∀ s', sv ≤ s' → 0 < C s' := fun s' hs' ↦ hCv.trans_le (hC s' hs')
  have hratio : ∀ s', sv ≤ s' → ψ₀ / C s' ≤ Real.tan ψ₀ := by
    intro s' hs'
    calc ψ₀ / C s' ≤ ψ₀ / (ψ₀ / Real.tan ψ₀) := div_le_div_of_nonneg_left hψ₀.le hCv (hC s' hs')
      _ = Real.tan ψ₀ := by field_simp
  have hne : ψ₀ ≠ 0 := hψ₀.ne'
  unfold flatRealizedControl
  split_ifs with h1 h2
  · unfold flatControl
    obtain ⟨h0, h1'⟩ := flatRealizedControl_smooth_step_aux s
    constructor
    · positivity
    · nlinarith
  · push Not at h1
    set u := s - sv with hu
    have hu0 : 0 ≤ u := by rw [hu]; linarith
    have huD : u ≤ D := by rw [hu]; linarith
    have hc : 0 < C s := hCpos s h1.le
    have hr : ψ₀ / C s ≤ Real.tan ψ₀ := hratio s h1.le
    obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
    obtain ⟨hG0, hG1⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
    have hb0 : 0 ≤ bProfile σv D u := bProfile_nonneg hσv.1 hu0
    have hb1 : bProfile σv D u ≤ 0.3346 := by
      calc bProfile σv D u ≤ 4 * σv * D / 27 := bProfile_le_bhat hσv.1 hD.1 hu0 huD
        _ ≤ 4 * 1.4112 * 1.60 / 27 := by nlinarith
        _ ≤ 0.3346 := by norm_num
    have hh0 : 0 ≤ flatHump σv D u := by
      unfold flatHump; exact mul_nonneg hb0 (by linarith)
    have hh1 : flatHump σv D u ≤ 0.3346 := by
      unfold flatHump
      calc bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) ≤ bProfile σv D u * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hb0
        _ ≤ 0.3346 := by linarith
    set X := ψ₀ * flatBeta ψ₀ σv D u (C s) / C s with hX
    have hXeq : X = Real.tan ψ₀ * (1 - flatStep (u / u0)) +
        (ψ₀ / C s) * ((1 + flatHump σv D u) * flatStep (u / u0)) := by
      rw [hX]; unfold flatBeta; field_simp
    have hX0 : 0 ≤ X := by
      rw [hXeq]
      have : 0 ≤ ψ₀ / C s := div_nonneg hψ₀.le hc.le
      positivity
    have hX1 : X ≤ 1.3346 * Real.tan ψ₀ := by
      rw [hXeq]
      have hA : (ψ₀ / C s) * ((1 + flatHump σv D u) * flatStep (u / u0)) ≤
          Real.tan ψ₀ * ((1 + flatHump σv D u) * flatStep (u / u0)) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      have hB : Real.tan ψ₀ * ((1 + flatHump σv D u) * flatStep (u / u0)) ≤
          Real.tan ψ₀ * (1.3346 * flatStep (u / u0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hH0) htan.le
      nlinarith [mul_nonneg htan.le hH0]
    obtain ⟨ha0, ha1⟩ := excursion_le_aux_arctan X hX0
    unfold flatOverTiltControl
    rw [← hX]
    have hsimp : ψ₀ * (Real.arctan X / ψ₀) = Real.arctan X := by field_simp
    rw [hsimp]
    refine ⟨ha0, ?_⟩
    nlinarith
  · push Not at h1 h2
    have hc : 0 < C s := hCpos s h1.le
    have hr : ψ₀ / C s ≤ Real.tan ψ₀ := hratio s h1.le
    unfold holdControl
    have hsimp : ψ₀ * (Real.arctan (ψ₀ / C s) / ψ₀) = Real.arctan (ψ₀ / C s) := by field_simp
    rw [hsimp]
    constructor
    · exact Real.arctan_nonneg.2 (div_nonneg hψ₀.le hc.le)
    · calc Real.arctan (ψ₀ / C s) ≤ Real.arctan (Real.tan ψ₀) := Real.arctan_strictMono.monotone hr
        _ = ψ₀ := Real.arctan_tan (by linarith) hpi
        _ ≤ 1.35 * ψ₀ := by nlinarith

/-- The derivative of the smooth step `flatStep` lies in `[0, 2.62]`. -/
private theorem dressed_post_slope_aux_HZ (hZ : 0.007029 ≤ flatZ) (x : ℝ) :
    0 ≤ deriv flatStep x ∧ deriv flatStep x ≤ 2.62 := by
  refine ⟨ReducedSystem.flatStep_monotone.2 x, (ReducedSystem.flatStep_deriv_le x).trans ?_⟩
  have he : Real.exp (-4) ≤ 0.0184 := by cega
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- On `[0, 1]`, `x (1 - x)^2 ≤ 4/27` and `|(1 - x)(1 - 3 x)| ≤ 1`, the hump bounds. -/
private theorem dressed_post_slope_aux_hump {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x * (1 - x) ^ 2 ≤ 4 / 27 ∧ |(1 - x) * (1 - 3 * x)| ≤ 1 := by
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (1 - 3 * x)) (show 0 ≤ 4 - 3 * x by linarith)]
  · rw [abs_le]; constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- An algebraic rearrangement of the realised control divided by the tilt `C`. -/
private theorem dressed_post_slope_aux_alg {ψ₀ t C H b : ℝ} (hψ : ψ₀ ≠ 0) (hC : C ≠ 0) :
    ψ₀ * ((C * t / ψ₀) * (1 - H) + (1 + b) * H) / C =
      ψ₀ * (t / ψ₀ * (1 - H) + (1 + b) * H / C) := by
  rw [mul_div_assoc]
  congr 1
  field_simp

/-- After the crossing, away from the end of the hump, the realised over-tilt control is
differentiable with slope at most `18 + 1.4 B` when the child tilt has slope at most `B`, stays
above `ψ0 / tan ψ0` and below `7`. -/
theorem dressed_post_slope (ψ₀ σv D sv : ℝ) (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100)
    (hσ : 0 ≤ σv ∧ σv ≤ 1.42) (hD : 0 < D ∧ D ≤ 1.60) (hZ : 0.007029 ≤ flatZ)
    (Cfun : ℝ → ℝ) (s C' B : ℝ) (hs : sv < s) (hsD : s ≠ sv + D)
    (hCd : HasDerivAt Cfun C' s) (hB : |C'| ≤ B)
    (hfloor : ψ₀ / Real.tan ψ₀ ≤ Cfun s) (hcap : Cfun s ≤ 7) :
    ∃ p' : ℝ, HasDerivAt (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun) p' s ∧
    |p'| ≤ 18 + 1.4 * B := by
  have hψ01 : ψ₀ ≤ 0.01 := by norm_num at hψ1 ⊢; linarith
  obtain ⟨htanpos, htan1, htan2⟩ := excursion_le_aux_tan ψ₀ hψ hψ01
  set τ : ℝ := Real.tan ψ₀ / ψ₀ with hτ
  have hτ1 : 1 ≤ τ := by rw [hτ, le_div_iff₀ hψ]; linarith
  have hτ2 : τ ≤ 1.0001 := by rw [hτ, div_le_iff₀ hψ]; linarith
  have hm0 : 0.9999 ≤ ψ₀ / Real.tan ψ₀ := by rw [le_div_iff₀ htanpos]; linarith
  have hC1 : 0.9999 ≤ Cfun s := hm0.trans hfloor
  have hCpos : 0 < Cfun s := by linarith
  have hinvC : 1 / Cfun s ≤ τ := by
    rw [hτ, div_le_div_iff₀ hCpos hψ, one_mul]
    calc ψ₀ = ψ₀ / Real.tan ψ₀ * Real.tan ψ₀ := by field_simp
      _ ≤ Cfun s * Real.tan ψ₀ := mul_le_mul_of_nonneg_right hfloor htanpos.le
      _ = Real.tan ψ₀ * Cfun s := mul_comm _ _
  have hC2 : 0.99980001 ≤ Cfun s ^ 2 := by nlinarith
  have hC2pos : 0 < Cfun s ^ 2 := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hCne : ∀ᶠ s' in 𝓝 s, Cfun s' ≠ 0 := hCd.continuousAt.eventually_ne hCpos.ne'
  rcases lt_or_gt_of_ne hsD with hlt | hgt
  · have hu0' : 0 < s - sv := by linarith
    have huD : s - sv < D := by linarith
    set H₁ : ℝ → ℝ := fun s' ↦ flatStep ((s' - sv) / u0) with hH₁
    set H₂ : ℝ → ℝ := fun s' ↦ flatStep ((s' - sv - D + u0) / u0) with hH₂
    set bP : ℝ → ℝ := fun s' ↦ bProfile σv D (s' - sv) with hbP
    set bt : ℝ → ℝ := fun s' ↦ bP s' * (1 - H₂ s') with hbt
    set A : ℝ → ℝ := fun s' ↦ τ * (1 - H₁ s') + (1 + bt s') * H₁ s' / Cfun s' with hA
    have hsub : HasDerivAt (fun s' : ℝ ↦ s' - sv) 1 s := (hasDerivAt_id s).sub_const sv
    set dH1 : ℝ := deriv flatStep ((s - sv) / u0) * (1 / u0) with hdH1
    have hH₁d : HasDerivAt H₁ dH1 s := by
      have h :=
        (ReducedSystem.flatStep_hasDerivAt_aux ((s - sv) / u0)).differentiableAt.hasDerivAt.comp s
          (hsub.div_const u0)
      exact h
    set dH2 : ℝ := deriv flatStep ((s - sv - D + u0) / u0) * (1 / u0) with hdH2
    have hH₂d : HasDerivAt H₂ dH2 s := by
      have hsub2 : HasDerivAt (fun s' : ℝ ↦ s' - sv - D + u0) 1 s :=
        ((hsub.sub_const D).add_const u0)
      exact (ReducedSystem.flatStep_hasDerivAt_aux _).differentiableAt.hasDerivAt.comp s
          (hsub2.div_const u0)
    set dbP : ℝ := σv * ((1 - (s - sv) / D) * (1 - 3 * ((s - sv) / D))) with hdbP
    have hbPd : HasDerivAt bP dbP s := by
      have hg : HasDerivAt (fun s' : ℝ ↦ 1 - (s' - sv) / D) (-(1 / D)) s :=
        (hsub.div_const D).const_sub 1
      have h := (hsub.const_mul σv).mul (hg.mul hg)
      have e : bP = fun s' ↦ σv * (s' - sv) * ((1 - (s' - sv) / D) * (1 - (s' - sv) / D)) := by
        funext s'; simp only [hbP, bProfile, pow_two]
      rw [e]
      refine h.congr_deriv ?_
      rw [hdbP]; simp only [Pi.mul_apply]; ring
    set dbt : ℝ := dbP * (1 - H₂ s) + bP s * (-dH2) with hdbt
    have hbtd : HasDerivAt bt dbt s := hbPd.mul (hH₂d.const_sub 1)
    set dA : ℝ := τ * (-dH1) +
        ((dbt * H₁ s + (1 + bt s) * dH1) * Cfun s - (1 + bt s) * H₁ s * C') / Cfun s ^ 2
      with hdA
    have hAd : HasDerivAt A dA s := by
      have h1 : HasDerivAt (fun s' ↦ τ * (1 - H₁ s')) (τ * (-dH1)) s :=
        (hH₁d.const_sub 1).const_mul τ
      have h2 : HasDerivAt (fun s' ↦ (1 + bt s') * H₁ s') (dbt * H₁ s + (1 + bt s) * dH1) s :=
        (hbtd.const_add 1).mul hH₁d
      have h3 := h2.div hCd hCpos.ne'
      exact h1.add h3
    have hloc : ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun =ᶠ[𝓝 s] fun s' ↦
        Real.arctan (ψ₀ * A s') / ψ₀ := by
      filter_upwards [Ioo_mem_nhds hs hlt, hCne] with s' hs' hC'
      unfold ReducedSystem.flatRealizedControl
      rw [ite_eq_right (not_le.mpr hs'.1), ite_eq_left hs'.2.le]
      unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump
      simp only [hA, hbt, hbP, hH₁, hH₂, hτ]
      rw [dressed_post_slope_aux_alg hψ.ne' hC']
    set p' : ℝ := 1 / (1 + (ψ₀ * A s) ^ 2) * (ψ₀ * dA) / ψ₀ with hp'
    have hpd : HasDerivAt (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun) p' s := by
      have h := ((Real.hasDerivAt_arctan (ψ₀ * A s)).comp s (hAd.const_mul ψ₀)).div_const ψ₀
      exact h.congr_of_eventuallyEq hloc
    refine ⟨p', hpd, ?_⟩
    set C := Cfun s
    have hZ' := dressed_post_slope_aux_HZ hZ
    have hH1b : 0 ≤ H₁ s ∧ H₁ s ≤ 1 := flatRealizedControl_smooth_step_aux _
    have hH2b : 0 ≤ H₂ s ∧ H₂ s ≤ 1 := flatRealizedControl_smooth_step_aux _
    have hdH1b : 0 ≤ dH1 ∧ dH1 ≤ 13.1 := by
      obtain ⟨a, b⟩ := hZ' ((s - sv) / u0)
      have h5 : (1 : ℝ) / u0 = 5 := by unfold u0; norm_num
      rw [hdH1, h5]; constructor <;> linarith [a, b]
    have hdH2b : 0 ≤ dH2 ∧ dH2 ≤ 13.1 := by
      obtain ⟨a, b⟩ := hZ' ((s - sv - D + u0) / u0)
      have h5 : (1 : ℝ) / u0 = 5 := by unfold u0; norm_num
      rw [hdH2, h5]; constructor <;> linarith [a, b]
    have hx : 0 ≤ (s - sv) / D ∧ (s - sv) / D ≤ 1 :=
      ⟨div_nonneg hu0'.le hD.1.le, (div_le_one hD.1).2 huD.le⟩
    obtain ⟨hh1, hh2⟩ := dressed_post_slope_aux_hump hx.1 hx.2
    have hbPv : bP s = σv * D * ((s - sv) / D * (1 - (s - sv) / D) ^ 2) := by
      have hD0 : D ≠ 0 := hD.1.ne'
      simp only [hbP, bProfile]
      field_simp
    have hbPb : 0 ≤ bP s ∧ bP s ≤ 0.337 := by
      rw [hbPv]
      refine ⟨mul_nonneg (mul_nonneg hσ.1 hD.1.le) (mul_nonneg hx.1 (sq_nonneg _)), ?_⟩
      have h1 : σv * D ≤ 1.42 * 1.60 := mul_le_mul hσ.2 hD.2 hD.1.le (by norm_num)
      have h2 : σv * D * ((s - sv) / D * (1 - (s - sv) / D) ^ 2) ≤ 1.42 * 1.60 * (4 / 27) :=
        mul_le_mul h1 hh1 (by have := hx.1; positivity) (by norm_num)
      linarith
    have hdbPb : |dbP| ≤ 1.42 := by
      rw [hdbP, abs_mul, abs_of_nonneg hσ.1]
      calc σv * |(1 - (s - sv) / D) * (1 - 3 * ((s - sv) / D))| ≤
            1.42 * 1 := mul_le_mul hσ.2 hh2 (abs_nonneg _) (by norm_num)
        _ = 1.42 := by norm_num
    have hbtb : 0 ≤ bt s ∧ bt s ≤ 0.337 := by
      simp only [hbt]
      exact ⟨mul_nonneg hbPb.1 (by linarith [hH2b.2]),
        (mul_le_of_le_one_right hbPb.1 (by linarith [hH2b.1])).trans hbPb.2⟩
    have hdbtb : |dbt| ≤ 5.84 := by
      rw [hdbt]
      have h1 : |dbP * (1 - H₂ s)| ≤ 1.42 * 1 := by cega
      have h2 : |bP s * (-dH2)| ≤ 0.337 * 13.1 := by cega
      exact (abs_add_le _ _).trans (by linarith)
    have hdAeq : dA = dH1 * ((1 + bt s) / C - τ) + dbt * H₁ s / C - (1 + bt s) * H₁ s *
        C' / C ^ 2 := by
      rw [hdA]; field_simp; ring
    have h1bt : 0 ≤ 1 + bt s := by linarith [hbtb.1]
    have hT1 : |dH1 * ((1 + bt s) / C - τ)| ≤ 13.1 * 0.86 := by cega
    have hT2 : |dbt * H₁ s / C| ≤ 5.85 := by cega
    have hT3 : |(1 + bt s) * H₁ s * C' / C ^ 2| ≤ 1.338 * B := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg h1bt, abs_of_nonneg hH1b.1,
          abs_of_pos hC2pos, div_le_iff₀ hC2pos]
      have hnum : (1 + bt s) * H₁ s * |C'| ≤ 1.337 * 1 * B :=
        mul_le_mul (mul_le_mul (by linarith [hbtb.2]) hH1b.2 hH1b.1 (by norm_num)) hB
          (abs_nonneg _) (by norm_num)
      have h2 : 1.338 * B * 0.99980001 ≤ 1.338 * B * C ^ 2 :=
        mul_le_mul_of_nonneg_left hC2 (by linarith)
      linarith
    have hdAb : |dA| ≤ 18 + 1.4 * B := by
      rw [hdAeq]
      have h := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hT1 hT2)) hT3)
      linarith
    have hp'eq : p' = dA / (1 + (ψ₀ * A s) ^ 2) := by rw [hp']; field_simp
    rw [hp'eq, abs_div, abs_of_pos (show (0 : ℝ) < 1 + (ψ₀ * A s) ^ 2 by positivity)]
    exact (div_le_self (abs_nonneg _) (by linarith [sq_nonneg (ψ₀ * A s)])).trans hdAb
  · have hloc : ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun =ᶠ[𝓝 s] fun s' ↦
        Real.arctan (ψ₀ * (Cfun s')⁻¹) / ψ₀ := by
      filter_upwards [Ioi_mem_nhds hgt] with s' hs'
      unfold ReducedSystem.flatRealizedControl holdControl
      rw [ite_eq_right (by simp only [mem_Ioi] at hs'; linarith [hD.1]),
          ite_eq_right (not_le.mpr hs')]
      simp only [div_eq_mul_inv]
    set p' : ℝ := 1 / (1 + (ψ₀ * (Cfun s)⁻¹) ^ 2) * (ψ₀ * (-C' / Cfun s ^ 2)) / ψ₀
    have hpd : HasDerivAt (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun) p' s := by
      have h := ((Real.hasDerivAt_arctan _).comp s ((hCd.inv hCpos.ne').const_mul ψ₀)).div_const ψ₀
      exact h.congr_of_eventuallyEq hloc
    refine ⟨p', hpd, ?_⟩
    have hp'eq : p' = -C' / Cfun s ^ 2 / (1 + (ψ₀ * (Cfun s)⁻¹) ^ 2) := by grind
    rw [hp'eq, abs_div, abs_of_pos (show (0 : ℝ) < 1 + (ψ₀ * (Cfun s)⁻¹) ^ 2 by positivity),
        abs_div, abs_neg,
      abs_of_pos hC2pos]
    refine (div_le_self (by positivity) (by linarith [sq_nonneg (ψ₀ * (Cfun s)⁻¹)])).trans ?_
    rw [div_le_iff₀ hC2pos]
    have h2 : (18 + 1.4 * B) * 0.99980001 ≤ (18 + 1.4 * B) * Cfun s ^ 2 :=
      mul_le_mul_of_nonneg_left hC2 (by linarith)
    linarith

/-- Before the crossing the realised control is the smooth step, with slope in `[0, 2.62]`. -/
theorem dressed_pre_slope (ψ₀ σv D sv : ℝ) (hZ : 0.007029 ≤ flatZ) (Cfun : ℝ → ℝ) (s : ℝ)
    (hs : s < sv) :
    HasDerivAt (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun) (deriv flatStep s) s ∧
      0 ≤ deriv flatStep s ∧ deriv flatStep s ≤ 2.62 := by
  refine ⟨?_, dressed_post_slope_aux_HZ hZ s⟩
  have hloc : ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun =ᶠ[𝓝 s] flatStep := by
    filter_upwards [Iio_mem_nhds hs] with s' hs'
    unfold ReducedSystem.flatRealizedControl flatControl
    rw [ite_eq_left (le_of_lt hs')]
  exact (ReducedSystem.flatStep_hasDerivAt_aux s).differentiableAt.hasDerivAt.congr_of_eventuallyEq
      hloc

/-- The facts of a run of stage `k` up to `t₁` that the dressed manoeuvre proofs use, for the
strain rate `S` that turns the frame (`T'.Strue` in the plane, `T'.StrueR` in the ring). -/
structure DressedRun {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (t₁ : ℝ)
    (S : ℕ → ℝ → ℝ) : Prop where
  /-- At the manoeuvre start the child coefficient is at the entry value. -/
  childC_man : T'.manStart (k + 1) ≤ t₁ →
    T'.childC k (T'.manStart (k + 1)) = TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)
  /-- After the manoeuvre starts the run follows an excursion of the flat scheme around a reference
  angle driven by the strain. -/
  man : T'.manStart (k + 1) ≤ t₁ →
    ∃ ψref pe C : ℝ → ℝ, ∃ SD : ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(S k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      flatScheme.IsExcursion (T'.psi0 (k + 1)) c.D pe C SD ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, C (T'.slow k t') = T'.childC k t' ∧
        T'.ψ t' = ψref t' + pe (T'.slow k t'))
  /-- The stirrer stays within `π/2` of a reference angle driven by the strain. -/
  tilt : (∃ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(S k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, |T'.ψ t' - ψref t'| < Real.pi / 2) →
    T'.manStart (k + 1) ≤ t₁ → ∀ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) =
      T'.ψ (T'.manStart (k + 1)) →
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(S k t')) (Icc (T'.manStart (k + 1)) t₁) t') →
      ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, T'.tauTilt k t' = T'.ψ t' - ψref t'

/-- A planar partial run gives the dressed run facts for the planar strain rate. -/
theorem IsPartialRun.dressedRun {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ} (hk : 1 ≤ k)
    {c : ControlMember flatScheme} {βnext t₁ : ℝ} (hrun : IsPartialRun T T' k c βnext t₁)
    (Cg : ℝ → ℝ) (hS : T.State Cg k) (hwfk : (T'.bg k t₁).WellFormed) :
      DressedRun T' k c t₁ T'.Strue :=
  ⟨hrun.2.2.2.2.2.2.2.1, fun h ↦ (hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 h).2,
    fun hpe ↦ (lever_tilt_eq_excursion T T' k hk c βnext t₁ hrun Cg hS hwfk hpe).2.2.2⟩

/-- A dressed run, up to the earlier of the crossing and the time reached, is a pre-crossing run of
the dressed reduced system: its reduced state solves the dressed equation with the flat control, and
before the crossing the over-tilt stays below `1`. -/
theorem DressedRun.preCrossing {κ : ℝ} {Pr : Profiles} {T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme}
    {t₁ : ℝ} {S : ℕ → ℝ → ℝ} (hR : DressedRun T' k c t₁ S)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1))
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) <
        1) → overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (hψ₀' : T'.psi0 (k + 1) ≤ 1 / 2)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (d : ReducedSystem.Dressing) (hd1 : d.IsC1)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U)) :
    ∃ sv σv : ℝ, 0 < sv ∧
      (∀ s ∈ Icc 0 (T'.slow k U), T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1) =
        flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv (fun s' ↦ T'.childC k (T'.ofSlow k s')) s) ∧
      T'.zOf k 0 = rsInit (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
        (T'.growth (k + 1) (T'.manStart (k + 1)))
        (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1))) ∧
      (∀ s ∈ Icc 0 (min (T'.slow k U) sv),
        T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1) = flatControl s) ∧
      ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d flatControl (T'.zOf k) 0
        (min (T'.slow k U) sv) ∧
      (∀ s ∈ Ico 0 (min (T'.slow k U) sv),
        overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.zOf k s).C < 1) ∧
      (sv ≤ T'.slow k U →
        (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) <
          1) ∧ overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 ∧
        HasDerivWithinAt (fun s ↦
          overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s))) σv (Iic sv) sv ∧
        1 ≤ sv ∧ σv = ReducedSystem.dressedCoastSigma (T'.psi0 (k + 1)) d sv (T'.zOf k sv) ∧
        (∃ R : ReducedSystem.DressedPreCrossingRun (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
            (T'.growth (k + 1) (T'.manStart (k + 1)))
            (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
              T'.growth (k + 1) (T'.manStart (k + 1)))
            flatControl d, R.x = T'.zOf k ∧ R.sv = sv) ∧
        (∀ s ∈ Ioc sv (min (T'.slow k U) (sv + c.D)),
          T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1) =
            ReducedSystem.flatOverTiltControl (T'.psi0 (k + 1)) σv c.D (s - sv) (T'.zOf k s).C) ∧
        ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d
          (fun s ↦ ReducedSystem.flatOverTiltControl (T'.psi0 (k + 1)) σv c.D
            (s - sv) (T'.zOf k s).C)
            (T'.zOf k) sv
          (min (T'.slow k U) (sv + c.D))) ∧
      (T'.slow k U < sv → ∀ s ∈ Icc 0 (T'.slow k U),
        overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) < 1) := by
  have hmsU_ : (T'.manStart (k + 1)) ≤ U := hU.1
  have hUt : U ≤ t₁ := hU.2
  have hmst : (T'.manStart (k + 1)) ≤ t₁ := hmsU_.trans hUt
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - (T'.manStart (k + 1))) := fun _ ↦ rfl
  have hofs : ∀ s, T'.slow k (T'.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsof : ∀ t', T'.ofSlow k (T'.slow k t') = t' := fun t' ↦ by grind
  have hof0 : ∀ s, 0 ≤ s → (T'.manStart (k + 1)) ≤ T'.ofSlow k s := fun s hs ↦ by
    unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hofmono : Monotone (T'.ofSlow k) := fun a b hab ↦ by
    unfold TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  have hofU : ∀ s, 0 ≤ s → s ≤ T'.slow k U → T'.ofSlow k s ∈ Icc (T'.manStart (k + 1)) t₁ :=
    fun s hs hsU ↦
    ⟨hof0 s hs, by have := hofmono hsU; rw [hsof] at this; exact this.trans hUt⟩
  have hof00 : T'.ofSlow k 0 = (T'.manStart (k + 1)) := by
    unfold TowerData.ofSlow; rw [zero_div, add_zero]
  have heq8 := hR.childC_man
  obtain ⟨ψref, pe, C, SD, hψref0, hψref, hexc, hCψ⟩ := hR.man hmst
  obtain ⟨sv, σv, hpos, hlt, heq1, hslope, hpe, _⟩ := hexc
  have hCC : ∀ s, 0 ≤ s → s ≤ T'.slow k U → C s = T'.childC k (T'.ofSlow k s) := fun s hs hsU ↦ by
    grind
  have hpeBound : ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, |T'.ψ t' - ψref t'| < Real.pi / 2 := by
    intro t' ht'
    have hs0 : 0 ≤ T'.slow k t' := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [ht'.1])
    rw [(hCψ t' ht').2, add_sub_cancel_left, hpe _ hs0]
    have hpi : (T'.psi0 (k + 1)) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    unfold flatRealizedControl
    split_ifs
    · unfold flatControl
      obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux (T'.slow k t')
      rw [abs_of_nonneg (mul_nonneg hψ₀.le h0)]
      calc (T'.psi0 (k + 1)) * flatStep (T'.slow k t') ≤
            (T'.psi0 (k + 1)) * 1 := mul_le_mul_of_nonneg_left h1 hψ₀.le
        _ < Real.pi / 2 := by rw [mul_one]; exact hpi
    · unfold flatOverTiltControl
      rw [mul_div_cancel₀ _ hψ₀.ne']
      exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    · unfold holdControl
      rw [mul_div_cancel₀ _ hψ₀.ne']
      exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have htilt := hR.tilt ⟨ψref, hψref0, hψref, hpeBound⟩ hmst ψref hψref0 hψref
  have hp : ∀ s, 0 ≤ s → s ≤ T'.slow k U →
      T'.tauTilt k (T'.ofSlow k s) / (T'.psi0 (k + 1)) =
        flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv C s := by
    grind
  have hzC : ∀ s, (T'.zOf k s).C = T'.childC k (T'.ofSlow k s) := fun s ↦ rfl
  have hinit : T'.zOf k 0 =
      rsInit (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1))) := by
    unfold TowerData.zOf rsInit
    rw [hof00, heq8 hmst, sub_self, zero_div,
        mul_comm (TowerData.entryXOf (k + 1)) (T'.psi0 (k + 1)), mul_assoc]
  set m : ℝ := min (T'.slow k U) sv
  have hmU : m ≤ T'.slow k U := min_le_left _ _
  have hmsv : m ≤ sv := min_le_right _ _
  have hpflat : ∀ s ∈ Icc 0 m, T'.tauTilt k (T'.ofSlow k s) / (T'.psi0 (k + 1)) =
      flatControl s := by
    intro s hs
    rw [hp s hs.1 (hs.2.trans hmU)]
    unfold flatRealizedControl; rw [ite_eq_left (hs.2.trans hmsv)]
  obtain ⟨hzc, hzd⟩ := hsol
  have hsolFlat : SolvesDressedRs (T'.psi0 (k + 1)) d flatControl (T'.zOf k) 0 m := by
    refine ⟨hzc.mono (Icc_subset_Icc_right hmU), fun s hs ↦ ?_⟩
    have h := hzd s ⟨hs.1, hs.2.trans_le hmU⟩
    have h' : HasDerivAt (T'.zOf k)
        (dressedRsField (T'.psi0 (k + 1)) d s
          (T'.tauTilt k (T'.ofSlow k s) / (T'.psi0 (k + 1))) (T'.zOf k s)) s := h
    rwa [hpflat s ⟨hs.1.le, hs.2.le⟩] at h'
  have hbeforeM : ∀ s ∈ Ico 0 m, overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.zOf k s).C < 1 := by
    grind
  have hpreal : ∀ s ∈ Icc 0 (T'.slow k U), T'.tauTilt k (T'.ofSlow k s) / (T'.psi0 (k + 1)) =
      flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv (fun s' ↦
        T'.childC k (T'.ofSlow k s')) s := by
    intro s hs
    rw [hp s hs.1 hs.2]
    unfold flatRealizedControl
    rw [hCC s hs.1 hs.2]
  refine ⟨sv, σv, hpos, hpreal, hinit, hpflat, hsolFlat, hbeforeM, fun hsvU ↦
      ?_, fun hUsv s hs ↦ ?_⟩
  swap
  · rw [← hCC s hs.1 hs.2]; exact hlt s ⟨hs.1, hs.2.trans_lt hUsv⟩
  have hmeq : m = sv := min_eq_right hsvU
  have hsvt : T'.ofSlow k sv ≤ t₁ := (hofU sv hpos.le hsvU).2
  have hbefore : ∀ s ∈ Ico 0 sv,
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) < 1 := by
    grind
  have hcross : overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 := by
    grind
  have hagree : ∀ s ∈ Iic sv, overTilt (T'.psi0 (k + 1)) (flatControl s) (C s) =
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) := by
    intro s hs
    rcases le_or_gt s 0 with h0 | h0
    · have hfs : flatControl s = 0 := by unfold flatControl; exact flatStep_of_nonpos s h0
      unfold overTilt; rw [hfs]; simp
    · rw [hCC s h0.le (le_trans hs hsvU)]
  have hslopeRun : HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s))) σv (Iic sv) sv :=
    hslope.congr (fun s hs ↦ (hagree s hs).symm) (hagree sv self_mem_Iic).symm
  have hsv1 : 1 ≤ sv := hsvc sv hpos hbefore hcross hsvt
  set Cf : ℝ → ℝ := fun s ↦ (T'.zOf k s).C
  have hCd : ∀ s ∈ Ioo 0 (T'.slow k U),
      HasDerivAt Cf ((T'.zOf k s).Φ + d.η s (T'.zOf k s).C) s := by
    intro s hs
    exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s (hzd s hs)
  have hηc : Continuous (fun q : ℝ × ℝ ↦ d.η q.1 q.2) := by
    unfold Dressing.η
    exact ((hd1.2.2.2.1.continuous.comp continuous_fst).mul continuous_snd).add
      (hd1.2.2.2.2.continuous.comp continuous_fst)
  have hgc : ContinuousOn (fun s ↦ (T'.zOf k s).Φ + d.η s (T'.zOf k s).C)
      (Icc 0 (T'.slow k U)) := by
    have hΦ : ContinuousOn (fun s ↦ (T'.zOf k s).Φ) (Icc 0 (T'.slow k U)) :=
      (continuous_apply 1).comp_continuousOn hzc
    have hC0 : ContinuousOn (fun s ↦ (T'.zOf k s).C) (Icc 0 (T'.slow k U)) :=
      (continuous_apply 0).comp_continuousOn hzc
    exact hΦ.add (hηc.comp_continuousOn (continuousOn_id.prodMk hC0))
  have hCwithin : HasDerivWithinAt Cf ((T'.zOf k sv).Φ + d.η sv (T'.zOf k sv).C) (Iic sv) sv := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 sv) ?_ ?_ (Ioo_mem_nhdsLT hpos) ?_
    · exact fun s hs ↦ (hCd s ⟨hs.1, hs.2.trans_le hsvU⟩).differentiableAt.differentiableWithinAt
    · exact (((continuous_apply 0).comp_continuousOn hzc).continuousWithinAt ⟨hpos.le, hsvU⟩).mono
        (fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hsvU⟩)
    · have hcw : ContinuousWithinAt (fun s ↦ (T'.zOf k s).Φ + d.η s (T'.zOf k s).C) (Ioo 0 sv) sv :=
        ((hgc sv ⟨hpos.le, hsvU⟩).mono (fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hsvU⟩))
      have hlim := hcw.tendsto
      rw [nhdsWithin_Ioo_eq_nhdsLT hpos] at hlim
      refine hlim.congr' (eventually_of_mem (Ioo_mem_nhdsLT hpos) fun s hs ↦ ?_)
      exact ((hCd s ⟨hs.1, hs.2.trans_le hsvU⟩).deriv).symm
  have hH1 : flatStep sv = 1 := flatStep_of_one_le sv hsv1
  have hH' : deriv flatStep sv = 0 := by
    have hcl : IsClosed {x : ℝ | deriv flatStep x = 0} :=
      isClosed_eq (flatStep_contDiff.continuous_deriv (by simp)) continuous_const
    have hsub : Ioi (1 : ℝ) ⊆ {x : ℝ | deriv flatStep x = 0} := fun x hx ↦ by
      have hev : flatStep =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun s' hs' ↦
          flatStep_of_one_le s' (le_of_lt hs')
      change deriv flatStep x = 0
      rw [hev.deriv_eq, deriv_const]
    have hmem : sv ∈ closure (Ioi (1 : ℝ)) := by rw [closure_Ioi]; exact hsv1
    exact closure_minimal hsub hcl hmem
  have hgd : HasDerivAt (fun s ↦
      Real.tan ((T'.psi0 (k + 1)) * flatControl s) / (T'.psi0 (k + 1))) 0 sv := by
    have hfs : HasDerivAt flatStep 0 sv := by
      rw [← hH']; exact (flatStep_contDiff.differentiable (by simp) sv).hasDerivAt
    have hin : HasDerivAt (fun s ↦ (T'.psi0 (k + 1)) * flatControl s) 0 sv := by
      unfold flatControl; simpa using hfs.const_mul (T'.psi0 (k + 1))
    have hcos : Real.cos ((T'.psi0 (k + 1)) * flatControl sv) ≠ 0 := by
      unfold flatControl; rw [hH1, mul_one]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],
          by linarith [Real.pi_gt_three]⟩).ne'
    have htan := (Real.hasDerivAt_tan hcos).comp sv hin
    simpa using htan.div_const (T'.psi0 (k + 1))
  have hβ' : HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)))
      (((T'.zOf k sv).Φ + d.η sv (T'.zOf k sv).C) *
        (Real.tan ((T'.psi0 (k + 1)) * flatControl sv) / (T'.psi0 (k + 1))) +
        Cf sv * 0) (Iic sv) sv := by
    have h := hCwithin.mul hgd.hasDerivWithinAt
    refine h.congr (fun s _ ↦ ?_) ?_
    · change T'.childC k (T'.ofSlow k s) * Real.tan ((T'.psi0 (k + 1)) * flatControl s) /
          (T'.psi0 (k + 1)) = _
      rw [mul_div_assoc]; rfl
    · change T'.childC k (T'.ofSlow k sv) * Real.tan ((T'.psi0 (k + 1)) * flatControl sv) /
          (T'.psi0 (k + 1)) = _
      rw [mul_div_assoc]; rfl
  have hσ : σv = dressedCoastSigma (T'.psi0 (k + 1)) d sv (T'.zOf k sv) := by
    have := (uniqueDiffWithinAt_Iic sv).eq_deriv _ hslopeRun hβ'
    rw [this]; unfold dressedCoastSigma flatControl; rw [hH1, mul_one, mul_zero,
        add_zero, mul_div_assoc]
  have hsolSv : SolvesDressedRs (T'.psi0 (k + 1)) d flatControl (T'.zOf k) 0 sv := by
    rw [← hmeq]; exact hsolFlat
  have hΘne : T'.growth (k + 1) (T'.manStart (k + 1)) ≠ 0 := hΘ₀.ne'
  let R : DressedPreCrossingRun (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1))) flatControl d :=
    { x := T'.zOf k, sv := sv, Θ₀_pos := hΘ₀, sv_pos := hpos, solves := hsolSv,
      init := by rw [div_mul_cancel₀ _ hΘne]; exact hinit,
      before := fun s hs ↦ by rw [hzC, ← hCC s hs.1 (hs.2.le.trans hsvU)]; exact hlt s hs,
      crossing := by rw [hzC, ← hCC sv hpos.le hsvU]; exact heq1 }
  set m' : ℝ := min (T'.slow k U) (sv + c.D)
  have hpOT : ∀ s ∈ Ioc sv m', T'.tauTilt k (T'.ofSlow k s) / (T'.psi0 (k + 1)) =
      flatOverTiltControl (T'.psi0 (k + 1)) σv c.D (s - sv) (T'.zOf k s).C := by
    intro s hs
    have hsU : s ≤ T'.slow k U := hs.2.trans (min_le_left _ _)
    rw [hp s (hpos.le.trans hs.1.le) hsU]
    unfold flatRealizedControl
    rw [ite_eq_right (not_le.2 hs.1), ite_eq_left (hs.2.trans (min_le_right _ _)), hzC,
        hCC s (hpos.le.trans hs.1.le) hsU]
  have hsolOT : SolvesDressedRs (T'.psi0 (k + 1)) d
      (fun s ↦ flatOverTiltControl (T'.psi0 (k + 1)) σv c.D (s - sv) (T'.zOf k s).C)
        (T'.zOf k) sv m' := by
    refine ⟨hzc.mono (Icc_subset_Icc hpos.le (min_le_left _ _)), fun s hs ↦ ?_⟩
    have h' : HasDerivAt (T'.zOf k) (dressedRsField (T'.psi0 (k + 1)) d s
        (T'.tauTilt k (T'.ofSlow k s) / (T'.psi0 (k + 1))) (T'.zOf k s)) s :=
      hzd s ⟨hpos.trans hs.1, hs.2.trans_le (min_le_left _ _)⟩
    rwa [hpOT s ⟨hs.1, hs.2.le⟩] at h'
  exact ⟨hbefore, hcross, hslopeRun, hsv1, hσ, ⟨R, rfl, rfl⟩, hpOT, hsolOT⟩

/-- The dressed prefix of a partial stage run is a pre-crossing run of the dressed system. -/
theorem dressed_prefix_is_preCrossing {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (Cg : ℝ → ℝ) (hS : T.State Cg k) (hwfk : (T'.bg k t₁).WellFormed)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1))
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) <
        1) → overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (hψ₀' : T'.psi0 (k + 1) ≤ 1 / 2)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (d : ReducedSystem.Dressing) (hd1 : d.IsC1)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U)) :
    ∃ sv σv : ℝ, 0 < sv ∧
      (∀ s ∈ Icc 0 (T'.slow k U), T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1) =
        flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv (fun s' ↦ T'.childC k (T'.ofSlow k s')) s) ∧
      T'.zOf k 0 = rsInit (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
        (T'.growth (k + 1) (T'.manStart (k + 1)))
        (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1))) ∧
      (∀ s ∈ Icc 0 (min (T'.slow k U) sv),
        T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1) = flatControl s) ∧
      ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d flatControl (T'.zOf k) 0
        (min (T'.slow k U) sv) ∧
      (∀ s ∈ Ico 0 (min (T'.slow k U) sv),
        overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.zOf k s).C < 1) ∧
      (sv ≤ T'.slow k U →
        (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) <
          1) ∧ overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 ∧
        HasDerivWithinAt (fun s ↦
          overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s))) σv (Iic sv) sv ∧
        1 ≤ sv ∧ σv = ReducedSystem.dressedCoastSigma (T'.psi0 (k + 1)) d sv (T'.zOf k sv) ∧
        (∃ R : ReducedSystem.DressedPreCrossingRun (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
            (T'.growth (k + 1) (T'.manStart (k + 1)))
            (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
              T'.growth (k + 1) (T'.manStart (k + 1)))
            flatControl d, R.x = T'.zOf k ∧ R.sv = sv) ∧
        (∀ s ∈ Ioc sv (min (T'.slow k U) (sv + c.D)),
          T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1) =
            ReducedSystem.flatOverTiltControl (T'.psi0 (k + 1)) σv c.D (s - sv) (T'.zOf k s).C) ∧
        ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d
          (fun s ↦ ReducedSystem.flatOverTiltControl (T'.psi0 (k + 1)) σv c.D
            (s - sv) (T'.zOf k s).C)
            (T'.zOf k) sv
          (min (T'.slow k U) (sv + c.D))) ∧
      (T'.slow k U < sv → ∀ s ∈ Icc 0 (T'.slow k U),
        overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) < 1) :=
  (hrun.dressedRun hk Cg hS hwfk).preCrossing hϖ hψ₀ hΘ₀ hsvc hψ₀' U hU d hd1 hsol

/-- For `0 < ψ0 ≤ 1/100` and `h ∈ [0, 1]`, `sin (ψ0 h) / ψ0 ≥ 0.99997 h`. -/
private theorem dressed_prefix_cross21_aux_sin {ψ₀ h : ℝ} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0.99997 * h ≤ Real.sin (ψ₀ * h) / ψ₀ := by
  rcases eq_or_lt_of_le h0 with heq | hpos
  · rw [← heq]; simp
  · have hx0 : 0 < ψ₀ * h := mul_pos hψ hpos
    have hs := Real.sin_gt_sub_cube hx0
    rw [le_div_iff₀ hψ]
    have : (ψ₀ * h) ^ 3 / 6 ≤ 0.00003 * (h * ψ₀) := by
      have hh2 : (ψ₀ * h) ^ 2 ≤ (1 / 100) ^ 2 := by cega
      nlinarith
    nlinarith

/-- A dressed trajectory from a box point whose over-tilt stays below `1` on `[0, T]` has `T ≤ 2.1`,
so the crossing comes by slow time `2.1`. -/
theorem dressed_prefix_cross21 {ψ₀ c₀ Θ₀ w T : ℝ} {d : ReducedSystem.Dressing} {g : ℝ → St}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hc₀ : 0 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ 1 / 100) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (hg0 : g 0 = rsInit ψ₀ c₀ Θ₀ (w * Θ₀)) (hgc : ContinuousOn g (Icc 0 T))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt g (ReducedSystem.dressedRsField ψ₀ d t (flatControl t) (g t)) t)
    (hunc : ∀ s ∈ Icc 0 T, overTilt ψ₀ (flatControl s) (g s).C < 1) : T ≤ 2.1 := by
  by_contra hT
  push Not at hT
  set T' : ℝ := 2.1
  have hsub : Icc (0 : ℝ) T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT.le
  have hgc' : ContinuousOn g (Icc 0 T') := hgc.mono hsub
  have hgd' : ∀ t ∈ Ioo (0 : ℝ) T',
      HasDerivAt g (ReducedSystem.dressedRsField ψ₀ d t (flatControl t) (g t)) t :=
    fun t ht ↦ hgd t ⟨ht.1, ht.2.trans hT⟩
  obtain ⟨-, hΦ0, _, henv, -, hcoast⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed_env_aux hψ hψ' hc₀ heps hΛ hη
    (by norm_num : (1 : ℝ) ≤ T') (by norm_num : T' ≤ 4) hg0 hgc' hgd'
  obtain ⟨_, hτ1, -, hk1, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψ hψ'
  have hCc : ContinuousOn (fun s ↦ (g s).C) (Icc 0 T') :=
    (continuous_apply 0).comp_continuousOn hgc'
  have hΦc : ContinuousOn (fun s ↦ (g s).Φ) (Icc 0 T') :=
    (continuous_apply 1).comp_continuousOn hgc'
  have hCd : ∀ t ∈ Ioo (0 : ℝ) T',
      HasDerivAt (fun s ↦ (g s).C) ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd' t ht)) 0).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).1
  have hΦd : ∀ t ∈ Ioo (0 : ℝ) T', HasDerivAt (fun s ↦ (g s).Φ)
      ((1 + d.ε₁ t) * (Real.sin (ψ₀ * flatStep t) / ψ₀)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd' t ht)) 1).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.1
  have hHc : Continuous flatStep := ReducedSystem.flatStep_contDiff.continuous
  obtain ⟨h1c, -, -, -, -⟩ := hd
  have hfc : Continuous fun s ↦ (1 + d.ε₁ s) * (Real.sin (ψ₀ * flatStep s) / ψ₀) :=
    (continuous_const.add h1c.continuous).mul
      ((Real.continuous_sin.comp (continuous_const.mul hHc)).div_const _)
  have hftc : ∫ s in (0 : ℝ)..1, (1 + d.ε₁ s) * (Real.sin (ψ₀ * flatStep s) / ψ₀) =
      (g 1).Φ - (g 0).Φ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hΦc.mono (Icc_subset_Icc le_rfl (by norm_num)))
      (fun s hs ↦ hΦd s ⟨hs.1, lt_of_lt_of_le hs.2 (by norm_num)⟩) (hfc.intervalIntegrable _ _)
  have hpt : ∀ s, 0.9984 * flatStep s ≤ (1 + d.ε₁ s) * (Real.sin (ψ₀ * flatStep s) / ψ₀) := by
    intro s
    have hε := abs_le.mp (heps s).1
    obtain ⟨hs0, hs1⟩ := flatRealizedControl_smooth_step_aux s
    have hsin := dressed_prefix_cross21_aux_sin hψ hψ' hs0 hs1
    calc 0.9984 * flatStep s ≤ (1 - 0.0015) * (0.99997 * flatStep s) := by nlinarith
      _ ≤ (1 + d.ε₁ s) * (Real.sin (ψ₀ * flatStep s) / ψ₀) :=
        mul_le_mul (by linarith) hsin (by nlinarith) (by linarith)
  have hΦ1 : 0.4992 ≤ (g 1).Φ := by
    have hmono : ∫ s in (0 : ℝ)..1, 0.9984 * flatStep s ≤
        ∫ s in (0 : ℝ)..1, (1 + d.ε₁ s) * (Real.sin (ψ₀ * flatStep s) / ψ₀) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul hHc).intervalIntegrable _ _)
        (hfc.intervalIntegrable _ _) (fun s _ ↦ hpt s)
    rw [intervalIntegral.integral_const_mul, ReducedSystem.flatStep_integral, hftc, hΦ0] at hmono
    linarith
  have hCabs : ∀ t ∈ Icc (1 : ℝ) T', |(g t).C| ≤ 1 := by
    intro t ht
    have ht0 : t ∈ Icc (0 : ℝ) T' := ⟨zero_le_one.trans ht.1, ht.2⟩
    have hlo := (henv t ht0).2.2.1
    have hun := hunc t (hsub ht0)
    unfold overTilt at hun
    rw [show flatControl t = flatStep t from rfl,
        ReducedSystem.flatStep_of_one_le t ht.1, mul_one] at hun
    rw [abs_le]; constructor
    · have : t ≤ 2.1 := ht.2; nlinarith [hc₀.1]
    · by_contra hC; push Not at hC
      have h11 := mul_le_mul hC.le hτ1 (by norm_num) (by linarith)
      rw [one_mul, mul_div_assoc'] at h11
      linarith
  set a : ℝ := (g 1).Φ - 0.00232 with ha
  set b : ℝ := 0.9985 * (Real.sin ψ₀ / ψ₀) with hb
  have hC'lb : ∀ t ∈ Ioo (1 : ℝ) T', a + b * (t - 1) ≤ (g t).Φ + (d.Λ t * (g t).C + d.ηadd t) := by
    intro t ht
    have htI : t ∈ Icc (1 : ℝ) T' := ⟨ht.1.le, ht.2.le⟩
    have hΦt := (hcoast t htI).1
    have hC1 := hCabs t htI
    have hΛt := abs_le.mp (hΛ t); have hηt := abs_le.mp (hη t)
    have hprod : |d.Λ t * (g t).C| ≤ 0.00032 := by cega
    have hprod' := abs_le.mp hprod
    have ha' : a = (g 1).Φ - 0.00232 := ha
    have hb' : b = 0.9985 * (Real.sin ψ₀ / ψ₀) := hb
    nlinarith [hprod'.1, hηt.1, hΦt, ha', hb']
  set F : ℝ → ℝ := fun t ↦ (g t).C - ((g 1).C + a * (t - 1) + b * (t - 1) ^ 2 / 2) with hF
  have hpoly : Continuous (fun t : ℝ ↦ (g 1).C + a * (t - 1) + b * (t - 1) ^ 2 / 2) := by fun_prop
  have hFc : ContinuousOn F (Icc 1 T') :=
    (hCc.mono (Icc_subset_Icc zero_le_one le_rfl)).sub hpoly.continuousOn
  have hFd : ∀ t ∈ Ioo (1 : ℝ) T',
      HasDerivAt F (((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) - (a + b * (t - 1))) t := by
    intro t ht
    have h1 := hCd t ⟨zero_lt_one.trans ht.1, ht.2⟩
    have h2 : HasDerivAt (fun t ↦ (g 1).C + a * (t - 1) + b * (t - 1) ^ 2 / 2)
        (a + b * (t - 1)) t := by
      have hl : HasDerivAt (fun t : ℝ ↦ t - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have := ((hl.const_mul a).const_add ((g 1).C)).add ((hl.pow 2).const_mul b |>.div_const 2)
      refine this.congr_deriv ?_
      simp; ring
    exact h1.sub h2
  have hFmono : MonotoneOn F (Icc 1 T') :=
    monotoneOn_of_deriv_nonneg (convex_Icc 1 T') hFc
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hFd t ht).differentiableAt.differentiableWithinAt) (by
      intro t ht
      rw [interior_Icc] at ht
      rw [(hFd t ht).deriv]
      linarith [hC'lb t ht])
  have hF1 : F 1 = 0 := by rw [hF]; simp
  have hF21 : 0 ≤ F T' := by
    rw [← hF1]; exact hFmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hC1lb : -0.01 ≤ (g 1).C := by
    have hlo := (henv 1 ⟨zero_le_one, by norm_num⟩).2.2.1
    linarith only [hlo, hc₀.1]
  have hC21 : 1.14 ≤ (g T').C := by
    rw [hF, ha, hb] at hF21
    norm_num [T'] at hF21 ⊢
    linarith only [hF21, hC1lb, hΦ1, hk1]
  have hun := hunc T' (hsub ⟨by norm_num, le_rfl⟩)
  unfold overTilt at hun
  rw [show flatControl T' = flatStep T' from rfl, ReducedSystem.flatStep_of_one_le T' (by norm_num),
      mul_one, mul_div_assoc] at hun
  nlinarith [hτ1]

/-- After the crossing, a dressed trajectory that starts with `0 < C ≤ 1` and `Φ ≥ 1` keeps `C` and
`Φ` at least their crossing values. -/
theorem dressed_post_monotone (ψ₀ σv D sv S : ℝ) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 2) (hσ : 0 ≤ σv)
    (d : ReducedSystem.Dressing)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (xv : St) (hC : 0 < xv.C) (hC' : xv.C ≤ 1) (hΦ : 1 ≤ xv.Φ) (y : ℝ → St) (hy0 : y sv = xv)
    (hyc : ContinuousOn y (Icc sv S)) (Cfun : ℝ → ℝ) (hCfun : ∀ s ∈ Icc sv S, Cfun s = (y s).C)
    (hyd : ∀ s ∈ Ioo sv S, HasDerivAt y
      (ReducedSystem.dressedRsField ψ₀ d s
        (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun s) (y s)) s) :
    ∀ s ∈ Icc sv S, xv.C ≤ (y s).C ∧ xv.Φ ≤ (y s).Φ := by
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv S) := (continuous_apply 0).comp_continuousOn hyc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv S) := (continuous_apply 1).comp_continuousOn hyc
  have hCd : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).C) ((y t).Φ + d.η t (y t).C) t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 0
  have hΦd : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).Φ)
      ((1 + d.ε₁ t) * (Real.sin (ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t) / ψ₀))
        t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 1
  have hpnn : ∀ t, sv < t → t ≤ S → 0 ≤ (y t).C →
      0 ≤ ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t ∧
      ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t < Real.pi / 2 := by
    intro t ht htS hCt
    have hCf : Cfun t = (y t).C := hCfun t ⟨ht.le, htS⟩
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (not_le.2 ht)]
    split_ifs with h2
    · unfold ReducedSystem.flatOverTiltControl
      rw [mul_div_cancel₀ _ hψ.ne', hCf]
      refine ⟨Real.arctan_nonneg.2 (div_nonneg (mul_nonneg hψ.le ?_) hCt),
          Real.arctan_lt_pi_div_two _⟩
      exact flatRealizedControl_smooth_beta_aux (D := D) hψ hψ' hσ (by linarith) hCt
    · unfold holdControl
      rw [mul_div_cancel₀ _ hψ.ne', hCf]
      exact ⟨Real.arctan_nonneg.2 (div_nonneg hψ.le hCt), Real.arctan_lt_pi_div_two _⟩
  set Sset : Set ℝ := {t | xv.C ≤ (y t).C ∧ xv.Φ ≤ (y t).Φ} with hS_def
  have hclosed : IsClosed (Sset ∩ Icc sv S) := by
    have h1 := hCc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := xv.C))
    have h2 := hΦc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := xv.Φ))
    have : Sset ∩ Icc sv S = (Icc sv S ∩ (fun s ↦ (y s).C) ⁻¹' Ici xv.C) ∩
        (Icc sv S ∩ (fun s ↦ (y s).Φ) ⁻¹' Ici xv.Φ) := by
      grind
    rw [this]; exact h1.inter h2
  have hsv : sv ∈ Sset := by simp only [hS_def, mem_ofPred_eq, hy0]; exact ⟨le_rfl, le_rfl⟩
  have key : Icc sv S ⊆ Sset := by
    refine hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hsv ?_
    intro t ht hhist
    have htS : t ∈ Sset := hhist (right_mem_Icc.mpr ht.1)
    have htI : t ∈ Icc sv S := ⟨ht.1, ht.2.le⟩
    obtain ⟨hCt, hΦt⟩ := htS
    obtain ⟨δ, hδ, hδy⟩ := Metric.continuousWithinAt_iff.mp (hyc t htI) (1 / 2) (by norm_num)
    set δ' := min (δ / 2) ((S - t) / 2)
    have hδ'pos : 0 < δ' := lt_min (by linarith) (by linarith [ht.2])
    have hδ'1 : δ' ≤ δ / 2 := min_le_left _ _
    have hδ'2 : δ' ≤ (S - t) / 2 := min_le_right _ _
    have hsubI : Icc t (t + δ') ⊆ Icc sv S := fun u hu ↦ ⟨ht.1.trans hu.1, by linarith [hu.2]⟩
    have hsubO : Ioo t (t + δ') ⊆ Ioo sv S :=
      fun u hu ↦ ⟨lt_of_le_of_lt ht.1 hu.1, by linarith [hu.2]⟩
    have hnear : ∀ u ∈ Icc t (t + δ'), |(y u).C - (y t).C| < 1 / 2 ∧
        |(y u).Φ - (y t).Φ| < 1 / 2 := by
      intro u hu
      have hdist : dist (y u) (y t) < 1 / 2 := by
        refine hδy (hsubI hu) ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
      exact ⟨lt_of_le_of_lt (by rw [← Real.dist_eq]; exact dist_le_pi_dist (y u) (y t) 0) hdist,
        lt_of_le_of_lt (by rw [← Real.dist_eq]; exact dist_le_pi_dist (y u) (y t) 1) hdist⟩
    have hCge : ∀ u ∈ Icc t (t + δ'), xv.C ≤ (y u).C := by
      rcases le_or_gt ((y t).C) 2 with hsmall | hbig
      · have hmono : MonotoneOn (fun s ↦ (y s).C) (Icc t (t + δ')) := by
          refine ReducedSystem.monotoneOn_of_hasDerivAt_nonneg (hCc.mono hsubI)
              (fun u hu ↦ hCd u (hsubO hu)) ?_
          intro u hu
          obtain ⟨h1, h2⟩ := hnear u ⟨hu.1.le, hu.2.le⟩
          have hΦu : 1 / 2 ≤ (y u).Φ := by
            have := (abs_lt.mp h2).1; linarith
          have hCu : |(y u).C| ≤ 5 / 2 := by
            have := abs_lt.mp h1; rw [abs_le]; constructor <;> linarith
          have hprod : |d.Λ u * (y u).C| ≤ 0.00032 * (5 / 2) := by
            rw [abs_mul]; exact mul_le_mul (hΛ u) hCu (abs_nonneg _) (by norm_num)
          have := neg_abs_le (d.Λ u * (y u).C)
          have := neg_abs_le (d.ηadd u)
          have := hη u
          change 0 ≤ (y u).Φ + d.η u (y u).C
          unfold ReducedSystem.Dressing.η
          linarith
        intro u hu
        exact hCt.trans (hmono (left_mem_Icc.mpr (by linarith)) hu hu.1)
      · intro u hu
        have := (abs_lt.mp (hnear u hu).1).1
        linarith
    have hΦmono : MonotoneOn (fun s ↦ (y s).Φ) (Icc t (t + δ')) := by
      refine ReducedSystem.monotoneOn_of_hasDerivAt_nonneg (hΦc.mono hsubI)
          (fun u hu ↦ hΦd u (hsubO hu)) ?_
      intro u hu
      have hCu : 0 ≤ (y u).C := hC.le.trans (hCge u ⟨hu.1.le, hu.2.le⟩)
      obtain ⟨hp0, hp1⟩ := hpnn u (hsubO hu).1 (hsubO hu).2.le hCu
      have hε : 0 ≤ 1 + d.ε₁ u := by have := (abs_le.mp (heps u).1).1; linarith
      exact mul_nonneg hε (div_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi hp0 (by linarith [Real.pi_pos])) hψ.le)
    have hΦge : ∀ u ∈ Icc t (t + δ'), xv.Φ ≤ (y u).Φ := fun u hu ↦
      hΦt.trans (hΦmono (left_mem_Icc.mpr (by linarith)) hu hu.1)
    rw [mem_nhdsGT_iff_exists_Ioc_subset]
    exact ⟨t + δ', by simp only [mem_Ioi]; linarith, fun u hu ↦
        ⟨hCge u ⟨hu.1.le, hu.2⟩, hΦge u ⟨hu.1.le, hu.2⟩⟩⟩
  intro s hs
  exact key hs

/-- After the crossing, with `C` above the floor and at most `7`, `Φ` grows at most at rate `1.353`
and `C` at most quadratically in the elapsed slow time. -/
theorem dressed_post_cap (ψ₀ σv D sv S : ℝ) (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 0.01)
    (hσ : 0 ≤ σv ∧ σv ≤ 1.4112)
    (hD : 0 < D ∧ D ≤ 1.60) (hsv : 0 < sv) (hS : sv < S) (d : ReducedSystem.Dressing)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (y : ℝ → St) (hyc : ContinuousOn y (Icc sv S)) (Cfun : ℝ → ℝ)
    (hCfun : ∀ s ∈ Icc sv S, Cfun s = (y s).C)
    (hyd : ∀ s ∈ Ioo sv S, HasDerivAt y
      (ReducedSystem.dressedRsField ψ₀ d s
        (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun s) (y s)) s)
    (hfloor : ∀ s ∈ Icc sv S, ψ₀ / Real.tan ψ₀ ≤ (y s).C) (hcap : ∀ s ∈ Icc sv S, |(y s).C| ≤ 7) :
    ∀ s ∈ Icc sv S, (y s).Φ ≤ (y sv).Φ + 1.353 * (s - sv) ∧
      (y s).C ≤ (y sv).C + ((y sv).Φ + 0.0043) * (s - sv) + 0.6765 * (s - sv) ^ 2 := by
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv S) := (continuous_apply 0).comp_continuousOn hyc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv S) := (continuous_apply 1).comp_continuousOn hyc
  have hCd : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).C) ((y t).Φ + d.η t (y t).C) t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 0
  have hΦd : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).Φ)
      ((1 + d.ε₁ t) * (Real.sin (ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t) / ψ₀))
        t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 1
  set Cext : ℝ → ℝ := fun r ↦ if r ≤ S then Cfun r else ψ₀ / Real.tan ψ₀
  have hCext_floor : ∀ r, sv ≤ r → ψ₀ / Real.tan ψ₀ ≤ Cext r := by grind
  have hexc := excursion_le ψ₀ D sv σv hψ hψ1 hD Cext hσ hCext_floor
  have hp : ∀ t ∈ Ioo sv S, 0 ≤ ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t ∧
      ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t ≤ 1.35 * ψ₀ := by
    intro t ht
    have he : ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t =
        ReducedSystem.flatRealizedControl ψ₀ σv D sv Cext t := by
      unfold ReducedSystem.flatRealizedControl
      have : Cext t = Cfun t := by
        change (if t ≤ S then Cfun t else _) = _; rw [ite_eq_left ht.2.le]
      rw [this]
    rw [he]; exact hexc t (hsv.le.trans ht.1.le)
  have hΦ'le : ∀ t ∈ Ioo sv S,
      (1 + d.ε₁ t) * (Real.sin (ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t) / ψ₀) ≤
        1.353 := by
    intro t ht
    obtain ⟨hp0, hp1⟩ := hp t ht
    have hsin : Real.sin (ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t) ≤ 1.35 * ψ₀ :=
      (Real.sin_le hp0).trans hp1
    have hq : Real.sin (ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t) / ψ₀ ≤ 1.35 := by
      rw [div_le_iff₀ hψ]; exact hsin
    have hε := abs_le.mp (heps t).1
    nlinarith
  have hΦanti : ∀ s ∈ Icc sv S, (y s).Φ ≤ (y sv).Φ + 1.353 * (s - sv) := by
    intro s hs
    have hder1 : ∀ t ∈ Ioo sv S, HasDerivAt (fun r ↦ 1.353 * r - (y r).Φ)
        (1.353 -
          (1 + d.ε₁ t) * (Real.sin (ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t) / ψ₀))
          t := by
      intro t ht
      have h := ((hasDerivAt_id t).const_mul (1.353 : ℝ)).sub (hΦd t ht)
      refine h.congr_deriv ?_
      simp only [mul_one]
    have hmono : MonotoneOn (fun r ↦ 1.353 * r - (y r).Φ) (Icc sv S) := by
      refine ReducedSystem.monotoneOn_of_hasDerivAt_nonneg
          ((continuousOn_const.mul continuousOn_id).sub hΦc) hder1 ?_
      intro t ht
      have := hΦ'le t ht
      linarith
    have := hmono (left_mem_Icc.2 hS.le) hs hs.1
    simp only at this; linarith
  refine fun s hs ↦ ⟨hΦanti s hs, ?_⟩
  have hder : ∀ t ∈ Ioo sv S,
      HasDerivAt (fun r ↦ ((y sv).Φ + 0.0043) * (r - sv) + 0.6765 * (r - sv) ^ 2 - (y r).C)
      (((y sv).Φ + 0.0043) + 1.353 * (t - sv) - ((y t).Φ + d.η t (y t).C)) t := by
    intro t ht
    have h := ((((hasDerivAt_id t).sub_const sv).const_mul ((y sv).Φ + 0.0043)).add
      ((((hasDerivAt_id t).sub_const sv).pow 2).const_mul (0.6765 : ℝ))).sub (hCd t ht)
    refine h.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, mul_one]
    ring
  have hmono : MonotoneOn (fun r ↦ ((y sv).Φ + 0.0043) * (r - sv) + 0.6765 * (r - sv) ^ 2 - (y r).C)
      (Icc sv S) := by
    refine ReducedSystem.monotoneOn_of_hasDerivAt_nonneg ?_ hder ?_
    · exact (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))).sub hCc)
    · intro t ht
      have hΦt := hΦanti t ⟨ht.1.le, ht.2.le⟩
      have hC7 := hcap t ⟨ht.1.le, ht.2.le⟩
      have hΛt := hΛ t
      have hηt := hη t
      have hprod : |d.Λ t * (y t).C| ≤ 0.00032 * 7 := by cega
      have h1 := (abs_le.mp hprod).2
      have h2 := (abs_le.mp hηt).2
      unfold ReducedSystem.Dressing.η
      nlinarith [ht.1]
  have := hmono (left_mem_Icc.2 hS.le) hs hs.1
  simp only [sub_self, mul_zero, zero_pow two_ne_zero, add_zero, zero_sub] at this
  linarith

/-- At the crossing time `sv ≥ 1` the realised control has slope zero. -/
theorem dressed_slope_at_cross (ψ₀ σv D sv : ℝ) (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100)
    (hD : 0 < D) (hsv : 1 ≤ sv) (Cfun : ℝ → ℝ) (C' : ℝ) (hCd : HasDerivAt Cfun C' sv)
    (hfloor : ψ₀ / Real.tan ψ₀ ≤ Cfun sv) :
    HasDerivAt (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun) 0 sv := by
  have hψ01 : ψ₀ ≤ 0.01 := by norm_num at hψ1 ⊢; linarith
  obtain ⟨htanpos, _, htan2⟩ := excursion_le_aux_tan ψ₀ hψ hψ01
  have hm0 : 0.9999 ≤ ψ₀ / Real.tan ψ₀ := by rw [le_div_iff₀ htanpos]; linarith
  have hCpos : 0 < Cfun sv := by linarith [hm0.trans hfloor]
  have hCne : ∀ᶠ s' in 𝓝 sv, Cfun s' ≠ 0 := hCd.continuousAt.eventually_ne hCpos.ne'
  have hpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have hval1 : ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun sv = 1 := by
    unfold ReducedSystem.flatRealizedControl flatControl; rw [ite_eq_left le_rfl];
        exact ReducedSystem.flatStep_of_one_le sv hsv
  have hL : HasDerivWithinAt (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun) 0 (Iic sv) sv := by
    have hH : HasDerivAt flatStep 0 sv := by
      have h := ReducedSystem.flatStep_hasDerivAt_aux sv
      rw [expNegInvGlue.zero_of_nonpos (by linarith : (1 : ℝ) - sv ≤ 0), mul_zero, zero_div] at h
      exact h
    refine hH.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s' hs'
      unfold ReducedSystem.flatRealizedControl flatControl; rw [ite_eq_left (show s' ≤ sv from hs')]
    · unfold ReducedSystem.flatRealizedControl flatControl; rw [ite_eq_left le_rfl]
  set τ : ℝ := Real.tan ψ₀ / ψ₀ with hτ
  set H₁ : ℝ → ℝ := fun s' ↦ flatStep ((s' - sv) / u0) with hH₁
  set H₂ : ℝ → ℝ := fun s' ↦ flatStep ((s' - sv - D + u0) / u0) with hH₂
  set bP : ℝ → ℝ := fun s' ↦ bProfile σv D (s' - sv) with hbP
  set bt : ℝ → ℝ := fun s' ↦ bP s' * (1 - H₂ s') with hbt
  set A : ℝ → ℝ := fun s' ↦ τ * (1 - H₁ s') + (1 + bt s') * H₁ s' / Cfun s' with hA
  have hsub : HasDerivAt (fun s' : ℝ ↦ s' - sv) 1 sv := (hasDerivAt_id sv).sub_const sv
  have hH₁0 : H₁ sv = 0 := by
    change flatStep ((sv - sv) / u0) = 0
    rw [sub_self, zero_div]; exact ReducedSystem.flatStep_of_nonpos 0 le_rfl
  have hH₁d : HasDerivAt H₁ 0 sv := by
    have h0 : HasDerivAt flatStep 0 ((sv - sv) / u0) := by
      have h := ReducedSystem.flatStep_hasDerivAt_aux ((sv - sv) / u0)
      rw [sub_self, zero_div, expNegInvGlue.zero, zero_mul, zero_div] at h
      rw [sub_self, zero_div]; exact h
    have h := h0.comp sv (hsub.div_const u0)
    rw [zero_mul] at h
    exact h
  have hH₂d : HasDerivAt H₂ (deriv flatStep ((sv - sv - D + u0) / u0) * (1 / u0)) sv := by
    have hsub2 : HasDerivAt (fun s' : ℝ ↦ s' - sv - D + u0) 1 sv :=
      ((hsub.sub_const D).add_const u0)
    exact (ReducedSystem.flatStep_hasDerivAt_aux _).differentiableAt.hasDerivAt.comp sv
        (hsub2.div_const u0)
  have hbPd : HasDerivAt bP (σv * 1 * ((1 - (sv - sv) / D) * (1 - (sv - sv) / D)) +
      σv * (sv - sv) * (-(1 / D) * (1 - (sv - sv) / D) + (1 - (sv - sv) / D) * -(1 / D))) sv := by
    have hg : HasDerivAt (fun s' : ℝ ↦ 1 - (s' - sv) / D) (-(1 / D)) sv :=
      (hsub.div_const D).const_sub 1
    have h := (hsub.const_mul σv).mul (hg.mul hg)
    have e : bP = fun s' ↦ σv * (s' - sv) * ((1 - (s' - sv) / D) * (1 - (s' - sv) / D)) := by
      funext s'; simp only [hbP, bProfile, pow_two]
    rw [e]
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply]
  have hbtd := hbPd.mul (hH₂d.const_sub 1)
  have hAd : HasDerivAt A 0 sv := by
    have h1 : HasDerivAt (fun s' ↦ τ * (1 - H₁ s')) (τ * (-0)) sv := (hH₁d.const_sub 1).const_mul τ
    have h2 := (hbtd.const_add 1).mul hH₁d
    have h3 := h2.div hCd hCpos.ne'
    have h := h1.add h3
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [hH₁0]; ring
  have hAsv : A sv = τ := by grind
  have hval : Real.arctan (ψ₀ * A sv) / ψ₀ = 1 := by
    rw [hAsv, hτ, mul_div_cancel₀ _ hψ.ne', Real.arctan_tan (by linarith) hpi, div_self hψ.ne']
  have hR : HasDerivWithinAt (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun) 0 (Ici sv) sv := by
    have hG : HasDerivAt (fun s' ↦ Real.arctan (ψ₀ * A s') / ψ₀) 0 sv := by
      have h := ((Real.hasDerivAt_arctan (ψ₀ * A sv)).comp sv (hAd.const_mul ψ₀)).div_const ψ₀
      rw [mul_zero, mul_zero, zero_div] at h
      exact h
    refine hG.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hval1, hval])
    have hn : Iio (sv + D) ∈ 𝓝[Ici sv] sv := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hn, mem_nhdsWithin_of_mem_nhds hCne] with s' hs1 hs2 hC'
    rcases eq_or_lt_of_le (show sv ≤ s' from hs1) with heq | hlt
    · subst heq; rw [hval1, hval]
    · unfold ReducedSystem.flatRealizedControl
      rw [ite_eq_right (not_le.mpr hlt), ite_eq_left (le_of_lt hs2)]
      unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump
      simp only [hA, hbt, hbP, hH₁, hH₂, hτ]
      rw [dressed_post_slope_aux_alg hψ.ne' hC']
  have h := hL.union hR
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h

/-- At the end of the hump the realised control is differentiable with slope at most `18 + 1.4 B`.
-/
theorem dressed_slope_at_land (ψ₀ σv D sv : ℝ) (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100)
    (hD : 1 / 5 ≤ D ∧ D ≤ 1.60) (Cfun : ℝ → ℝ) (C' B : ℝ) (hCd : HasDerivAt Cfun C' (sv + D))
    (hB : |C'| ≤ B)
    (hfloor : ψ₀ / Real.tan ψ₀ ≤ Cfun (sv + D)) :
    ∃ p' : ℝ, HasDerivAt (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun) p' (sv + D) ∧
    |p'| ≤ 18 + 1.4 * B := by
  have hψ01 : ψ₀ ≤ 0.01 := by norm_num at hψ1 ⊢; linarith
  obtain ⟨htanpos, _, htan2⟩ := excursion_le_aux_tan ψ₀ hψ hψ01
  have hm0 : 0.9999 ≤ ψ₀ / Real.tan ψ₀ := by rw [le_div_iff₀ htanpos]; linarith
  have hC1 : 0.9999 ≤ Cfun (sv + D) := hm0.trans hfloor
  have hCpos : 0 < Cfun (sv + D) := by linarith
  have hC2 : 0.99980001 ≤ Cfun (sv + D) ^ 2 := by nlinarith
  have hC2pos : 0 < Cfun (sv + D) ^ 2 := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hCne : ∀ᶠ s' in 𝓝 (sv + D), Cfun s' ≠ 0 := hCd.continuousAt.eventually_ne hCpos.ne'
  have hD0 : 0 < D := by linarith [hD.1]
  have hu0 : (0 : ℝ) < u0 := by unfold u0; norm_num
  have hDu : 1 ≤ D / u0 := by rw [le_div_iff₀ hu0]; unfold u0; linarith [hD.1]
  set τ : ℝ := Real.tan ψ₀ / ψ₀ with hτ
  set H₁ : ℝ → ℝ := fun s' ↦ flatStep ((s' - sv) / u0) with hH₁
  set H₂ : ℝ → ℝ := fun s' ↦ flatStep ((s' - sv - D + u0) / u0) with hH₂
  set bP : ℝ → ℝ := fun s' ↦ bProfile σv D (s' - sv) with hbP
  set bt : ℝ → ℝ := fun s' ↦ bP s' * (1 - H₂ s') with hbt
  set A : ℝ → ℝ := fun s' ↦ τ * (1 - H₁ s') + (1 + bt s') * H₁ s' / Cfun s' with hA
  have hsub : HasDerivAt (fun s' : ℝ ↦ s' - sv) 1 (sv + D) := (hasDerivAt_id _).sub_const sv
  have hdz : ∀ x : ℝ, 1 ≤ x → HasDerivAt flatStep 0 x := by
    intro x hx
    have h := ReducedSystem.flatStep_hasDerivAt_aux x
    rw [expNegInvGlue.zero_of_nonpos (by linarith : (1 : ℝ) - x ≤ 0), mul_zero, zero_div] at h
    exact h
  have hH₁1 : H₁ (sv + D) = 1 := by
    change flatStep ((sv + D - sv) / u0) = 1
    rw [add_sub_cancel_left]; exact ReducedSystem.flatStep_of_one_le _ hDu
  have hH₁d : HasDerivAt H₁ 0 (sv + D) := by
    have h := (hdz ((sv + D - sv) / u0) (by rw [add_sub_cancel_left]; exact hDu)).comp (sv + D)
        (hsub.div_const u0)
    rw [zero_mul] at h
    exact h
  have harg2 : (sv + D - sv - D + u0) / u0 = 1 := by
    rw [show sv + D - sv - D + u0 = u0 by ring, div_self hu0.ne']
  have hH₂d : HasDerivAt H₂ 0 (sv + D) := by
    have hsub2 : HasDerivAt (fun s' : ℝ ↦ s' - sv - D + u0) 1 (sv + D) :=
      ((hsub.sub_const D).add_const u0)
    have h := (hdz _ (by rw [harg2])).comp (sv + D) (hsub2.div_const u0)
    rw [zero_mul] at h
    exact h
  have hbP0 : bP (sv + D) = 0 := by
    change bProfile σv D (sv + D - sv) = 0
    unfold bProfile; rw [add_sub_cancel_left, div_self hD0.ne']; ring
  have hbPd : HasDerivAt bP 0 (sv + D) := by
    have hg : HasDerivAt (fun s' : ℝ ↦ 1 - (s' - sv) / D) (-(1 / D)) (sv + D) :=
      (hsub.div_const D).const_sub 1
    have h := (hsub.const_mul σv).mul (hg.mul hg)
    have e : bP = fun s' ↦ σv * (s' - sv) * ((1 - (s' - sv) / D) * (1 - (s' - sv) / D)) := by
      funext s'; simp only [hbP, bProfile, pow_two]
    rw [e]
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [add_sub_cancel_left, div_self hD0.ne']; ring
  have hbt0 : bt (sv + D) = 0 := by change bP (sv + D) * (1 - H₂ (sv + D)) = 0; rw [hbP0, zero_mul]
  have hbtd : HasDerivAt bt 0 (sv + D) := by
    have h := hbPd.mul (hH₂d.const_sub 1)
    refine h.congr_deriv ?_
    rw [hbP0]; ring
  have hAd : HasDerivAt A (-C' / Cfun (sv + D) ^ 2) (sv + D) := by
    have h1 : HasDerivAt (fun s' ↦ τ * (1 - H₁ s')) (τ * (-0)) (sv + D) :=
      (hH₁d.const_sub 1).const_mul τ
    have h2 := (hbtd.const_add 1).mul hH₁d
    have h3 := h2.div hCd hCpos.ne'
    have h := h1.add h3
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [hbt0, hH₁1]; ring
  have hAs : A (sv + D) = (Cfun (sv + D))⁻¹ := by grind
  set p' : ℝ := 1 / (1 + (ψ₀ * (Cfun (sv + D))⁻¹) ^ 2) * (ψ₀ * (-C' / Cfun (sv + D) ^ 2)) / ψ₀
  have hval : ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun (sv + D) =
      Real.arctan (ψ₀ * (Cfun (sv + D))⁻¹) / ψ₀ := by
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (by linarith), ite_eq_left le_rfl]
    unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump
    rw [dressed_post_slope_aux_alg hψ.ne' hCpos.ne', ← hAs]
  have hL : HasDerivWithinAt (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun) p'
      (Iic (sv + D)) (sv + D) := by
    have hG : HasDerivAt (fun s' ↦ Real.arctan (ψ₀ * A s') / ψ₀) p' (sv + D) := by
      have h :=
        ((Real.hasDerivAt_arctan (ψ₀ * A (sv + D))).comp (sv + D) (hAd.const_mul ψ₀)).div_const ψ₀
      rw [hAs] at h
      exact h
    refine hG.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hval, hAs])
    have hn : Ioi sv ∈ 𝓝[Iic (sv + D)] (sv + D) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hn, mem_nhdsWithin_of_mem_nhds hCne] with s' hs1 hs2 hC'
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (not_le.mpr hs2), ite_eq_left (show s' ≤ sv + D from hs1)]
    unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump
    simp only [hA, hbt, hbP, hH₁, hH₂, hτ]
    rw [dressed_post_slope_aux_alg hψ.ne' hC']
  have hR : HasDerivWithinAt (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun) p'
      (Ici (sv + D)) (sv + D) := by
    have hG : HasDerivAt (fun s' ↦ Real.arctan (ψ₀ * (Cfun s')⁻¹) / ψ₀) p' (sv + D) :=
      ((Real.hasDerivAt_arctan _).comp (sv + D) ((hCd.inv hCpos.ne').const_mul ψ₀)).div_const ψ₀
    refine hG.hasDerivWithinAt.congr_of_eventuallyEq ?_ hval
    filter_upwards [self_mem_nhdsWithin] with s' hs1
    rcases eq_or_lt_of_le (show sv + D ≤ s' from hs1) with heq | hlt
    · rw [← heq]; exact hval
    · unfold ReducedSystem.flatRealizedControl holdControl
      rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hlt)]
      simp only [div_eq_mul_inv]
  refine ⟨p', ?_, ?_⟩
  · have h := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  · have hp'eq : p' = -C' / Cfun (sv + D) ^ 2 / (1 + (ψ₀ * (Cfun (sv + D))⁻¹) ^ 2) := by grind
    rw [hp'eq, abs_div, abs_of_pos (show (0 : ℝ) < 1 + (ψ₀ * (Cfun (sv + D))⁻¹) ^ 2 by positivity),
        abs_div, abs_neg,
      abs_of_pos hC2pos]
    refine (div_le_self (by positivity) (by linarith [sq_nonneg (ψ₀ * (Cfun (sv + D))⁻¹)])).trans ?_
    rw [div_le_iff₀ hC2pos]
    have h2 : (18 + 1.4 * B) * 0.99980001 ≤ (18 + 1.4 * B) * Cfun (sv + D) ^ 2 :=
      mul_le_mul_of_nonneg_left hC2 (by linarith)
    linarith

/-- For a constant tilt `C > 0`, the realised control after the crossing lies in `[0, 1.337 / C]`
(scaled by `ψ0`), the bound used by `dressed_post_clock`. -/
theorem dressed_post_clock_aux_p {ψ₀ σv D sv t C : ℝ} (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100)
    (hσ : 0 ≤ σv ∧ σv ≤ 1.4112) (hD : 0 < D ∧ D ≤ 1.60) (ht : sv < t) (hC : 0 < C)
    (hnear : t - sv ≤ 1 / 5 → C * (Real.tan ψ₀ / ψ₀) ≤ 1.313) :
    0 ≤ ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv (fun _ ↦ C) t ∧
      ReducedSystem.flatRealizedControl ψ₀ σv D sv (fun _ ↦ C) t ≤ 1.337 / C := by
  have hψ01 : ψ₀ ≤ 0.01 := by norm_num at hψ1 ⊢; linarith
  obtain ⟨htanpos, _, _⟩ := excursion_le_aux_tan ψ₀ hψ hψ01
  unfold ReducedSystem.flatRealizedControl
  rw [ite_eq_right (not_le.2 ht)]
  split_ifs with h2
  · set u := t - sv with hu
    have hu0 : 0 ≤ u := by rw [hu]; linarith
    have huD : u ≤ D := by rw [hu]; linarith
    have hH := flatRealizedControl_smooth_step_aux (u / u0)
    have hH2 := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
    have hx : 0 ≤ u / D ∧ u / D ≤ 1 := ⟨div_nonneg hu0 hD.1.le, (div_le_one hD.1).2 huD⟩
    have hbP : 0 ≤ bProfile σv D u ∧ bProfile σv D u ≤ 0.3346 := by
      have hDne : D ≠ 0 := hD.1.ne'
      have e : bProfile σv D u = σv * D * (u / D * (1 - u / D) ^ 2) := by
        unfold bProfile; field_simp
      rw [e]
      refine ⟨mul_nonneg (mul_nonneg hσ.1 hD.1.le) (mul_nonneg hx.1 (sq_nonneg _)), ?_⟩
      have h1 : σv * D ≤ 1.4112 * 1.60 := mul_le_mul hσ.2 hD.2 hD.1.le (by norm_num)
      have h2 : σv * D * (u / D * (1 - u / D) ^ 2) ≤ 1.4112 * 1.60 * (4 / 27) :=
        mul_le_mul h1 (dressed_post_slope_aux_hump hx.1 hx.2).1
          (mul_nonneg hx.1 (sq_nonneg _)) (by norm_num)
      linarith
    have hbt : 0 ≤ ReducedSystem.flatHump σv D u ∧ ReducedSystem.flatHump σv D u ≤ 0.3346 := by
      unfold ReducedSystem.flatHump
      exact ⟨mul_nonneg hbP.1 (by linarith [hH2.2]),
          (mul_le_of_le_one_right hbP.1 (by linarith [hH2.1])).trans hbP.2⟩
    have hβ : 0 ≤ ReducedSystem.flatBeta ψ₀ σv D u C ∧
        ReducedSystem.flatBeta ψ₀ σv D u C ≤ 1.337 := by
      unfold ReducedSystem.flatBeta
      have ha0 : 0 ≤ C * Real.tan ψ₀ / ψ₀ := by positivity
      constructor
      · have := mul_nonneg ha0 (sub_nonneg.2 hH.2)
        have := mul_nonneg (by linarith [hbt.1] : 0 ≤ 1 + ReducedSystem.flatHump σv D u) hH.1
        linarith
      · rcases le_or_gt u (1 / 5) with hnr | hfar
        · have ha : C * Real.tan ψ₀ / ψ₀ ≤ 1.313 := by rw [mul_div_assoc]; exact hnear hnr
          have h1 : C * Real.tan ψ₀ / ψ₀ * (1 - flatStep (u / u0)) ≤
              1.337 * (1 - flatStep (u / u0)) :=
            mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hH.2)
          have h3 : (1 + ReducedSystem.flatHump σv D u) * flatStep (u / u0) ≤
              1.337 * flatStep (u / u0) :=
            mul_le_mul_of_nonneg_right (by linarith [hbt.2]) hH.1
          linarith
        · have hH1 : flatStep (u / u0) = 1 := ReducedSystem.flatStep_of_one_le _ (by
            rw [le_div_iff₀ (by unfold u0; norm_num)]; unfold u0; linarith)
          rw [hH1]; linarith [hbt.2]
    have harg : 0 ≤ ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u C / C :=
      div_nonneg (mul_nonneg hψ.le hβ.1) hC.le
    unfold ReducedSystem.flatOverTiltControl
    constructor
    · rw [mul_div_cancel₀ _ hψ.ne']; exact Real.arctan_nonneg.2 harg
    · rw [div_le_div_iff₀ hψ hC]
      calc Real.arctan (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u C / C) * C ≤
            (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u C / C) * C :=
            mul_le_mul_of_nonneg_right (arctan_le_self harg) hC.le
        _ = ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u C := by field_simp
        _ ≤ 1.337 * ψ₀ := by nlinarith [hβ.2, hψ]
  · unfold holdControl
    have harg : 0 ≤ ψ₀ / C := by positivity
    constructor
    · rw [mul_div_cancel₀ _ hψ.ne']; exact Real.arctan_nonneg.2 harg
    · rw [div_le_div_iff₀ hψ hC]
      calc Real.arctan (ψ₀ / C) * C ≤
            ψ₀ / C * C := mul_le_mul_of_nonneg_right (arctan_le_self harg) hC.le
        _ = ψ₀ := by field_simp
        _ ≤ 1.337 * ψ₀ := by linarith

end Tower
end BoussinesqBlowup
