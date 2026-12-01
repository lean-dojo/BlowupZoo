/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Num.PreCrossing
import BoussinesqBlowup.StageStep.NextStage.ChainStep.ClosedHalf
import BoussinesqBlowup.Tower.BaseRun.Drive.Estimates
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Tower.BaseRun.Exists.ChildRecords

/-!
# Existence of the base run

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `base_select_aux_box`: The base stage starts at a box point: the base tilt is in `(0, 1/100]` and
  `(cosh L, tanh L)` is a box point.
* `base_select_aux_tau`: The tilt of the base layer is the stirrer angle while `|ψ| < π`.
* `base_state_aux_arith`: The arithmetic behind the first ratio of the base stage: with `u ≥ 475`,
  `e^(u^2/80) g / A` is at least `2.8e23` and large enough for the escalation condition at stage
  `1`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The base stage starts at a box point: the base tilt is in `(0, 1/100]` and `(cosh L, tanh L)` is
a box point. -/
theorem base_select_aux_box (L : ℝ) (hL : 2 ≤ L) :
    0 < (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 1 / 100 ∧
      IsBoxPoint (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) 0 (Real.cosh L) (Real.tanh L) ∧
      Real.exp (L - 1) ≤ Real.cosh L ∧ 0 < Real.tanh L ∧ Real.tanh L * Real.cosh L =
        Real.sinh L := by
  have hpos : 0 < (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) := by positivity
  have hle := base_drive_aux_psi0_small
  have hcosh : 0 < Real.cosh L := Real.cosh_pos L
  have hsinh : 0 < Real.sinh L := Real.sinh_pos_iff.2 (by linarith)
  have htanh : Real.tanh L = Real.sinh L / Real.cosh L := Real.tanh_eq_sinh_div_cosh L
  have ht0 : 0 < Real.tanh L := by rw [htanh]; exact div_pos hsinh hcosh
  have ht1 : Real.tanh L ≤ 1 := by
    rw [htanh, div_le_one hcosh]; exact (Real.sinh_lt_cosh L).le
  refine ⟨hpos, hle,
    ⟨⟨hpos, hle, ⟨le_rfl, zero_le_one⟩, ⟨ht0.le, ht1.trans (by norm_num)⟩, by norm_num⟩, hcosh⟩,
      ?_, ht0, ?_⟩
  · rw [Real.cosh_eq, Real.exp_sub]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : 0 < Real.exp (-L) := Real.exp_pos _
    rw [div_le_div_iff₀ (Real.exp_pos 1) two_pos]
    nlinarith [Real.exp_pos L]
  · rw [htanh, div_mul_cancel₀ _ hcosh.ne']

/-- The tilt of the base layer is the stirrer angle while `|ψ| < π`. -/
theorem base_select_aux_tau {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr) (t' : ℝ)
    (hψ : |S.ψ t'| < Real.pi) :
    S.tauTilt 0 t' = S.ψ t' := by
  unfold TowerData.tauTilt TowerData.zc
  have h0 : S.xiN 0 t' 0 = -Real.sin (S.ψ t') := by simp [TowerData.xiN, frameE2, e]
  have h1 : S.xiN 0 t' 1 = Real.cos (S.ψ t') := by simp [TowerData.xiN, frameE2, e]
  rw [h0, h1]
  have : (⟨-Real.sin (S.ψ t'), Real.cos (S.ψ t')⟩ : ℂ) * (starRingEnd ℂ) Complex.I =
      Complex.cos (S.ψ t') + Complex.sin (S.ψ t') * Complex.I := by
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [this]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [neg_abs_le (S.ψ t')],
      (le_abs_self _).trans hψ.le⟩

/-- `(x / 10)^10 ≤ e^x` for `x ≥ 0`. -/
private theorem base_state_aux_exp10 {x : ℝ} (hx : 0 ≤ x) : (x / 10) ^ 10 ≤ Real.exp x := by
  have h1 : x / 10 + 1 ≤ Real.exp (x / 10) := Real.add_one_le_exp _
  have h2 : (x / 10) ^ 10 ≤ (x / 10 + 1) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
  have h3 : (x / 10 + 1) ^ 10 ≤ Real.exp (x / 10) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
  rw [← Real.exp_nat_mul] at h3
  have h4 : ((10 : ℕ) : ℝ) * (x / 10) = x := by push_cast; ring
  rw [h4] at h3
  exact h2.trans h3

/-- The arithmetic behind the first ratio of the base stage: with `u ≥ 475`, `e^(u^2/80) g / A` is
at least `2.8e23` and large enough for the escalation condition at stage `1`. -/
theorem base_state_aux_arith (u g A : ℝ) (hu : 475 ≤ u) (hA1 : 1 ≤ A) (hAu : A ≤ u) (hg : 320 ≤ g)
    (hg' : g ≤ 1000) :
    (2.8e23 : ℝ) ≤ Real.exp (u ^ 2 / 80) * g / A ∧
    u ^ 2 ≤ 5.07 / 80 * (Real.exp (u ^ 2 / 80) * g / A) ^ (1 / 2 : ℝ) ∧
    6 * Real.log (1e5 * (Real.exp (u ^ 2 / 80) * g / A)) + 4 * (Real.log 1e5 + Real.log A) + 104 ≤
      (Real.exp (u ^ 2 / 80) * g / A) ^ (1 / 2 : ℝ) := by
  set ρ := Real.exp (u ^ 2 / 80) * g / A with hρ
  have hA0 : 0 < A := by linarith
  have hu0 : 0 < u := by linarith
  have hE : (u ^ 2 / 800) ^ 10 ≤ Real.exp (u ^ 2 / 80) := by
    have := base_state_aux_exp10 (x := u ^ 2 / 80) (by positivity)
    rwa [show u ^ 2 / 80 / 10 = u ^ 2 / 800 by ring] at this
  have hρlow : 320 * u ^ 19 / 800 ^ 10 ≤ ρ := by
    rw [hρ]
    have h1 : Real.exp (u ^ 2 / 80) * g / A ≥ Real.exp (u ^ 2 / 80) * 320 / u := by
      have he : 0 < Real.exp (u ^ 2 / 80) := Real.exp_pos _
      rw [ge_iff_le, div_le_div_iff₀ hu0 hA0]
      nlinarith [mul_le_mul_of_nonneg_left hg he.le, mul_le_mul_of_nonneg_left hAu he.le,
        mul_nonneg he.le (by linarith : (0 : ℝ) ≤ g)]
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by positivity) hu0]
    have : (u ^ 2 / 800) ^ 10 * (320 * u) = 320 * u ^ 19 / 800 ^ 10 * u ^ 2 := by ring
    nlinarith [hE, pow_pos hu0 19, pow_pos hu0 2]
  have hu19 : (475 : ℝ) ^ 19 ≤ u ^ 19 := pow_le_pow_left₀ (by norm_num) hu 19
  have hu15 : (475 : ℝ) ^ 15 ≤ u ^ 15 := pow_le_pow_left₀ (by norm_num) hu 15
  have hρ1 : (2.8e23 : ℝ) ≤ ρ := by linarith
  have hρpos : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ1
  have hsqrt : ρ ^ (1 / 2 : ℝ) = Real.sqrt ρ := (Real.sqrt_eq_rpow ρ).symm
  have hu4 : u ^ 4 ≤ 0.004 * ρ := by nlinarith
  have hR4 : u ^ 2 ≤ 5.07 / 80 * ρ ^ (1 / 2 : ℝ) := by
    rw [hsqrt]
    have h1 : u ^ 2 = Real.sqrt (u ^ 4) := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h1]
    calc Real.sqrt (u ^ 4) ≤ Real.sqrt (0.004 * ρ) := Real.sqrt_le_sqrt hu4
      _ = Real.sqrt 0.004 * Real.sqrt ρ := Real.sqrt_mul (by norm_num) ρ
      _ ≤ 5.07 / 80 * Real.sqrt ρ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hlog5 : Real.log 1e5 ≤ 12 := by cega
  have hlogA : Real.log A ≤ u := (Real.log_le_sub_one_of_pos hA0).trans (by linarith)
  have hlogρ : Real.log ρ ≤ 7 + u ^ 2 / 80 := by
    have hρle : ρ ≤ 1000 * Real.exp (u ^ 2 / 80) := by
      rw [hρ, div_le_iff₀ hA0]
      have he : 0 < Real.exp (u ^ 2 / 80) := Real.exp_pos _
      nlinarith [mul_le_mul_of_nonneg_left hg' he.le,
          mul_le_mul_of_nonneg_left hA1 (by positivity : (0 : ℝ) ≤ 1000 * Real.exp (u ^ 2 / 80))]
    calc Real.log ρ ≤ Real.log (1000 * Real.exp (u ^ 2 / 80)) := Real.log_le_log hρpos hρle
      _ = Real.log 1000 + u ^ 2 / 80 := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ 7 + u ^ 2 / 80 := by
          have : Real.log 1000 ≤ 7 := by cega
          linarith
  have hlhs : 6 * Real.log (1e5 * ρ) + 4 * (Real.log 1e5 + Real.log A) + 104 ≤ 0.1 * u ^ 2 := by
    rw [Real.log_mul (by norm_num) hρpos.ne']
    nlinarith [hlog5, hlogA, hlogρ, hu]
  have hR3 : 0.1 * u ^ 2 ≤ ρ ^ (1 / 2 : ℝ) := by
    rw [hsqrt]
    have hu4' : (0.1 * u ^ 2) ^ 2 ≤ ρ := by linarith
    calc 0.1 * u ^ 2 = Real.sqrt ((0.1 * u ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ρ := Real.sqrt_le_sqrt hu4'
  exact ⟨hρ1, hR4, hlhs.trans hR3⟩

end Tower
end BoussinesqBlowup
