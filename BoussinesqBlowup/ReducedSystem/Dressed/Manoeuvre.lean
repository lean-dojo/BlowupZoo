/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import BoussinesqBlowup.ReducedSystem.Prufer
import BoussinesqBlowup.Kit.ODE
import BoussinesqBlowup.OverTiltProfile

public import BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre.Basic

/-!
# First estimates of the flat run

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `flat_E1c_C_half_dressed_env_aux`: Envelopes of `Φ` and `C` on `[0, 1 / 2]` for a pre-crossing run
  dressed in the additive box `(0.0015, 0.002)`: `0 ≤ Φ ≤ 1.0015 t / 2` and `ψ₀ c₀ - 0.002 t ≤ C ≤
  ψ₀ c₀ + 1.0015 t ^ 2 / 4 + 0.002 t`.
* `flat_E1c_r_half_dressed`: For a dressed pre-crossing run in the additive box `(0.0015, 0.002)`
  the ratio `V / Θ` at `s = 1 / 2` lies in `[0, 0.075]`.
* `holdTrajectory_exists_torque_aux`: The hold control `arctan (ψ₀ / C) / ψ₀` makes the torque
  exactly zero, for any nonzero `ψ₀` and `C`.
* `holdTrajectory_exists_arctan_aux`: The arctangent is `1`-Lipschitz: `|arctan x - arctan y| ≤ |x -
  y|`.
* `flat_E1g_smallD_tau_aux`: For `0 < ψ₀ ≤ 1 / 100` the tangent of `ψ₀` is positive and `1 ≤ tan ψ₀
  / ψ₀ ≤ 10 / 9`.
* `flat_E1g_smallD_beta_aux`: Bounds on the over-tilt target when `Cv * (tan ψ₀ / ψ₀) = 1` and `C ≥
  Cv`, at every `u`: `flatBeta ≥ 1`, its excess over `1` is at most `(tan ψ₀ / ψ₀) (C - Cv) + 4 σv D
  / 27`, and it is at most `C (tan ψ₀ / ψ₀) (1 + 4 σv D / 27)`.
* `flat_E1g_smallD_den_aux`: For `C ≥ 0` the window denominator `otDen ψ₀ b C` is at least `C`.
* `flat_E1g_smallD_point_aux`: Pointwise bounds on the window coefficients for a short hump with `4
  σv D / 27 ≤ 1`, `C ≥ Cv` and `τ = tan ψ₀ / ψ₀ = 1 / Cv`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff
namespace BoussinesqBlowup
namespace ReducedSystem

/-- Envelopes of `Φ` and `C` on `[0, 1 / 2]` for a pre-crossing run dressed in the additive box
`(0.0015, 0.002)`: `0 ≤ Φ ≤ 1.0015 t / 2` and
`ψ₀ c₀ - 0.002 t ≤ C ≤ ψ₀ c₀ + 1.0015 t ^ 2 / 4 + 0.002 t`. -/
theorem flat_E1c_C_half_dressed_env_aux {ψ₀ c₀ Θ₀ w : ℝ} {d : Dressing} (hψ : 0 < ψ₀)
    (hψle : ψ₀ ≤ 1 / 100) (hb : d.InAdditiveBox 0.0015 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) (hsv : (1 / 2 : ℝ) ≤ R.sv) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ (R.x t).Φ ∧ (R.x t).Φ ≤ 1.0015 * t / 2 ∧
      ψ₀ * c₀ - 0.002 * t ≤ (R.x t).C ∧ (R.x t).C ≤ ψ₀ * c₀ + 1.0015 * t ^ 2 / 4 + 0.002 * t := by
  obtain ⟨hxc, hxd⟩ := R.solves
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 R.sv := Icc_subset_Icc le_rfl hsv
  have hsub' : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 R.sv := Ioo_subset_Ioo le_rfl hsv
  have hCc : ContinuousOn (fun s ↦ (R.x s).C) (Icc 0 (1 / 2)) :=
    ((continuous_apply 0).comp_continuousOn hxc).mono hsub
  have hΦc : ContinuousOn (fun s ↦ (R.x s).Φ) (Icc 0 (1 / 2)) :=
    ((continuous_apply 1).comp_continuousOn hxc).mono hsub
  have hCd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ (R.x s).C) ((R.x s).Φ + d.ηadd s) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s (hsub' hs))) 0
    simpa [dressedRsField, St.C, Dressing.η, hb.lam s] using this
  have hΦd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ (R.x s).Φ) ((1 + d.ε₁ s) * (sin (ψ₀ * flatStep s) / ψ₀)) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s (hsub' hs))) 1
    simpa [dressedRsField, St.Φ, flatControl] using this
  have hΦ0 : (R.x 0).Φ = 0 := by rw [R.init]; simp [rsInit, St.Φ]
  have hC0 : (R.x 0).C = ψ₀ * c₀ := by rw [R.init]; simp [rsInit, St.C]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := left_mem_Icc.mpr (by norm_num)
  have hΦ' : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ (1 + d.ε₁ s) * (sin (ψ₀ * flatStep s) / ψ₀) ∧
      (1 + d.ε₁ s) * (sin (ψ₀ * flatStep s) / ψ₀) ≤ 1.0015 / 2 := by
    intro s hs
    obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux s
    have hHs : flatStep s ≤ 1 / 2 := by
      have h1 := flatStep_monotone.1 hs.2.le
      have h2 := flatStep_symm (1 / 2)
      norm_num at h2; linarith
    have harg : 0 ≤ ψ₀ * flatStep s := mul_nonneg hψ.le hH0
    have hsin0 : 0 ≤ sin (ψ₀ * flatStep s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi harg (by nlinarith [Real.pi_gt_three])
    have hsin1 : sin (ψ₀ * flatStep s) ≤ ψ₀ * flatStep s := Real.sin_le harg
    have hq0 : 0 ≤ sin (ψ₀ * flatStep s) / ψ₀ := div_nonneg hsin0 hψ.le
    have hq1 : sin (ψ₀ * flatStep s) / ψ₀ ≤ 1 / 2 := by rw [div_le_iff₀ hψ]; nlinarith
    have hε := abs_le.mp (hb.eps1 s)
    refine ⟨mul_nonneg (by linarith [hε.1]) hq0, ?_⟩
    calc (1 + d.ε₁ s) * (sin (ψ₀ * flatStep s) / ψ₀) ≤ (1 + 0.0015) * (1 / 2) :=
          mul_le_mul (by linarith [hε.2]) hq1 hq0 (by norm_num)
      _ = 1.0015 / 2 := by norm_num
  have hΦm : MonotoneOn (fun s ↦ (R.x s).Φ) (Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivAt_nonneg hΦc hΦd (fun s hs ↦ (hΦ' s hs).1)
  have hg₁ : MonotoneOn (fun s ↦ 1.0015 * s / 2 - (R.x s).Φ) (Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivAt_nonneg (((continuousOn_const.mul continuousOn_id).div_const 2).sub hΦc)
      (fun s hs ↦ (((hasDerivAt_id s).const_mul (1.0015 : ℝ)).div_const 2).sub (hΦd s hs))
      (fun s hs ↦ by have := (hΦ' s hs).2; simp only [mul_one]; linarith)
  have hΦbd : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ (R.x t).Φ ∧ (R.x t).Φ ≤ 1.0015 * t / 2 := by
    intro t ht
    have h1 := hΦm h0I ht ht.1
    have h2 := hg₁ h0I ht ht.1
    simp only [hΦ0, mul_zero, zero_div, sub_zero] at h1 h2
    exact ⟨h1, by linarith⟩
  have hη : ∀ s, -0.002 ≤ d.ηadd s ∧ d.ηadd s ≤ 0.002 := fun s ↦ abs_le.mp (hb.eta s)
  have hg₂ : MonotoneOn (fun s ↦ (R.x s).C + 0.002 * s) (Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivAt_nonneg (hCc.add (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ (hCd s hs).add ((hasDerivAt_id s).const_mul (0.002 : ℝ)))
      (fun s hs ↦ by grind)
  have hg₃ : MonotoneOn (fun s ↦ 1.0015 * s ^ 2 / 4 + 0.002 * s - (R.x s).C) (Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivAt_nonneg
      ((((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 4).add
        (continuousOn_const.mul continuousOn_id)).sub hCc)
      (fun s hs ↦ (((((hasDerivAt_id s).pow 2).const_mul (1.0015 : ℝ)).div_const 4).add
        ((hasDerivAt_id s).const_mul (0.002 : ℝ))).sub (hCd s hs))
      (fun s hs ↦ by grind)
  intro t ht
  obtain ⟨h1, h2⟩ := hΦbd t ht
  have h3 := hg₂ h0I ht ht.1
  have h4 := hg₃ h0I ht ht.1
  simp only [hC0, mul_zero, add_zero] at h3 h4
  norm_num at h3 h4
  refine ⟨h1, h2, by linarith, by linarith⟩

/-- For a dressed pre-crossing run in the additive box `(0.0015, 0.002)` the ratio `V / Θ` at
`s = 1 / 2` lies in `[0, 0.075]`. -/
theorem flat_E1c_r_half_dressed (ψ₀ c₀ Θ₀ w : ℝ) (hbox : InBox ψ₀ c₀ w) (hΘ : 0 < Θ₀) (d : Dressing)
    (hb : d.InAdditiveBox 0.0015 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) (hsv : (1 / 2 : ℝ) ≤ R.sv) :
    0 ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ ∧ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ ≤ 0.075 := by
  obtain ⟨hxc, hxd⟩ := R.solves
  have hψ := hbox.ψ₀_pos
  have hψle := hbox.ψ₀_le
  obtain ⟨hc₀0, hc₀1⟩ := hbox.c₀_mem
  obtain ⟨hw0, hw1⟩ := hbox.w_mem
  have henv := flat_E1c_C_half_dressed_env_aux hψ hψle hb R hsv
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 R.sv := Icc_subset_Icc le_rfl hsv
  have hsub' : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 R.sv := Ioo_subset_Ioo le_rfl hsv
  have hΘc : ContinuousOn (fun s ↦ (R.x s).Θ) (Icc 0 (1 / 2)) :=
    ((continuous_apply 2).comp_continuousOn hxc).mono hsub
  have hVc : ContinuousOn (fun s ↦ (R.x s).V) (Icc 0 (1 / 2)) :=
    ((continuous_apply 3).comp_continuousOn hxc).mono hsub
  have hΘd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun s ↦ (R.x s).Θ)
      ((1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C)) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s (hsub' hs))) 2
    simpa [dressedRsField, St.Θ] using this
  have hVd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun s ↦ (R.x s).V)
      ((1 + d.ε₃ s) * (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ)) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s (hsub' hs))) 3
    simpa [dressedRsField, St.V] using this
  have hΘ0 : (R.x 0).Θ = Θ₀ := by rw [R.init]; simp [rsInit, St.Θ]
  have hV0 : (R.x 0).V = ψ₀ * (w * Θ₀) := by rw [R.init]; simp [rsInit, St.V]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := left_mem_Icc.mpr (by norm_num)
  have hhI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := right_mem_Icc.mpr (by norm_num)
  have hε₂ : ∀ s, -0.0015 ≤ d.ε₂ s ∧ d.ε₂ s ≤ 0.0015 := fun s ↦ abs_le.mp (hb.eps2 s)
  have hε₃ : ∀ s, -0.0015 ≤ d.ε₃ s ∧ d.ε₃ s ≤ 0.0015 := fun s ↦ abs_le.mp (hb.eps3 s)
  have hp : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ ψ₀ * flatControl s ∧ ψ₀ * flatControl s < π / 2 ∧
      0 ≤ sin (ψ₀ * flatControl s) / ψ₀ ∧ sin (ψ₀ * flatControl s) / ψ₀ ≤ 1 / 2 := by
    intro s hs
    obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux s
    have hHs : flatStep s ≤ 1 / 2 := by
      have h1 := flatStep_monotone.1 hs.2.le
      have h2 := flatStep_symm (1 / 2)
      norm_num at h2; linarith
    have harg : 0 ≤ ψ₀ * flatStep s := mul_nonneg hψ.le hH0
    have hlt : ψ₀ * flatStep s < π / 2 := by nlinarith [Real.pi_gt_three]
    have hsin0 : 0 ≤ sin (ψ₀ * flatStep s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi harg (by nlinarith [Real.pi_gt_three])
    have hsin1 : sin (ψ₀ * flatStep s) ≤ ψ₀ * flatStep s := Real.sin_le harg
    refine ⟨harg, hlt, div_nonneg hsin0 hψ.le, ?_⟩
    change sin (ψ₀ * flatStep s) / ψ₀ ≤ 1 / 2
    rw [div_le_iff₀ hψ]; nlinarith
  have hq : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      0 < torque ψ₀ (flatControl s) (R.x s).C ∧ torque ψ₀ (flatControl s) (R.x s).C ≤ 1.0005 := by
    intro s hs
    obtain ⟨h0, h1, hS0, hS1⟩ := hp s hs
    refine ⟨torque_pos hψ h0 h1 (R.before s ⟨hs.1.le, lt_of_lt_of_le hs.2 hsv⟩), ?_⟩
    obtain ⟨-, -, hClo, -⟩ := henv s ⟨hs.1.le, hs.2.le⟩
    have hCl : -0.001 ≤ (R.x s).C := by norm_num at hClo ⊢; nlinarith [hs.2]
    unfold torque
    rw [show (R.x s).C * sin (ψ₀ * flatControl s) / ψ₀ = (R.x s).C * (sin (ψ₀ * flatControl s) / ψ₀)
      by ring]
    have h := Real.cos_le_one (ψ₀ * flatControl s)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (R.x s).C + 0.001) hS0]
  have hmpos : ∀ s, 0 < feedDen ψ₀ (R.x s).C := fun s ↦
    add_pos_of_pos_of_nonneg (pow_pos hψ 2) (sq_nonneg _)
  have hPm : MonotoneOn (fun s ↦ (R.x s).Θ * (R.x s).V) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivAt_nonneg (hΘc.mul hVc) (fun s hs ↦ (hΘd s hs).mul (hVd s hs)) ?_
    intro s hs
    have h1 : 0 ≤ (1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C) * (R.x s).V := by
      rw [mul_assoc, div_mul_eq_mul_div]
      exact mul_nonneg (by linarith [(hε₂ s).1]) (div_nonneg (mul_self_nonneg _) (hmpos s).le)
    have h2 : 0 ≤ (R.x s).Θ *
        ((1 + d.ε₃ s) * (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ)) := by
      have := mul_nonneg (by linarith [(hε₃ s).1] : (0 : ℝ) ≤ 1 + d.ε₃ s) (hq s hs).1.le
      nlinarith [mul_self_nonneg ((R.x s).Θ)]
    linarith
  have hPnn : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ (R.x s).Θ * (R.x s).V := by
    intro s hs
    have := hPm h0I hs hs.1
    simp only [hΘ0, hV0] at this
    have h0 : 0 ≤ Θ₀ * (ψ₀ * (w * Θ₀)) := by positivity
    linarith
  have hQm : MonotoneOn (fun s ↦ (R.x s).Θ ^ 2) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivAt_nonneg (hΘc.pow 2) (fun s hs ↦ (hΘd s hs).pow 2) ?_
    intro s hs
    change 0 ≤ ((2 : ℕ) : ℝ) * (R.x s).Θ ^ (2 - 1) *
        ((1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C))
    rw [show ((2 : ℕ) : ℝ) * (R.x s).Θ ^ (2 - 1) *
        ((1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C))
      = 2 * (1 + d.ε₂ s) * ((R.x s).Θ * (R.x s).V) / feedDen ψ₀ (R.x s).C by norm_num; ring]
    refine div_nonneg (mul_nonneg (by linarith [(hε₂ s).1]) (hPnn s ⟨hs.1.le, hs.2.le⟩))
        (hmpos s).le
  have hΘpos : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 < (R.x s).Θ := by
    intro s hs
    by_contra hneg
    push Not at hneg
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hs.1 (hΘc.mono (Icc_subset_Icc le_rfl hs.2))
      ⟨hneg, by rw [hΘ0]; exact hΘ.le⟩
    have hcI : c ∈ Icc (0 : ℝ) (1 / 2) := ⟨hc.1, hc.2.trans hs.2⟩
    have := hQm h0I hcI hc.1
    have hc0' : (R.x c).Θ = 0 := by simpa using hc0
    simp only [hΘ0] at this
    rw [hc0'] at this
    nlinarith
  have hVnn : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ (R.x s).V := by
    intro s hs
    by_contra hneg
    push Not at hneg
    nlinarith [hPnn s hs, mul_pos (hΘpos s hs) (neg_pos.mpr hneg)]
  have hrd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun s ↦ (R.x s).V / (R.x s).Θ)
      (((1 + d.ε₃ s) * (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ) * (R.x s).Θ
        - (R.x s).V * ((1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C))) / (R.x s).Θ ^ 2) s :=
    fun s hs ↦ (hVd s hs).div (hΘd s hs) (hΘpos s ⟨hs.1.le, hs.2.le⟩).ne'
  have hrc : ContinuousOn (fun s ↦ (R.x s).V / (R.x s).Θ) (Icc 0 (1 / 2)) :=
    hVc.div hΘc (fun s hs ↦ (hΘpos s hs).ne')
  have hbar : ∀ t ∈ Icc (0 : ℝ) (1 / 2), (R.x t).V / (R.x t).Θ - 0.075 ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ ((1 + d.ε₃ s) * (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ) * (R.x s).Θ
        - (R.x s).V * ((1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C))) / (R.x s).Θ ^ 2)
      one_pos (hrc.sub continuousOn_const) ?_ ?_
    · rw [hV0, hΘ0, show ψ₀ * (w * Θ₀) / Θ₀ = ψ₀ * w by field_simp]
      nlinarith
    · intro t ht hP _
      refine ⟨(hrd t ht).sub_const _, ?_⟩
      have htI : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.le⟩
      have hΘt := hΘpos t htI
      obtain ⟨-, -, hClo, hChi⟩ := henv t htI
      have hC1 : -0.001 ≤ (R.x t).C := by norm_num at hClo ⊢; nlinarith [ht.2]
      have hC2 : (R.x t).C ≤ 0.0736 := by norm_num at hChi ⊢; nlinarith [ht.2, ht.1]
      set r := (R.x t).V / (R.x t).Θ with hr
      have hVeq : (R.x t).V = r * (R.x t).Θ := by rw [hr]; field_simp
      have hmq := hmpos t
      have hm : feedDen ψ₀ (R.x t).C ≤ 0.00551696 := by
        unfold feedDen; nlinarith
      have hr2 : 0.005625 ≤ r ^ 2 := by nlinarith
      have hratio : 0.005625 / 0.00551696 ≤ r ^ 2 / feedDen ψ₀ (R.x t).C :=
        calc (0.005625 : ℝ) / 0.00551696 ≤ 0.005625 / feedDen ψ₀ (R.x t).C :=
              div_le_div_of_nonneg_left (by norm_num) hmq hm
          _ ≤ r ^ 2 / feedDen ψ₀ (R.x t).C := div_le_div_of_nonneg_right hr2 hmq.le
      obtain ⟨hq0, hq1⟩ := hq t ht
      have hA : (1 + d.ε₃ t) * torque ψ₀ (flatControl t) (R.x t).C ≤ 1.0015 * 1.0005 :=
        mul_le_mul (by linarith [(hε₃ t).2]) hq1 hq0.le (by norm_num)
      have hB : 0.9985 * (r ^ 2 / feedDen ψ₀ (R.x t).C)
          ≤ (1 + d.ε₂ t) * (r ^ 2 / feedDen ψ₀ (R.x t).C) :=
        mul_le_mul_of_nonneg_right (by linarith [(hε₂ t).1]) (div_nonneg (sq_nonneg _) hmq.le)
      have key : ((1 + d.ε₃ t) * (torque ψ₀ (flatControl t) (R.x t).C * (R.x t).Θ) * (R.x t).Θ
          - (R.x t).V * ((1 + d.ε₂ t) * ((R.x t).V / feedDen ψ₀ (R.x t).C))) / (R.x t).Θ ^ 2
          = (1 + d.ε₃ t) * torque ψ₀ (flatControl t) (R.x t).C
            - (1 + d.ε₂ t) * (r ^ 2 / feedDen ψ₀ (R.x t).C) := by
        rw [hVeq]; field_simp
      change ((1 + d.ε₃ t) * (torque ψ₀ (flatControl t) (R.x t).C * (R.x t).Θ) * (R.x t).Θ
          - (R.x t).V * ((1 + d.ε₂ t) * ((R.x t).V / feedDen ψ₀ (R.x t).C))) / (R.x t).Θ ^ 2 ≤ 0
      rw [key]
      nlinarith
  refine ⟨div_nonneg (hVnn _ hhI) (hΘpos _ hhI).le, ?_⟩
  linarith [hbar (1 / 2) hhI]

/-- The hold control `arctan (ψ₀ / C) / ψ₀` makes the torque exactly zero, for any nonzero `ψ₀` and
`C`. -/
theorem holdTrajectory_exists_torque_aux {ψ₀ C : ℝ} (hψ : ψ₀ ≠ 0) (hC : C ≠ 0) :
    torque ψ₀ (holdControl ψ₀ C) C = 0 := by
  unfold torque holdControl
  rw [mul_div_cancel₀ _ hψ, Real.cos_arctan, Real.sin_arctan]
  field_simp
  ring

/-- The arctangent is `1`-Lipschitz: `|arctan x - arctan y| ≤ |x - y|`. -/
theorem holdTrajectory_exists_arctan_aux (x y : ℝ) : |arctan x - arctan y| ≤ |x - y| := by
  have key : ∀ t : ℝ, ‖deriv Real.arctan t‖ ≤ 1 := by
    intro t
    rw [(Real.hasDerivAt_arctan t).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg t]) (by positivity)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.arctan) (s := Set.univ)
    (fun t _ ↦ (Real.hasDerivAt_arctan t).differentiableAt) (fun t _ ↦ key t) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- For `0 < ψ₀ ≤ 1 / 100` the tangent of `ψ₀` is positive and `1 ≤ tan ψ₀ / ψ₀ ≤ 10 / 9`. -/
theorem flat_E1g_smallD_tau_aux {ψ₀ : ℝ} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) :
    0 < tan ψ₀ ∧ 1 ≤ tan ψ₀ / ψ₀ ∧ tan ψ₀ / ψ₀ ≤ 10 / 9 := by
  have hpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 < tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ hpi
  refine ⟨htan, ?_, ?_⟩
  · rw [le_div_iff₀ hψ, one_mul]; exact Real.le_tan hψ.le hpi
  · have hcos : 9 / 10 ≤ cos ψ₀ := by cas
    have hcpos : 0 < cos ψ₀ := by linarith
    have hsin : sin ψ₀ ≤ ψ₀ := Real.sin_le hψ.le
    rw [div_le_iff₀ hψ, Real.tan_eq_sin_div_cos, div_le_iff₀ hcpos]
    nlinarith

/-- Bounds on the over-tilt target when `Cv * (tan ψ₀ / ψ₀) = 1` and `C ≥ Cv`, at every `u`:
`flatBeta ≥ 1`, its excess over `1` is at most `(tan ψ₀ / ψ₀) (C - Cv) + 4 σv D / 27`, and it is at
most `C (tan ψ₀ / ψ₀) (1 + 4 σv D / 27)`. Outside `[0, D]` the hump is switched off. -/
theorem flat_E1g_smallD_beta_aux {ψ₀ σv D u C Cv : ℝ} (hτ : Cv * (tan ψ₀ / ψ₀) = 1)
    (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv) (hD : 0 < D) (hC : Cv ≤ C) :
    1 ≤ flatBeta ψ₀ σv D u C ∧
      flatBeta ψ₀ σv D u C - 1 ≤ (tan ψ₀ / ψ₀) * (C - Cv) + 4 * σv * D / 27 ∧
      flatBeta ψ₀ σv D u C ≤ C * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27) := by
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
  obtain ⟨h0', h1'⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
  have hbh : 0 ≤ 4 * σv * D / 27 := by positivity
  have hu0pos : (0 : ℝ) < u0 := by norm_num [u0]
  -- The hump term, weighted by the step at `u / u0`, lies in `[0, (4 σv D / 27) H(u / u0)]`.
  have hX : 0 ≤ bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) * flatStep (u / u0) ∧
      bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) * flatStep (u / u0) ≤
        4 * σv * D / 27 * flatStep (u / u0) := by
    rcases lt_or_ge u 0 with hu | hu0
    · rw [flatStep_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg hu.le hu0pos.le)]
      simp
    rcases le_or_gt u D with huD | huD
    · have hb0 : 0 ≤ bProfile σv D u := bProfile_nonneg hσ hu0
      have hb1 : bProfile σv D u ≤ 4 * σv * D / 27 := bProfile_le_bhat hσ hD hu0 huD
      have hh0 : 0 ≤ bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) :=
        mul_nonneg hb0 (by linarith)
      have hh1 : bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) ≤ 4 * σv * D / 27 :=
        (mul_le_of_le_one_right hb0 (by linarith)).trans hb1
      exact ⟨mul_nonneg hh0 h0, mul_le_mul_of_nonneg_right hh1 h0⟩
    · rw [flatStep_of_one_le _ (by rw [le_div_iff₀ hu0pos]; linarith)]
      simp only [sub_self, mul_zero, zero_mul, le_refl, true_and]
      exact mul_nonneg hbh h0
  obtain ⟨hX0, hX1⟩ := hX
  have hCτ : 1 ≤ C * (tan ψ₀ / ψ₀) := by nlinarith
  have e : flatBeta ψ₀ σv D u C = C * (tan ψ₀ / ψ₀) * (1 - flatStep (u / u0)) + flatStep (u / u0)
      + bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) * flatStep (u / u0) := by
    unfold flatBeta flatHump; ring
  rw [e]
  refine ⟨by nlinarith, ?_, by nlinarith [mul_nonneg hbh h0, mul_nonneg hbh (sub_nonneg.2 h1)]⟩
  have : C * (tan ψ₀ / ψ₀) - 1 = (tan ψ₀ / ψ₀) * (C - Cv) := by linear_combination hτ
  nlinarith [mul_nonneg hbh (sub_nonneg.2 h1)]

/-- For `C ≥ 0` the window denominator `otDen ψ₀ b C` is at least `C`. -/
theorem flat_E1g_smallD_den_aux {ψ₀ b C : ℝ} (hC : 0 ≤ C) : C ≤ otDen ψ₀ b C := by
  unfold otDen
  calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
    _ ≤ Real.sqrt (C ^ 2 + ψ₀ ^ 2 * (1 + b) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ψ₀ * (1 + b))])

/-- Pointwise bounds on the window coefficients for a short hump with `4 σv D / 27 ≤ 1`, `C ≥ Cv`
and `τ = tan ψ₀ / ψ₀ = 1 / Cv`. They are `1 ≤ β`, the excess bound of `flat_E1g_smallD_beta_aux`,
`β / ρ ≤ 2 τ`, `0 ≤ γ ≤ β - 1` and `0 ≤ α ≤ τ ^ 2`. -/
theorem flat_E1g_smallD_point_aux {ψ₀ σv D u C Cv τ : ℝ} (hτ_def : τ = tan ψ₀ / ψ₀)
    (hCvτ : Cv * τ = 1) (hτ0 : 0 ≤ τ) (hCv0 : 0 < Cv) (hinvCv : 1 / Cv = τ) (hσ0 : 0 ≤ σv)
    (hbh : 4 * σv * D / 27 ≤ 1) (hD0 : 0 < D) (hCt : Cv ≤ C) :
    1 ≤ flatBeta ψ₀ σv D u C ∧
      flatBeta ψ₀ σv D u C - 1 ≤ τ * (C - Cv) + 4 * σv * D / 27 ∧
      flatBeta ψ₀ σv D u C / otDen ψ₀ (flatBeta ψ₀ σv D u C - 1) C ≤ 2 * τ ∧
      0 ≤ flatPruferGamma ψ₀ (flatBeta ψ₀ σv D u C) C ∧
      flatPruferGamma ψ₀ (flatBeta ψ₀ σv D u C) C ≤ flatBeta ψ₀ σv D u C - 1 ∧
      0 ≤ pruferAlpha ψ₀ C ∧ pruferAlpha ψ₀ C ≤ τ ^ 2 := by
  have hCpos : 0 < C := lt_of_lt_of_le hCv0 hCt
  set β := flatBeta ψ₀ σv D u C
  obtain ⟨hβ1, hβ2, hβ3⟩ := flat_E1g_smallD_beta_aux (ψ₀ := ψ₀) (σv := σv) (D := D)
    (u := u) (C := C) (hτ_def ▸ hCvτ) (hτ_def ▸ hτ0) hσ0 hD0 hCt
  rw [← hτ_def] at hβ2 hβ3
  have hden : C ≤ otDen ψ₀ (β - 1) C := flat_E1g_smallD_den_aux hCpos.le
  have hdenpos : 0 < otDen ψ₀ (β - 1) C := lt_of_lt_of_le hCpos hden
  have hβ0 : 0 ≤ β := by linarith
  refine ⟨hβ1, hβ2, ?_, ?_, ?_, ?_, ?_⟩
  · calc β / otDen ψ₀ (β - 1) C ≤ β / C := div_le_div_of_nonneg_left hβ0 hCpos hden
      _ ≤ 2 * τ := by
        rw [div_le_iff₀ hCpos]
        have hCτ : 1 ≤ C * τ := by nlinarith
        nlinarith
  · unfold flatPruferGamma
    exact div_nonneg (mul_nonneg hCpos.le (by linarith)) hdenpos.le
  · unfold flatPruferGamma
    calc C * (β - 1) / otDen ψ₀ (β - 1) C ≤ C * (β - 1) / C :=
          div_le_div_of_nonneg_left (mul_nonneg hCpos.le (by linarith)) hCpos hden
      _ = β - 1 := by field_simp
  · unfold pruferAlpha feedDen; positivity
  · unfold pruferAlpha feedDen
    have : τ ^ 2 = 1 / Cv ^ 2 := by rw [one_div, ← inv_pow, ← one_div, hinvCv]
    rw [this]
    apply one_div_le_one_div_of_le (pow_pos hCv0 2)
    have := pow_le_pow_left₀ hCv0.le hCt 2
    linarith [sq_nonneg ψ₀]

end ReducedSystem
end BoussinesqBlowup
