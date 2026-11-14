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
import BoussinesqBlowup.Original.ReducedSystem.Prufer
import BoussinesqBlowup.Original.Kit.ODE
import BoussinesqBlowup.Original.OverTiltProfile

public import BoussinesqBlowup.Original.ReducedSystem.Dressed.Manoeuvre.Basic

/-!
# First estimates of the flat run

At a box point, an undressed pre-crossing run with crossing time at least `1 / 2` has
`0 ≤ V / Θ ≤ 0.0732` at `s = 1 / 2` (`flat_E1c_r_half`), and in the additive box `(0.0015, 0.002)`
the dressed ratio lies in `[0, 0.075]` (`flat_E1c_r_half_dressed`). For short humps,
`flat_E1g_smallD` gives a lower barrier for the undressed shooting angle. The hold control makes
the torque vanish (`holdTrajectory_exists_torque_aux`). The dressings, the flat manoeuvre and the
smooth step are in `BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre.Basic`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff
namespace BoussinesqBlowup
namespace ReducedSystem

/-- At a box point, an undressed pre-crossing run with crossing time at least `1 / 2` has
`0 ≤ V / Θ ≤ 0.0732` at `s = 1 / 2`. The proof is a barrier argument: at the level `0.0732`, which
exceeds `√(ψ₀ ^ 2 + C ^ 2)` there, the Riccati equation (5.6) makes the ratio decrease. -/
theorem flat_E1c_r_half (ψ₀ c₀ Θ₀ w : ℝ) (hbox : InBox ψ₀ c₀ w) (hΘ : 0 < Θ₀)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial) (hsv : (1 / 2 : ℝ) ≤ R.sv) :
    0 ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ ∧ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ ≤ 0.0732 := by
  obtain ⟨hxc, hxd⟩ := R.solves
  have hψ := hbox.ψ₀_pos
  have hψle := hbox.ψ₀_le
  obtain ⟨hc₀0, hc₀1⟩ := hbox.c₀_mem
  obtain ⟨hw0, hw1⟩ := hbox.w_mem
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 R.sv := Icc_subset_Icc le_rfl hsv
  have hsub' : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 R.sv := Ioo_subset_Ioo le_rfl hsv
  have hCc : ContinuousOn (fun s ↦ (R.x s).C) (Icc 0 (1 / 2)) :=
    ((continuous_apply 0).comp_continuousOn hxc).mono hsub
  have hΦc : ContinuousOn (fun s ↦ (R.x s).Φ) (Icc 0 (1 / 2)) :=
    ((continuous_apply 1).comp_continuousOn hxc).mono hsub
  have hΘc : ContinuousOn (fun s ↦ (R.x s).Θ) (Icc 0 (1 / 2)) :=
    ((continuous_apply 2).comp_continuousOn hxc).mono hsub
  have hVc : ContinuousOn (fun s ↦ (R.x s).V) (Icc 0 (1 / 2)) :=
    ((continuous_apply 3).comp_continuousOn hxc).mono hsub
  have hCd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun s ↦ (R.x s).C) ((R.x s).Φ) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s (hsub' hs))) 0
    simpa [dressedRsField, St.C, Dressing.trivial, Dressing.η] using this
  have hΦd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ (R.x s).Φ) (sin (ψ₀ * flatStep s) / ψ₀) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s (hsub' hs))) 1
    simpa [dressedRsField, St.Φ, Dressing.trivial, flatControl] using this
  have hΘd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ (R.x s).Θ) ((R.x s).V / feedDen ψ₀ (R.x s).C) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s (hsub' hs))) 2
    simpa [dressedRsField, St.Θ, Dressing.trivial] using this
  have hVd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ (R.x s).V) (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s (hsub' hs))) 3
    simpa [dressedRsField, St.V, Dressing.trivial] using this
  have hΘ0 : (R.x 0).Θ = Θ₀ := by rw [R.init]; simp [rsInit, St.Θ]
  have hV0 : (R.x 0).V = ψ₀ * (w * Θ₀) := by rw [R.init]; simp [rsInit, St.V]
  have hC0 : (R.x 0).C = ψ₀ * c₀ := by rw [R.init]; simp [rsInit, St.C]
  have hΦ0 : (R.x 0).Φ = 0 := by rw [R.init]; simp [rsInit, St.Φ]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := left_mem_Icc.mpr (by norm_num)
  have hhI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := right_mem_Icc.mpr (by norm_num)
  have hp : ∀ s, 0 ≤ ψ₀ * flatControl s ∧ ψ₀ * flatControl s ≤ 1 / 100 := by
    intro s
    obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux s
    change 0 ≤ ψ₀ * flatStep s ∧ ψ₀ * flatStep s ≤ 1 / 100
    exact ⟨mul_nonneg hψ.le h0, by nlinarith⟩
  have hΦm : MonotoneOn (fun s ↦ (R.x s).Φ) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivAt_nonneg hΦc hΦd (fun s _ ↦ div_nonneg ?_ hψ.le)
    have h2 := (hp s).2
    exact Real.sin_nonneg_of_nonneg_of_le_pi (hp s).1
      (by change ψ₀ * flatControl s ≤ π; linarith [Real.pi_gt_three])
  have hCm : MonotoneOn (fun s ↦ (R.x s).C) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivAt_nonneg hCc hCd (fun s hs ↦ ?_)
    have := hΦm h0I ⟨hs.1.le, hs.2.le⟩ hs.1.le
    simp only [hΦ0] at this; exact this
  have hChalf := flat_E1c_C_half ψ₀ c₀ Θ₀ w hψ R hsv
  have hψc : ψ₀ * c₀ ≤ 1 / 100 := by nlinarith
  have hCbd : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ (R.x s).C ∧ (R.x s).C ≤ 0.0725 := by
    intro s hs
    have h1 := hCm h0I hs hs.1
    have h2 := hCm hs hhI hs.2
    simp only [hC0] at h1 h2
    exact ⟨by nlinarith, by norm_num at hChalf ⊢; linarith⟩
  have hq : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      0 < torque ψ₀ (flatControl s) (R.x s).C ∧ torque ψ₀ (flatControl s) (R.x s).C ≤ 1 := by
    intro s hs
    have hlt : ψ₀ * flatControl s < π / 2 := by linarith [(hp s).2, Real.pi_gt_three]
    refine ⟨torque_pos hψ (hp s).1 hlt
        (R.before s ⟨hs.1.le, lt_of_lt_of_le hs.2 hsv⟩), ?_⟩
    unfold torque
    have hsin : 0 ≤ sin (ψ₀ * flatControl s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (hp s).1 (by linarith [(hp s).2, Real.pi_gt_three])
    have : 0 ≤ (R.x s).C * sin (ψ₀ * flatControl s) / ψ₀ :=
      div_nonneg (mul_nonneg (hCbd s ⟨hs.1.le, hs.2.le⟩).1 hsin) hψ.le
    linarith [Real.cos_le_one (ψ₀ * flatControl s)]
  have hmpos : ∀ s, 0 < feedDen ψ₀ (R.x s).C := fun s ↦
    add_pos_of_pos_of_nonneg (pow_pos hψ 2) (sq_nonneg _)
  have hPm : MonotoneOn (fun s ↦ (R.x s).Θ * (R.x s).V) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivAt_nonneg (hΘc.mul hVc) (fun s hs ↦ (hΘd s hs).mul (hVd s hs)) ?_
    intro s hs
    have h1 : 0 ≤ (R.x s).V / feedDen ψ₀ (R.x s).C * (R.x s).V := by
      rw [div_mul_eq_mul_div]; exact div_nonneg (mul_self_nonneg _) (hmpos s).le
    have h2 : 0 ≤ (R.x s).Θ * (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ) := by
      nlinarith [(hq s hs).1, mul_self_nonneg ((R.x s).Θ)]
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
    change 0 ≤ ((2 : ℕ) : ℝ) * (R.x s).Θ ^ (2 - 1) * ((R.x s).V / feedDen ψ₀ (R.x s).C)
    rw [show ((2 : ℕ) : ℝ) * (R.x s).Θ ^ (2 - 1) * ((R.x s).V / feedDen ψ₀ (R.x s).C)
      = 2 * ((R.x s).Θ * (R.x s).V) / feedDen ψ₀ (R.x s).C by norm_num; ring]
    exact div_nonneg (by linarith [hPnn s ⟨hs.1.le, hs.2.le⟩]) (hmpos s).le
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
      ((torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ * (R.x s).Θ
        - (R.x s).V * ((R.x s).V / feedDen ψ₀ (R.x s).C)) / (R.x s).Θ ^ 2) s :=
    fun s hs ↦ (hVd s hs).div (hΘd s hs) (hΘpos s ⟨hs.1.le, hs.2.le⟩).ne'
  have hrc : ContinuousOn (fun s ↦ (R.x s).V / (R.x s).Θ) (Icc 0 (1 / 2)) :=
    hVc.div hΘc (fun s hs ↦ (hΘpos s hs).ne')
  have hbar : ∀ t ∈ Icc (0 : ℝ) (1 / 2), (R.x t).V / (R.x t).Θ - 0.0732 ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ * (R.x s).Θ
        - (R.x s).V * ((R.x s).V / feedDen ψ₀ (R.x s).C)) / (R.x s).Θ ^ 2)
      one_pos (hrc.sub continuousOn_const) ?_ ?_
    · rw [hV0, hΘ0, show ψ₀ * (w * Θ₀) / Θ₀ = ψ₀ * w by field_simp]
      nlinarith
    · intro t ht hP _
      refine ⟨(hrd t ht).sub_const _, ?_⟩
      have htI : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.le⟩
      have hΘt := hΘpos t htI
      obtain ⟨hC1, hC2⟩ := hCbd t htI
      set r := (R.x t).V / (R.x t).Θ with hr
      have hVeq : (R.x t).V = r * (R.x t).Θ := by rw [hr]; field_simp
      have hm : feedDen ψ₀ (R.x t).C ≤ 0.0732 ^ 2 := by
        unfold feedDen; nlinarith
      have hmq := hmpos t
      have hratio : 1 < r ^ 2 / feedDen ψ₀ (R.x t).C := by
        rw [one_lt_div hmq]; nlinarith
      have hq1 := (hq t ht).2
      have key : (torque ψ₀ (flatControl t) (R.x t).C * (R.x t).Θ * (R.x t).Θ
          - (R.x t).V * ((R.x t).V / feedDen ψ₀ (R.x t).C)) / (R.x t).Θ ^ 2
          = torque ψ₀ (flatControl t) (R.x t).C - r ^ 2 / feedDen ψ₀ (R.x t).C := by grind
      change (torque ψ₀ (flatControl t) (R.x t).C * (R.x t).Θ * (R.x t).Θ
          - (R.x t).V * ((R.x t).V / feedDen ψ₀ (R.x t).C)) / (R.x t).Θ ^ 2 ≤ 0
      rw [key]; linarith
  refine ⟨div_nonneg (hVnn _ hhI) (hΘpos _ hhI).le, ?_⟩
  linarith [hbar (1 / 2) hhI]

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

/-- The dressed form of `flat_E1c_r_half`: in the additive box `(0.0015, 0.002)` the ratio `V / Θ`
at `s = 1 / 2` lies in `[0, 0.075]`. -/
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

/-- A lower barrier for the undressed shooting angle at short hump lengths. Take `0 < ψ₀ ≤ 1 / 100`
and a crossing state with `C = Cv = ψ₀ / tan ψ₀`, `0 ≤ Φ ≤ 3 / 2`, `Θ > 0` and `V > 0`. Set
`rv = V / Θ`, `τ = tan ψ₀ / ψ₀`, `σv = coastSigma ψ₀ xv` and
`lb D = arctan rv - τ (Φ + 2 D / Cv) D ^ 2 / 2 - D (4 σv D / 27 + rv ^ 2 / Cv ^ 2)`. For
`D ∈ (0, 0.28]` with `lb` positive on `(0, D]`, every shooting value at `D` is at least `lb D`.

The numerical part uses it for the short humps that the certificates do not enclose. -/
theorem flat_E1g_smallD (ψ₀ sv : ℝ) (xv : St) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100)
    (hC : xv.C = ψ₀ / tan ψ₀) (hΦ : 0 ≤ xv.Φ) (hΦ' : xv.Φ ≤ 3 / 2) (hΘ : 0 < xv.Θ) (hV : 0 < xv.V) :
    let Cv := ψ₀ / tan ψ₀
    let rv := xv.V / xv.Θ
    let σv := coastSigma ψ₀ xv
    let lb : ℝ → ℝ := fun D ↦
      arctan rv - (tan ψ₀ / ψ₀) * (xv.Φ + 2 * D / Cv) * D ^ 2 / 2 -
        D * (4 * σv * D / 27 + rv ^ 2 / Cv ^ 2)
    ∀ D ∈ Ioc (0 : ℝ) 0.28, (∀ D' ∈ Ioc (0 : ℝ) D, 0 < lb D') →
      ∀ g, FlatShootingValue ψ₀ σv sv Dressing.trivial xv D g → lb D ≤ g := by
  intro Cv rv σv lb D hD hlb g hg
  have hlbD : lb D = arctan rv - (tan ψ₀ / ψ₀) * (xv.Φ + 2 * D / Cv) * D ^ 2 / 2
      - D * (4 * σv * D / 27 + rv ^ 2 / Cv ^ 2) := rfl
  have hlb0 : 0 < lb D := hlb D ⟨hD.1, le_rfl⟩
  rw [hlbD] at hlb0 ⊢
  have hCv : Cv = ψ₀ / tan ψ₀ := rfl
  have hrv : rv = xv.V / xv.Θ := rfl
  have hσv' : σv = xv.Φ * tan ψ₀ / ψ₀ := rfl
  clear hlb hlbD
  clear_value Cv rv σv lb
  clear lb
  obtain ⟨y, ϑ, ⟨hy0, hyc, hyd⟩, ⟨hϑ0, hϑc, hϑd⟩, hgϑ⟩ := hg
  obtain ⟨hD0, hD1⟩ := hD
  have hsvD : sv ≤ sv + D := by linarith
  obtain ⟨htan, hτ1, hτ2⟩ := flat_E1g_smallD_tau_aux hψ hψ'
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = tan ψ₀ / ψ₀ := ⟨_, rfl⟩
  rw [← hτ_def] at hτ1 hτ2
  have hτ0 : 0 ≤ τ := by linarith
  have hCvτ : Cv * τ = 1 := by grind
  have hCv0 : 0 < Cv := by rw [hCv]; exact div_pos hψ htan
  have hinvCv : 1 / Cv = τ := by grind
  have hrv0 : 0 < rv := by rw [hrv]; exact div_pos hV hΘ
  have hσv : σv = xv.Φ * τ := by rw [hσv', hτ_def]; ring
  have hσ0 : 0 ≤ σv := by rw [hσv]; exact mul_nonneg hΦ hτ0
  have hbh : 4 * σv * D / 27 ≤ 1 := by rw [hσv]; nlinarith [mul_nonneg hΦ hτ0]
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv (sv + D)) :=
    (continuous_apply 1).comp_continuousOn hyc
  have hCd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).C) ((y t).Φ) t := by
    intro t ht
    have := (hasDerivAt_pi.1 (hyd t ht)) 0
    simpa [flatOverTiltField, St.C, Dressing.trivial, Dressing.η] using this
  have hΦd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).Φ)
      (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C) t := by
    intro t ht
    have := (hasDerivAt_pi.1 (hyd t ht)) 1
    simpa [flatOverTiltField, St.Φ, Dressing.trivial] using this
  have hϑd' : ∀ t ∈ Ioo sv (sv + D), HasDerivAt ϑ
      (-(flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C) (y t).C * cos (ϑ t) ^ 2
        + pruferAlpha ψ₀ (y t).C * sin (ϑ t) ^ 2)) t := by
    intro t ht
    have := hϑd t ht
    simpa [Dressing.trivial] using this
  have hysvC : (y sv).C = Cv := by rw [hy0, hCv]; exact hC
  have hysvΦ : (y sv).Φ = xv.Φ := by rw [hy0]
  have hϑsv : ϑ sv = arctan rv := by rw [hϑ0, hy0, hrv]
  have hmono := flatRealizedControl_smooth_engine_aux hCc hΦc hCd hΦd
    (fun t ht hCt ↦ div_nonneg (flatRealizedControl_smooth_beta_aux hψ (by linarith) hσ0
      (by linarith [ht.1]) hCt.le) (Real.sqrt_nonneg _))
    (by simp only [hysvC]; exact hCv0) (by simp only [hysvΦ]; exact hΦ)
  simp only [hysvC, hysvΦ] at hmono
  have hpt : ∀ t ∈ Ioo sv (sv + D),
      1 ≤ flatBeta ψ₀ σv D (t - sv) (y t).C ∧
      flatBeta ψ₀ σv D (t - sv) (y t).C - 1 ≤ τ * ((y t).C - Cv) + 4 * σv * D / 27 ∧
      flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C ≤ 2 * τ ∧
      0 ≤ flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C) (y t).C ∧
      flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C) (y t).C
        ≤ flatBeta ψ₀ σv D (t - sv) (y t).C - 1 ∧
      0 ≤ pruferAlpha ψ₀ (y t).C ∧ pruferAlpha ψ₀ (y t).C ≤ τ ^ 2 := fun t ht ↦
    flat_E1g_smallD_point_aux hτ_def hCvτ hτ0 hCv0 hinvCv hσ0 hbh hD0
      (hmono t ⟨ht.1.le, ht.2.le⟩).1
  have hg₁ : MonotoneOn (fun s ↦ xv.Φ + 2 * τ * (s - sv) - (y s).Φ) (Icc sv (sv + D)) :=
    monotoneOn_of_hasDerivAt_nonneg ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).sub hΦc)
      (fun s hs ↦ (((hasDerivAt_id s).sub_const sv).const_mul (2 * τ) |>.const_add xv.Φ).sub
        (hΦd s hs))
      (fun s hs ↦ by have := (hpt s hs).2.2.1; simp only [mul_one]; linarith)
  have hΦub : ∀ s ∈ Icc sv (sv + D), (y s).Φ ≤ xv.Φ + 2 * τ * (s - sv) := by
    intro s hs
    have := hg₁ (left_mem_Icc.mpr hsvD) hs hs.1
    simp only [sub_self, mul_zero, add_zero, hysvΦ] at this
    linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ, K = τ * (xv.Φ + 2 * τ * D) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]; exact mul_nonneg hτ0 (add_nonneg hΦ (mul_nonneg (mul_nonneg zero_le_two hτ0) hD0.le))
  have hg₂ : MonotoneOn (fun s ↦ Cv + (xv.Φ + 2 * τ * D) * (s - sv) - (y s).C) (Icc sv (sv + D)) :=
    monotoneOn_of_hasDerivAt_nonneg ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).sub hCc)
      (fun s hs ↦ (((hasDerivAt_id s).sub_const sv).const_mul (xv.Φ + 2 * τ * D)
        |>.const_add Cv).sub (hCd s hs))
      (fun s hs ↦ by
        have := hΦub s ⟨hs.1.le, hs.2.le⟩
        have h2 : 2 * τ * (s - sv) ≤ 2 * τ * D :=
          mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by linarith)
        simp only [mul_one]
        linarith)
  have hCub : ∀ s ∈ Icc sv (sv + D), (y s).C ≤ Cv + (xv.Φ + 2 * τ * D) * (s - sv) := by
    intro s hs
    have := hg₂ (left_mem_Icc.mpr hsvD) hs hs.1
    simp only [sub_self, mul_zero, add_zero, hysvC] at this
    linarith
  have hϑm : MonotoneOn (fun s ↦ -ϑ s) (Icc sv (sv + D)) :=
    monotoneOn_of_hasDerivAt_nonneg hϑc.neg (fun s hs ↦ (hϑd' s hs).neg)
      (fun s hs ↦ by
        obtain ⟨-, -, -, hγ0, -, hα0, -⟩ := hpt s hs
        have := mul_nonneg hγ0 (sq_nonneg (cos (ϑ s)))
        have := mul_nonneg hα0 (sq_nonneg (sin (ϑ s)))
        linarith)
  have hϑle : ∀ s ∈ Icc sv (sv + D), ϑ s ≤ arctan rv := by
    intro s hs
    have h2 : -ϑ sv ≤ -ϑ s := hϑm (left_mem_Icc.mpr hsvD) hs hs.1
    rw [hϑsv] at h2
    linarith only [h2]
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℝ, K = 4 * σv * D / 27 + rv ^ 2 * τ ^ 2 := ⟨_, rfl⟩
  have h427 : 0 ≤ 4 * σv * D / 27 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hσ0) hD0.le) (by norm_num)
  have hK₂0 : 0 ≤ K₂ := by cas
  have hlbD : arctan rv - (tan ψ₀ / ψ₀) * (xv.Φ + 2 * D / Cv) * D ^ 2 / 2
        - D * (4 * σv * D / 27 + rv ^ 2 / Cv ^ 2) = arctan rv - K₁ * D ^ 2 / 2 - K₂ * D := by
    rw [hK₁, hK₂, ← hτ_def, show 2 * D / Cv = 2 * τ * D by rw [← hinvCv]; ring,
      show rv ^ 2 / Cv ^ 2 = rv ^ 2 * τ ^ 2 by rw [← hinvCv]; ring]
    ring
  rw [hlbD] at hlb0 ⊢
  have hFmono : ∀ u, 0 ≤ u → u ≤ D →
      arctan rv - K₁ * D ^ 2 / 2 - K₂ * D ≤ arctan rv - K₁ * u ^ 2 / 2 - K₂ * u := by
    intro u hu0 huD
    have h1 : u ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hu0 huD 2
    have h2 := mul_le_mul_of_nonneg_left h1 hK₁0
    have h3 := mul_le_mul_of_nonneg_left huD hK₂0
    linarith only [h2, h3]
  have hbar : ∀ s ∈ Icc sv (sv + D),
      (arctan rv - K₁ * (s - sv) ^ 2 / 2 - K₂ * (s - sv)) - ϑ s ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ -(K₁ * (s - sv) + K₂)
        - -(flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C * cos (ϑ s) ^ 2
          + pruferAlpha ψ₀ (y s).C * sin (ϑ s) ^ 2))
      (ε := arctan rv - K₁ * D ^ 2 / 2 - K₂ * D) hlb0 ?_ ?_ ?_
    · exact ((continuousOn_const.sub ((continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).pow 2)).div_const 2)).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub hϑc
    · have h0 : (arctan rv - K₁ * (sv - sv) ^ 2 / 2 - K₂ * (sv - sv)) - ϑ sv = 0 := by linarith
      exact h0.le
    · intro t ht hP hPε
      refine ⟨?_, ?_⟩
      · have hF : HasDerivAt (fun s ↦ arctan rv - K₁ * (s - sv) ^ 2 / 2 - K₂ * (s - sv))
            (-(K₁ * (t - sv) + K₂)) t := by
          have h := ((((hasDerivAt_id t).sub_const sv).pow 2).const_mul K₁).div_const 2
          have h2 := ((hasDerivAt_id t).sub_const sv).const_mul K₂
          refine (((hasDerivAt_const t (arctan rv)).sub h).sub h2).congr_deriv ?_
          simp only [Nat.cast_ofNat, id]; ring
        exact hF.sub (hϑd' t ht)
      · have htI : t ∈ Icc sv (sv + D) := ⟨ht.1.le, ht.2.le⟩
        obtain ⟨_, hβ2, -, _, hγ1, _, hα1⟩ := hpt t ht
        have hu0 : 0 ≤ t - sv := by linarith only [ht.1]
        have huD : t - sv ≤ D := by linarith only [ht.2]
        have hϑpos : 0 < ϑ t := by grind
        have hϑub := hϑle t htI
        have hsin0 : 0 ≤ sin (ϑ t) := Real.sin_nonneg_of_nonneg_of_le_pi hϑpos.le
          (by linarith only [hϑub, Real.arctan_lt_pi_div_two rv, Real.pi_pos])
        have hsin1 : sin (ϑ t) ≤ rv := by
          have h1 : sin (ϑ t) ≤ sin (arctan rv) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hϑpos, Real.pi_pos])
              (Real.arctan_lt_pi_div_two rv).le hϑub
          have h2 : sin (arctan rv) ≤ rv := by
            rw [Real.sin_arctan]
            have hs : 1 ≤ Real.sqrt (1 + rv ^ 2) :=
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ ≤ Real.sqrt (1 + rv ^ 2) :=
                  Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg rv))
            exact div_le_self hrv0.le hs
          linarith only [h1, h2]
        have hsin2 : sin (ϑ t) ^ 2 ≤ rv ^ 2 := pow_le_pow_left₀ hsin0 hsin1 2
        have hcos2 : cos (ϑ t) ^ 2 ≤ 1 := Real.cos_sq_le_one (ϑ t)
        have hCt := hCub t htI
        have hγ : flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C) (y t).C
            ≤ K₁ * (t - sv) + 4 * σv * D / 27 := by
          have h3 : τ * ((y t).C - Cv) ≤ τ * ((xv.Φ + 2 * τ * D) * (t - sv)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hCt]) hτ0
          have h4 : τ * ((xv.Φ + 2 * τ * D) * (t - sv)) = K₁ * (t - sv) := by rw [hK₁]; ring
          linarith only [hγ1, hβ2, h3, h4]
        have e1 := mul_le_mul hγ hcos2 (sq_nonneg _) (add_nonneg (mul_nonneg hK₁0 hu0) h427)
        have e2 := mul_le_mul hα1 hsin2 (sq_nonneg _) (sq_nonneg τ)
        change -(K₁ * (t - sv) + K₂)
          - -(flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C) (y t).C * cos (ϑ t) ^ 2
            + pruferAlpha ψ₀ (y t).C * sin (ϑ t) ^ 2) ≤ 0
        rw [hK₂]
        linarith only [e1, e2]
  have hend := hbar (sv + D) (right_mem_Icc.mpr hsvD)
  simp only [add_sub_cancel_left] at hend
  rw [hgϑ]
  linarith only [hend]

end ReducedSystem
end BoussinesqBlowup
