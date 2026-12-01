/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.OverTiltProfile
import BoussinesqBlowup.ReducedSystem.Canonical
import BoussinesqBlowup.ReducedSystem.Dressed.Parking
import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.ReducedSystem.FlatInterface
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.Landing.Prefix
import CAS.CEGA

/-!
# The slope floor and the coefficients on the manoeuvre

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `flat_dressed_slope_floor`: The slope floor before the crossing: along a dressed pre-crossing run
  from a box point with a dressing in the additive box, the landing slope `V / Θ` stays at least
  `min (r₀, 0.63 ψ0)`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer ReducedSystem

/-- `ρ / (1 + B ρ L)` is increasing in `ρ > 0`. -/
private theorem flat_dressed_slope_floor_frac_aux (ρ r₁ B L : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ r₁)
    (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ρ / (1 + B * ρ * L) ≤ r₁ / (1 + B * r₁ * L) := by
  have h1 : 0 < 1 + B * ρ * L := by positivity
  have h2 : 0 < 1 + B * r₁ * L := by have : 0 ≤ r₁ := hρ.le.trans hr; positivity
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg hB hL]

/-- For `0 < ψ0 ≤ 1/100`, `H ∈ [0, 1]` and `C ≤ 1/2`, the torque is at least `0.49995`. -/
private theorem flat_dressed_slope_floor_torque_aux {ψ₀ H C : ℝ} (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100)
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hC : C ≤ 1 / 2) :
    0.49995 ≤ torque ψ₀ H C := by
  unfold torque
  have hx0 : 0 ≤ ψ₀ * H := mul_nonneg hψ.le hH0
  have hx1 : ψ₀ * H ≤ 1 / 100 := by nlinarith
  have hcos : 0.99995 ≤ Real.cos (ψ₀ * H) := by cas
  have hsin0 : 0 ≤ Real.sin (ψ₀ * H) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_gt_three])
  have hsin1 : Real.sin (ψ₀ * H) ≤ ψ₀ * H := Real.sin_le hx0
  have hq : Real.sin (ψ₀ * H) / ψ₀ ≤ H := by
    rw [div_le_iff₀ hψ]; linarith
  have hq0 : 0 ≤ Real.sin (ψ₀ * H) / ψ₀ := div_nonneg hsin0 hψ.le
  have : C * Real.sin (ψ₀ * H) / ψ₀ ≤ 1 / 2 := by
    rw [mul_div_assoc]
    nlinarith
  linarith

/-- `tanh x ≥ 0.9999` for `x ≥ 5`. -/
private theorem flat_dressed_slope_floor_tanh_aux (x : ℝ) (hx : 5 ≤ x) : 0.9999 ≤ Real.tanh x := by
  have hmono : Real.tanh 5 ≤ Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
    have h0 : 0 ≤ Real.sinh (x - 5) := Real.sinh_nonneg_iff.2 (by linarith)
    rw [Real.sinh_sub] at h0
    linarith
  refine le_trans ?_ hmono
  have hE : (148 : ℝ) ≤ Real.exp 5 := by cega
  have hpos : 0 < Real.exp (5 : ℝ) := Real.exp_pos _
  have hinv : Real.exp (-(5 : ℝ)) = (Real.exp 5)⁻¹ := by rw [Real.exp_neg]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hinv, le_div_iff₀ (by positivity)]
  rw [show (Real.exp 5 + (Real.exp 5)⁻¹) / 2 =
      (Real.exp 5 * Real.exp 5 + 1) / (2 * Real.exp 5) by field_simp,
    show (Real.exp 5 - (Real.exp 5)⁻¹) / 2 =
      (Real.exp 5 * Real.exp 5 - 1) / (2 * Real.exp 5) by field_simp,
    mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hE, hpos, mul_le_mul hE hE (by norm_num) hpos.le]

set_option maxHeartbeats 400000 in
-- 261449 heartbeats: 14 `nlinarith`, 28 `linarith`; 273-line proof, 11-line statement
/-- The phases of the slope floor argument: the landing slope `V / Θ` of a dressed pre-crossing run
stays above `min (r₀, 0.705 ψ0)` up to a time `s₁`, reaches `0.7059 ψ0` there, and afterwards decays
at most at the rate `4.18 (V / Θ)^2` until the crossing at `sv ≤ 4`. -/
private theorem flat_dressed_slope_floor_phase_aux (ψ₀ c₀ Θ₀ w : ℝ) (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : ReducedSystem.Dressing) (hd : d.IsC1) (εbar ηbar : ℝ) (hb : d.InAdditiveBox εbar ηbar)
    (hε : εbar ≤ 0.0015) (hη : ηbar ≤ 0.002)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    ∃ s₁ : ℝ, ∃ r' : ℝ → ℝ, 0 < s₁ ∧ 0.9 ≤ s₁ ∧ s₁ ≤ R.sv ∧
      (∀ s ∈ Icc 0 s₁, min ((R.x 0).V / (R.x 0).Θ) (0.705 * ψ₀) ≤ (R.x s).V / (R.x s).Θ) ∧
      0.7059 * ψ₀ ≤ (R.x s₁).V / (R.x s₁).Θ ∧
      ContinuousOn (fun s ↦ (R.x s).V / (R.x s).Θ) (Icc s₁ R.sv) ∧
      (∀ u ∈ Ioo s₁ R.sv, HasDerivAt (fun s ↦ (R.x s).V / (R.x s).Θ) (r' u) u) ∧
      (∀ u ∈ Ioo s₁ R.sv, -4.18 * ((R.x u).V / (R.x u).Θ) ^ 2 ≤ r' u) ∧ 0 < ψ₀ ∧
      ψ₀ ≤ 1 / 100 ∧ R.sv ≤ 4 := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ1 := hB.ψ₀_le
  obtain ⟨hc₀0, hc₀1⟩ := hB.c₀_mem
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨(hb.eps1 s).trans hε, (hb.eps2 s).trans hε, (hb.eps3 s).trans hε⟩
  have hΛ0 : ∀ s, d.Λ s = 0 := hb.lam
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := fun s ↦ by rw [hΛ0 s, abs_zero]; norm_num
  have hηs : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hb.eta s).trans hη
  obtain ⟨hsv4, henv, -⟩ :=
    flat_preCrossingRun_exists_dressed_bounds_aux ψ₀ c₀ Θ₀ w hB d heps hΛ hηs R
  have hpos := dressedRun_pos_unique_a_aux ψ₀ c₀ Θ₀ w ⟨hB, hΘ₀⟩ d hd heps R
  obtain ⟨hxc, hxd⟩ := R.solves
  have hsv0 := R.sv_pos
  have hΘ0 : (R.x 0).Θ = Θ₀ := by rw [R.init]; simp [rsInit, St.Θ]
  have hV0 : (R.x 0).V = ψ₀ * (w * Θ₀) := by rw [R.init]; simp [rsInit, St.V]
  have hC0 : (R.x 0).C = ψ₀ * c₀ := by rw [R.init]; simp [rsInit, St.C]
  have hΘpos : ∀ s ∈ Icc 0 R.sv, 0 < (R.x s).Θ := by grind
  have hVnn : ∀ s ∈ Icc 0 R.sv, 0 ≤ (R.x s).V := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hV0]
      have : 0 ≤ w := hB.w_mem.1
      positivity
    · exact (hpos s ⟨h, hs.2⟩).2.le
  set r : ℝ → ℝ := fun s ↦ (R.x s).V / (R.x s).Θ
  have hrnn : ∀ s ∈ Icc 0 R.sv, 0 ≤ r s := fun s hs ↦ div_nonneg (hVnn s hs) (hΘpos s hs).le
  have hrc : ContinuousOn r (Icc 0 R.sv) :=
    ((continuous_apply 3).comp_continuousOn hxc).div ((continuous_apply 2).comp_continuousOn hxc)
      (fun s hs ↦ (hΘpos s hs).ne')
  set f : ℝ → ℝ := fun s ↦ (1 + d.ε₃ s) * torque ψ₀ (flatControl s) (R.x s).C with hf
  set m : ℝ → ℝ := fun s ↦ feedDen ψ₀ (R.x s).C / (1 + d.ε₂ s) with hm
  have hric : ∀ s ∈ Ioo 0 R.sv, HasDerivAt r (f s - r s ^ 2 / m s) s :=
    dressed_riccati ψ₀ d flatControl R.x R.sv ⟨hxc, hxd⟩ hΘpos
  have hε₂pos : ∀ s, 0 < 1 + d.ε₂ s := fun s ↦ by
    have := (abs_le.1 (heps s).2.1).1; linarith
  have hε₂le : ∀ s, 1 + d.ε₂ s ≤ 1.0015 := fun s ↦ by
    have := (abs_le.1 (heps s).2.1).2; linarith
  have hε₃lo : ∀ s, 0.9985 ≤ 1 + d.ε₃ s := fun s ↦ by
    have := (abs_le.1 (heps s).2.2).1; linarith
  have hfdpos : ∀ s, 0 < feedDen ψ₀ (R.x s).C := fun s ↦ by unfold feedDen; positivity
  have hmpos : ∀ s ∈ Icc 0 R.sv, 0 < m s := fun s _ ↦ by
    simp only [hm]; exact div_pos (hfdpos s) (hε₂pos s)
  have hstep : ∀ s, 0 ≤ flatStep s ∧ flatStep s ≤ 1 := flatRealizedControl_smooth_step_aux
  have hq_of_β : ∀ s, overTilt ψ₀ (flatControl s) (R.x s).C ≤ 1 →
      0 ≤ torque ψ₀ (flatControl s) (R.x s).C := by
    intro s hβ
    have hx0 : 0 ≤ ψ₀ * flatStep s := mul_nonneg hψ.le (hstep s).1
    have hx1 : ψ₀ * flatStep s < Real.pi / 2 := by
      have : ψ₀ * flatStep s ≤ 1 / 100 := by nlinarith [(hstep s).2]
      linarith [Real.pi_gt_three]
    have hcos : 0 < Real.cos (ψ₀ * flatStep s) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
    have hrepr : torque ψ₀ (flatControl s) (R.x s).C =
        Real.cos (ψ₀ * flatStep s) * (1 - overTilt ψ₀ (flatControl s) (R.x s).C) := by
      unfold torque overTilt flatControl
      rw [Real.tan_eq_sin_div_cos]
      field_simp
    rw [hrepr]
    exact mul_nonneg hcos.le (by linarith)
  have hfnn : ∀ s ∈ Icc 0 R.sv, 0 ≤ f s := by
    intro s hs
    have hβ : overTilt ψ₀ (flatControl s) (R.x s).C ≤ 1 := by
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h]; exact R.crossing.le
      · exact (R.before s ⟨hs.1, h⟩).le
    exact mul_nonneg (by linarith [hε₃lo s]) (hq_of_β s hβ)
  set Cf : ℝ → ℝ := fun s ↦ (R.x s).C with hCf
  have hCc : ContinuousOn Cf (Icc 0 R.sv) := (continuous_apply 0).comp_continuousOn hxc
  have hCd : ∀ t ∈ Ioo 0 R.sv, HasDerivAt Cf ((R.x t).Φ + (d.Λ t * (R.x t).C + d.ηadd t)) t :=
    fun t ht ↦
    ((hasDerivAt_pi.1 (hxd t ht)) 0).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (R.x t)).1
  obtain ⟨-, -, htan2, -, -⟩ := flat_preCrossingRun_exists_num_aux hψ hψ1
  have hCsv : 1 / 2 ≤ Cf R.sv := by
    have hcross := R.crossing
    unfold overTilt flatControl at hcross
    have hH := hstep R.sv
    have hx0 : 0 ≤ ψ₀ * flatStep R.sv := mul_nonneg hψ.le hH.1
    have hx1 : ψ₀ * flatStep R.sv ≤ ψ₀ := by nlinarith [hH.2]
    have hpi : ψ₀ < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have htanle : Real.tan (ψ₀ * flatStep R.sv) ≤ Real.tan ψ₀ := by
      rcases eq_or_lt_of_le hx1 with h | h
      · rw [h]
      · exact (Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, hpi⟩ h).le
    have htnn : 0 ≤ Real.tan (ψ₀ * flatStep R.sv) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx0 (by linarith)
    have htpos : 0 < Real.tan (ψ₀ * flatStep R.sv) := by
      rcases eq_or_lt_of_le htnn with h | h
      · exfalso; rw [← h, mul_zero, zero_div] at hcross; exact one_ne_zero hcross.symm
      · exact h
    have hprod : Cf R.sv * Real.tan (ψ₀ * flatStep R.sv) = ψ₀ := by
      have h := hcross
      field_simp at h
      simp only [hCf]
      linarith
    have htanψ : Real.tan ψ₀ ≤ 1.0001 * ψ₀ := by rw [div_le_iff₀ hψ] at htan2; linarith
    by_contra hlt
    push Not at hlt
    have : Cf R.sv * Real.tan (ψ₀ * flatStep R.sv) < 1 / 2 * (1.0001 * ψ₀) := by
      rcases le_or_gt 0 (Cf R.sv) with hc | hc
      · calc Cf R.sv * Real.tan (ψ₀ * flatStep R.sv) ≤ Cf R.sv * (1.0001 * ψ₀) :=
            mul_le_mul_of_nonneg_left (htanle.trans htanψ) hc
          _ < 1 / 2 * (1.0001 * ψ₀) := mul_lt_mul_of_pos_right hlt (by positivity)
      · have : Cf R.sv * Real.tan (ψ₀ * flatStep R.sv) ≤
            0 := mul_nonpos_of_nonpos_of_nonneg hc.le htnn
        linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
            (mul_pos (by norm_num : (0 : ℝ) < 1.0001) hψ)]
    linarith
  set Z : Set ℝ := {s | s ∈ Icc 0 R.sv ∧ 1 / 2 ≤ Cf s} with hZ
  have hZcl : IsClosed Z := by
    have : Z = Icc 0 R.sv ∩ Cf ⁻¹' (Ici (1 / 2)) := by ext s; simp [hZ, Set.mem_Ici]
    rw [this]; exact hCc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hZne : Z.Nonempty := ⟨R.sv, ⟨hsv0.le, le_rfl⟩, hCsv⟩
  have hZbdd : BddBelow Z := ⟨0, fun s hs ↦ hs.1.1⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = sInf Z := ⟨_, rfl⟩
  have hs₁Z : s₁ ∈ Z := by rw [hs₁]; exact hZcl.csInf_mem hZne hZbdd
  have hs₁I : s₁ ∈ Icc 0 R.sv := hs₁Z.1
  have hC₁ge : 1 / 2 ≤ Cf s₁ := hs₁Z.2
  have hbelow : ∀ s ∈ Icc 0 R.sv, s < s₁ → Cf s < 1 / 2 := by
    intro s hs hlt
    by_contra hge
    push Not at hge
    have : s₁ ≤ s := by rw [hs₁]; exact csInf_le hZbdd ⟨hs, hge⟩
    linarith
  have hs₁pos : 0 < s₁ := by
    rcases eq_or_lt_of_le hs₁I.1 with h | h
    · exfalso
      have h0 : Cf 0 = ψ₀ * c₀ := hC0
      have h2 : ψ₀ * c₀ ≤ 1 / 100 := by nlinarith
      rw [← h] at hC₁ge
      linarith
    · exact h
  have hC₁ : Cf s₁ = 1 / 2 := by
    refine le_antisymm ?_ hC₁ge
    have hcw : ContinuousWithinAt Cf (Ico 0 s₁) s₁ :=
      (hCc s₁ hs₁I).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans hs₁I.2⟩
    have hmem : s₁ ∈ closure (Ico 0 s₁) := by
      rw [closure_Ico hs₁pos.ne]; exact ⟨hs₁I.1, le_rfl⟩
    have : (𝓝[Ico 0 s₁] s₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    exact le_of_tendsto hcw (eventually_nhdsWithin_of_forall fun s hs ↦
      (hbelow s ⟨hs.1, hs.2.le.trans hs₁I.2⟩ hs.2).le)
  have hsub1 : Icc 0 s₁ ⊆ Icc 0 R.sv := Icc_subset_Icc le_rfl hs₁I.2
  have hCle : ∀ s ∈ Icc 0 s₁, Cf s ≤ 1 / 2 := by grind
  have hAB : ∀ u ∈ Icc 0 s₁, 0.9985 * 0.49995 ≤ f u ∧ ψ₀ ^ 2 / 1.0015 ≤ m u := by
    intro u hus₁
    have hq : 0.49995 ≤ torque ψ₀ (flatControl u) (R.x u).C :=
      flat_dressed_slope_floor_torque_aux hψ hψ1 (hstep u).1 (hstep u).2 (hCle u hus₁)
    refine ⟨by simp only [hf]; nlinarith [hε₃lo u], ?_⟩
    simp only [hm]
    have hfd : ψ₀ ^ 2 ≤ feedDen ψ₀ (R.x u).C := by unfold feedDen; nlinarith [sq_nonneg (R.x u).C]
    rw [div_le_div_iff₀ (by norm_num) (hε₂pos u)]
    nlinarith [sq_nonneg ψ₀, hε₂le u]
  have hphase1 : ∀ s ∈ Icc 0 s₁, min (r 0) (0.705 * ψ₀) ≤ r s := by
    intro s hs
    refine running_min r f m 0 s₁ (hrc.mono hsub1)
      (fun u hu ↦ hric u ⟨hu.1, lt_of_lt_of_le hu.2 hs₁I.2⟩) (fun u hu ↦ hmpos u (hsub1 hu))
      (fun u hu ↦ hrnn u (hsub1 hu)) s hs (min (r 0) (0.705 * ψ₀)) (min_le_left _ _) ?_
    · intro u hu
      refine le_trans (min_le_right _ _) ?_
      have hus₁ : u ∈ Icc 0 s₁ := ⟨hu.1, hu.2.trans hs.2⟩
      obtain ⟨hfu, hmu⟩ := hAB u hus₁
      have hprod : (0.705 * ψ₀) ^ 2 ≤ f u * m u := by
        have h1 : (0.705 * ψ₀) ^ 2 ≤ (0.9985 * 0.49995) * (ψ₀ ^ 2 / 1.0015) := by
          have h0 := sq_nonneg ψ₀
          have hnum : (0.705 : ℝ) ^ 2 ≤ 0.9985 * 0.49995 / 1.0015 := by norm_num
          calc (0.705 * ψ₀) ^ 2 = 0.705 ^ 2 * ψ₀ ^ 2 := by ring
            _ ≤ (0.9985 * 0.49995 / 1.0015) * ψ₀ ^ 2 := mul_le_mul_of_nonneg_right hnum h0
            _ = (0.9985 * 0.49995) * (ψ₀ ^ 2 / 1.0015) := by ring
        exact h1.trans (mul_le_mul hfu hmu (by positivity)
            ((by norm_num : (0 : ℝ) ≤ 0.9985 * 0.49995).trans hfu))
      calc 0.705 * ψ₀ = Real.sqrt ((0.705 * ψ₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (f u * m u) := Real.sqrt_le_sqrt hprod
  obtain ⟨hsv1, -⟩ := stretch_bound_run_aux ⟨hB, hΘ₀⟩ d hd heps hΛ hηs R
  have hψc : 0 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ 1 / 100 :=
    ⟨mul_nonneg hψ.le hc₀0, (mul_le_mul hψ1 hc₀1 hc₀0 (by norm_num)).trans (by norm_num)⟩
  obtain ⟨-, -, -, henv2, -, -⟩ :=
    flat_preCrossingRun_exists_dressed_env_aux (T := R.sv) hψ hψ1 hψc heps hΛ hηs
    hsv1.le hsv4 R.init hxc hxd
  have hs₁9 : 0.9 ≤ s₁ := by
    by_contra hlt
    push Not at hlt
    have hCb := (henv2 s₁ hs₁I).2.2.2
    have : (R.x s₁).C < 1 / 2 := by nlinarith [hψc.2, hs₁I.1]
    simp only [hCf] at hC₁
    linarith
  have hBψ : 0 < 1.0015 / ψ₀ ^ 2 := by positivity
  have htanh := tanh_subsolution r (fun u ↦ f u - r u ^ 2 / m u) (0.9985 * 0.49995)
      (1.0015 / ψ₀ ^ 2) 0 s₁
    (by norm_num) hBψ hs₁I.1 (hrc.mono hsub1) (fun u hu ↦
      hric u ⟨hu.1, lt_of_lt_of_le hu.2 hs₁I.2⟩) ?hineq
    (hrnn 0 ⟨le_rfl, hsv0.le⟩)
  case hineq =>
    intro u hu
    obtain ⟨hfu, hmu⟩ := hAB u ⟨hu.1.le, hu.2.le⟩
    have hmpos' : 0 < m u := hmpos u ⟨hu.1.le, hu.2.le.trans hs₁I.2⟩
    have : r u ^ 2 / m u ≤ 1.0015 / ψ₀ ^ 2 * r u ^ 2 := by
      rw [div_le_iff₀ hmpos', mul_comm, ← mul_assoc]
      have : r u ^ 2 ≤ r u ^ 2 * (1.0015 / ψ₀ ^ 2) * m u := by
        have h1 : 1 ≤ (1.0015 / ψ₀ ^ 2) * m u := by
          have hmu' := hmu
          rw [div_le_iff₀ (by norm_num)] at hmu'
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        nlinarith [sq_nonneg (r u)]
      linarith
    change 0.9985 * 0.49995 - 1.0015 / ψ₀ ^ 2 * r u ^ 2 ≤ f u - r u ^ 2 / m u
    linarith
  have hr₁ : 0.7059 * ψ₀ ≤ r s₁ := by
    refine le_trans ?_ htanh
    have hsq1 : 0.706 * ψ₀ ≤ Real.sqrt (0.9985 * 0.49995 / (1.0015 / ψ₀ ^ 2)) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_div_eq_mul_div, le_div_iff₀ (by norm_num)]
      nlinarith [sq_nonneg ψ₀]
    have hsq2 : 0.7 / ψ₀ ≤ Real.sqrt (0.9985 * 0.49995 * (1.0015 / ψ₀ ^ 2)) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity), div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ψ₀, pow_pos hψ 2]
    have harg : 5 ≤ Real.sqrt (0.9985 * 0.49995 * (1.0015 / ψ₀ ^ 2)) * (s₁ - 0) := by
      rw [sub_zero]
      have h1 : 5 ≤ 0.7 / ψ₀ * s₁ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hψ]; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hsq2 hs₁I.1)
    have hth := flat_dressed_slope_floor_tanh_aux _ harg
    have h706 : 0 ≤ Real.sqrt (0.9985 * 0.49995 / (1.0015 / ψ₀ ^ 2)) := Real.sqrt_nonneg _
    calc 0.7059 * ψ₀ ≤ 0.706 * ψ₀ * 0.9999 := by nlinarith
      _ ≤ Real.sqrt (0.9985 * 0.49995 / (1.0015 / ψ₀ ^ 2)) *
            Real.tanh (Real.sqrt (0.9985 * 0.49995 * (1.0015 / ψ₀ ^ 2)) * (s₁ - 0)) :=
          mul_le_mul hsq1 hth (by norm_num) h706
  have hsub2 : Icc s₁ R.sv ⊆ Icc 0 R.sv := Icc_subset_Icc hs₁I.1 le_rfl
  have hCge : ∀ s ∈ Icc s₁ R.sv, 0.49 ≤ Cf s := by
    intro s hs
    have hgc : ContinuousOn (fun u ↦ Cf u + 0.002 * u) (Icc s₁ R.sv) :=
      (hCc.mono hsub2).add (continuousOn_const.mul continuousOn_id)
    have hgd : ∀ u ∈ Ioo s₁ R.sv, HasDerivAt (fun u ↦ Cf u + 0.002 * u)
        ((R.x u).Φ + (d.Λ u * (R.x u).C + d.ηadd u) + 0.002 * 1) u := fun u hu ↦
      (hCd u ⟨hs₁pos.trans hu.1, hu.2⟩).add ((hasDerivAt_id' u).const_mul 0.002)
    have hmono : MonotoneOn (fun u ↦ Cf u + 0.002 * u) (Icc s₁ R.sv) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hgc ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact (hgd u hu).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hgd u hu).deriv]
        have hΦ := (henv u ⟨(hs₁pos.trans hu.1).le, hu.2.le⟩).2.1
        have hηu := (abs_le.1 (hηs u)).1
        rw [hΛ0 u]
        linarith
    have h := hmono ⟨le_rfl, hs₁I.2⟩ hs hs.1
    simp only at h
    rw [hC₁] at h
    have hlen : s - s₁ ≤ 4 := by linarith [hs.2, hs₁I.1]
    linarith
  have hineq : ∀ u ∈ Ioo s₁ R.sv, -4.18 * r u ^ 2 ≤ f u - r u ^ 2 / m u := by
    intro u hu
    have huI : u ∈ Icc 0 R.sv := ⟨(hs₁pos.trans hu.1).le, hu.2.le⟩
    have hfu := hfnn u huI
    have hCu : 0.49 ≤ Cf u := hCge u ⟨hu.1.le, hu.2.le⟩
    have hfd : 0.2401 ≤ feedDen ψ₀ (R.x u).C := by
      unfold feedDen
      nlinarith [sq_nonneg ψ₀]
    have hminv : r u ^ 2 / m u ≤ 4.18 * r u ^ 2 := by
      simp only [hm]
      rw [div_div_eq_mul_div, div_le_iff₀ (hfdpos u)]
      nlinarith [mul_nonneg (sq_nonneg (r u)) (show (0 : ℝ) ≤
          feedDen ψ₀ (R.x u).C - 0.2401 by linarith),
        mul_nonneg (sq_nonneg (r u)) (show (0 : ℝ) ≤ 1.0015 - (1 + d.ε₂ u) by linarith [hε₂le u])]
    change -4.18 * r u ^ 2 ≤ f u - r u ^ 2 / m u
    linarith
  exact ⟨s₁, fun u ↦ f u - r u ^ 2 / m u, hs₁pos, hs₁9, hs₁I.2, hphase1, hr₁, hrc.mono hsub2,
    fun u hu ↦ hric u ⟨hs₁pos.trans hu.1, hu.2⟩, hineq, hψ, hψ1, hsv4⟩

/-- The slope floor before the crossing: along a dressed pre-crossing run from a box point with a
dressing in the additive box, the landing slope `V / Θ` stays at least `min (r₀, 0.63 ψ0)`. -/
theorem flat_dressed_slope_floor (ψ₀ c₀ Θ₀ w : ℝ) (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : ReducedSystem.Dressing) (hd : d.IsC1) (εbar ηbar : ℝ) (hb : d.InAdditiveBox εbar ηbar)
    (hε : εbar ≤ 0.0015) (hη : ηbar ≤ 0.002)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    ∀ s ∈ Icc 0 R.sv, min ((R.x 0).V / (R.x 0).Θ) (0.63 * ψ₀) ≤ (R.x s).V / (R.x s).Θ := by
  obtain ⟨s₁, r', _, hs₁9, _, hphase1, hr₁, hrc, hder, hineq, hψ, hψ1, hsv4⟩ :=
    flat_dressed_slope_floor_phase_aux ψ₀ c₀ Θ₀ w hbox d hd εbar ηbar hb hε hη R
  set r : ℝ → ℝ := fun s ↦ (R.x s).V / (R.x s).Θ
  have hB0 : (0 : ℝ) ≤ 4.18 := by norm_num
  have hphase2 : ∀ s ∈ Icc s₁ R.sv, 0.63 * ψ₀ ≤ r s := by
    intro s hs
    have hr₁pos : 0 < r s₁ := by linarith
    have hrec := reciprocal_growth r r' 4.18 s₁ R.sv hB0 hrc hder hineq hr₁pos s hs
    have hL : s - s₁ ≤ 3.1 := by linarith [hs.2, hs₁9]
    have hL0 : 0 ≤ s - s₁ := by linarith [hs.1]
    have hfrac := flat_dressed_slope_floor_frac_aux (0.7059 * ψ₀) (r s₁) 4.18 (s - s₁)
        (by positivity) hr₁ hB0 hL0
    have hkey : 0.63 * ψ₀ ≤ 0.7059 * ψ₀ / (1 + 4.18 * (0.7059 * ψ₀) * (s - s₁)) := by
      rw [le_div_iff₀ (by positivity)]
      have hψL : ψ₀ * (s - s₁) ≤ 1 / 100 * 3.1 := mul_le_mul hψ1 hL hL0 (by norm_num)
      nlinarith [mul_nonneg hψ.le hL0]
    linarith [hfrac, hrec]
  intro s hs
  rcases le_or_gt s s₁ with h | h
  · exact le_trans (min_le_min le_rfl (by nlinarith)) (hphase1 s ⟨hs.1, h⟩)
  · exact le_trans (min_le_right _ _) (hphase2 s ⟨h.le, hs.2⟩)

end Tower
end BoussinesqBlowup
