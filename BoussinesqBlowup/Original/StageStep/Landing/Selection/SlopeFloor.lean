/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.OverTiltProfile
import BoussinesqBlowup.Original.ReducedSystem.Canonical
import BoussinesqBlowup.Original.ReducedSystem.Dressed.Parking
import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.Original.ReducedSystem.FlatInterface
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.Landing.Prefix
import CAS.CEGA

/-!
# The slope floor and the coefficients on the manoeuvre

The slope of a flat dressed run stays above a floor before the crossing
(`flat_dressed_slope_floor`): along a dressed pre-crossing run from a box point, the landing slope
`V / Θ` stays above `min (r₀, 0.705 ψ0)`. From it the landed member's coefficients on the manoeuvre
are bounded, the feed coefficient by `1.3 ψ0^2` and the torque coefficient by `0.36`, by solving
the reduced feed and torque equations for `a` and `b`. The initial slope of the hump is the dressed
coast slope at the crossing (`hab_aux_landing_aux_sigma`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer ReducedSystem

/-- The readings of the child's frozen background and of a matching recipe: entry time, end, rate,
the coefficients `a` and `b`, and the growth and `whatD` of the tower. -/
theorem hab_aux_reads {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ) (t₁ : ℝ)
    (R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) t₁)) (hK : T'.IsKinOn (k + 1) t₁ R)
    (ht : T'.tIn (k + 1) ≤ t₁) :
    (T'.bg (k + 1) t₁).tIn = T'.tIn (k + 1) ∧ (T'.bg (k + 1) t₁).τ = t₁ ∧
    (T'.bg (k + 1) t₁).sigma κ = Real.sqrt (κ * T'.Aflat4 (k + 1)) ∧
    ∀ u ∈ Icc (T'.tIn (k + 1)) t₁,
      R.a u = -(inner ℝ (perp (T'.xiN (k + 1) u)) (T'.Glt (k + 1) u)) /
        (‖T'.xiN (k + 1) u‖ ^ 2 * T'.Aflat4 (k + 1)) ∧
      R.b u = T'.xiN (k + 1) u 0 ∧ R.growth u = T'.growth (k + 1) u ∧
      R.whatD u = T'.whatD (k + 1) u := by
  have hm0 : k + 1 ≠ 0 := by omega
  have hAf : (T'.bg (k + 1) t₁).Aflat = T'.Aflat4 (k + 1) := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left ht]
  refine ⟨rfl, rfl, by rw [Background.sigma, hAf], fun u hu ↦ ?_⟩
  have hsJ : T'.tIn (k + 1) ∈ Icc (T'.tIn (k + 1)) t₁ := ⟨le_rfl, ht⟩
  have hG : (T'.bg (k + 1) t₁).G u = T'.Glt (k + 1) u := by
    simp only [Tower.TowerData.Glt, Background.G, Tower.TowerData.bg, min_self, min_eq_left hu.2]
  have hX : Analysis.Poly.eval (R.Xt u) = T'.X (k + 1) u := by
    funext x; exact hK.X_eq u hu x
  have hxiN : Layer.xiN R.Xt u = T'.xiN (k + 1) u := by
    rw [Tower.TowerData.xiN, ite_eq_right hm0, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have hRY : R.Rhat u (T'.tIn (k + 1)) = T'.Rhat (k + 1) u (T'.tIn (k + 1)) := hK.Rhat_eq _ hsJ _ hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · change aCoef (T'.bg (k + 1) t₁) R.Xt u = _
    rw [aCoef, hxiN, hG, hAf]
  · change bCoef R.Xt u = _
    rw [bCoef, hxiN]
  · change R.Rhat u (T'.bg (k + 1) t₁).tIn (e 0) 0 = _
    rw [show (T'.bg (k + 1) t₁).tIn = T'.tIn (k + 1) from rfl, hRY]; rfl
  · change R.Rhat u (T'.bg (k + 1) t₁).tIn (e 0) 1 = _
    rw [show (T'.bg (k + 1) t₁).tIn = T'.tIn (k + 1) from rfl, hRY]; rfl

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

/-- The derivatives of the reduced state's growth and `V` along the manoeuvre, read off the child's
amplitude system and rewritten in slow time. -/
theorem hab_aux_landing_aux_route {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (k : ℕ) (t₁ : ℝ)
    (R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) t₁)) (hK : T'.IsKinOn (k + 1) t₁ R)
    (s : ℝ) (hu : T'.ofSlow k s ∈ Ioo (T'.tIn (k + 1)) t₁)
    (F : St) (hF : HasDerivAt (T'.zOf k) F s) :
    F 2 = Real.sqrt (κ * T'.Aflat4 (k + 1)) *
        (-(inner ℝ (perp (T'.xiN (k + 1) (T'.ofSlow k s))) (T'.Glt (k + 1) (T'.ofSlow k s))) /
          (‖T'.xiN (k + 1) (T'.ofSlow k s)‖ ^ 2 * T'.Aflat4 (k + 1))) *
        T'.whatD (k + 1) (T'.ofSlow k s) * (T'.varpiS k)⁻¹ ∧
    F 3 = T'.psi0 (k + 1) * T'.levelScale k *
        (Real.sqrt (κ * T'.Aflat4 (k + 1)) * (T'.xiN (k + 1) (T'.ofSlow k s) 0) *
          T'.growth (k + 1) (T'.ofSlow k s) *
          (T'.varpiS k)⁻¹) := by
  obtain ⟨hg, hw⟩ := reduced_dressed_prefix_aux_child T' k t₁ R hK _ hu
  have hσ : (T'.bg (k + 1) t₁).sigma κ = Real.sqrt (κ * T'.Aflat4 (k + 1)) :=
    (hab_aux_reads T' k t₁ R hK (hu.1.le.trans hu.2.le)).2.2.1
  rw [hσ] at hg hw
  have hof : HasDerivAt (T'.ofSlow k) (T'.varpiS k)⁻¹ s := by
    have h := ((hasDerivAt_id s).div_const (T'.varpiS k)).const_add (T'.manStart (k + 1))
    have hfun : T'.ofSlow k = fun x ↦ T'.manStart (k + 1) + id x / T'.varpiS k := by rfl
    rw [hfun]; simpa [one_div] using h
  have h2 : HasDerivAt (fun s ↦ T'.zOf k s 2)
      (Real.sqrt (κ * T'.Aflat4 (k + 1)) *
        (-(inner ℝ (perp (T'.xiN (k + 1) (T'.ofSlow k s))) (T'.Glt (k + 1) (T'.ofSlow k s))) /
          (‖T'.xiN (k + 1) (T'.ofSlow k s)‖ ^ 2 * T'.Aflat4 (k + 1))) *
        T'.whatD (k + 1) (T'.ofSlow k s) * (T'.varpiS k)⁻¹) s := by
    have hc := hg.comp s hof
    have hfun : (fun s ↦ T'.zOf k s 2) = T'.growth (k + 1) ∘ T'.ofSlow k := by rfl
    rw [hfun]; exact hc
  have h3 : HasDerivAt (fun s ↦ T'.zOf k s 3)
      (T'.psi0 (k + 1) * T'.levelScale k *
        (Real.sqrt (κ * T'.Aflat4 (k + 1)) * (T'.xiN (k + 1) (T'.ofSlow k s) 0) *
          T'.growth (k + 1) (T'.ofSlow k s) *
          (T'.varpiS k)⁻¹)) s := by
    have hc := (hw.comp s hof).const_mul (T'.psi0 (k + 1) * T'.levelScale k)
    have hfun : (fun s ↦ T'.zOf k s 3) = fun x ↦
        T'.psi0 (k + 1) * T'.levelScale k * (T'.whatD (k + 1) ∘ T'.ofSlow k) x := by
      rfl
    rw [hfun]; exact hc
  exact ⟨((hasDerivAt_pi.1 hF) 2).unique h2, ((hasDerivAt_pi.1 hF) 3).unique h3⟩

/-- Inside the hump the flat over-tilt `flatBeta` exceeds `1` when `C tan ψ0 / ψ0 ≥ 1`. -/
theorem hab_aux_landing_aux_beta_gt {ψ₀ σv D u C : ℝ}
    (hτC : 1 ≤ C * (Real.tan ψ₀ / ψ₀)) (hσ : 0 < σv)
    (hu : 0 < u) (huD : u < D) : 1 < flatBeta ψ₀ σv D u C := by
  unfold flatBeta flatHump
  obtain ⟨_, h1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
  have hu0 : (0 : ℝ) < u0 := by unfold u0; norm_num
  have hH : 0 < flatStep (u / u0) := flatOverTiltField_lipschitz_step_pos_aux (div_pos hu hu0)
  have hb : 0 < bProfile σv D u := bProfile_pos hσ hu huD
  have h1m : 0 < 1 - flatStep ((u - D + u0) / u0) := by
    have hs := flatStep_symm ((u - D + u0) / u0)
    have hpos : 0 < flatStep (1 - (u - D + u0) / u0) := by
      apply flatOverTiltField_lipschitz_step_pos_aux
      have : 1 - (u - D + u0) / u0 = (D - u) / u0 := by field_simp; ring
      rw [this]; exact div_pos (by linarith) hu0
    linarith
  have hrw : C * Real.tan ψ₀ / ψ₀ = C * (Real.tan ψ₀ / ψ₀) := by ring
  rw [hrw]
  nlinarith [mul_pos (mul_pos hb h1m) hH, mul_nonneg (sub_nonneg.2 hτC) (sub_nonneg.2 h1)]

/-- Solving the reduced torque equation for the coefficient `b`. -/
theorem hab_aux_landing_aux_solve {ψ₀ lam σc b G ϖ e q kh : ℝ} (hG : G ≠ 0)
    (hK : ψ₀ * lam * σc * ϖ⁻¹ * kh = 1)
    (h : ψ₀ * lam * (σc * b * G * ϖ⁻¹) = (1 + e) * (q * G)) : b = (1 + e) * q * kh := by grind

/-- Solving the reduced feed equation for the coefficient `a`. -/
theorem hab_aux_landing_aux_solve_a {σc a w ϖ e ψ₀ lam fd : ℝ} (hw : w ≠ 0) (hσ : σc ≠ 0)
    (hϖ : ϖ ≠ 0) (hfd : fd ≠ 0)
    (h : σc * a * w * ϖ⁻¹ = (1 + e) * (ψ₀ * lam * w / fd)) :
      a = (1 + e) * ψ₀ * lam * ϖ / (σc * fd) := by
  cas

/-- The initial slope `σv` of the hump is the dressed coast slope at the crossing. -/
theorem hab_aux_landing_aux_sigma {ψ₀ sv σv : ℝ} {d : Dressing} (hd1 : d.IsC1) (hψ0 : 0 < ψ₀)
    (hψ01 : ψ₀ ≤ 1 / 100)
    (hsv1 : 1 ≤ sv) (z : ℝ → St) (hzc : ContinuousOn z (Icc 0 sv))
    (hzd : ∀ s ∈ Ioo 0 sv, HasDerivAt z (dressedRsField ψ₀ d s (flatControl s) (z s)) s)
    (hder : HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (z s).C) σv (Iic sv) sv) :
    σv = dressedCoastSigma ψ₀ d sv (z sv) := by
  have hsv : 0 < sv := by positivity
  set Cf : ℝ → ℝ := fun s ↦ (z s).C
  have hCd : ∀ s ∈ Ioo 0 sv, HasDerivAt Cf ((z s).Φ + d.η s (z s).C) s :=
    fun s hs ↦ (hasDerivAt_pi.1 (hzd s hs)) 0
  have hηc : Continuous (fun q : ℝ × ℝ ↦ d.η q.1 q.2) := by
    unfold Dressing.η
    exact ((hd1.2.2.2.1.continuous.comp continuous_fst).mul continuous_snd).add
      (hd1.2.2.2.2.continuous.comp continuous_fst)
  have hgc : ContinuousOn (fun s ↦ (z s).Φ + d.η s (z s).C) (Icc 0 sv) := by
    have hΦ : ContinuousOn (fun s ↦ (z s).Φ) (Icc 0 sv) :=
      (continuous_apply 1).comp_continuousOn hzc
    have hC0 : ContinuousOn (fun s ↦ (z s).C) (Icc 0 sv) :=
      (continuous_apply 0).comp_continuousOn hzc
    exact hΦ.add (hηc.comp_continuousOn (continuousOn_id.prodMk hC0))
  have hCwithin : HasDerivWithinAt Cf ((z sv).Φ + d.η sv (z sv).C) (Iic sv) sv := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 sv) ?_ ?_ (Ioo_mem_nhdsLT hsv) ?_
    · exact fun s hs ↦ (hCd s hs).differentiableAt.differentiableWithinAt
    · exact (((continuous_apply 0).comp_continuousOn hzc).continuousWithinAt ⟨hsv.le, le_rfl⟩).mono
        (fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
    · have hcw : ContinuousWithinAt (fun s ↦ (z s).Φ + d.η s (z s).C) (Ioo 0 sv) sv :=
        ((hgc sv ⟨hsv.le, le_rfl⟩).mono (fun s hs ↦ ⟨hs.1.le, hs.2.le⟩))
      have hlim := hcw.tendsto
      rw [nhdsWithin_Ioo_eq_nhdsLT hsv] at hlim
      refine hlim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hsv) fun s hs ↦ ?_)
      exact ((hCd s hs).deriv).symm
  have hH1 : flatStep sv = 1 := flatStep_of_one_le sv hsv1
  have hH' : deriv flatStep sv = 0 := by
    have hcl : IsClosed {x : ℝ | deriv flatStep x = 0} :=
      isClosed_eq (flatStep_contDiff.continuous_deriv (by simp)) continuous_const
    have hsub : Ioi (1 : ℝ) ⊆ {x : ℝ | deriv flatStep x = 0} := fun x hx ↦ by
      have hev : flatStep =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun s' hs' ↦
          flatStep_of_one_le s' (le_of_lt hs')
      change deriv flatStep x = 0
      rw [hev.deriv_eq, deriv_const]
    have hmem : sv ∈ closure (Ioi (1 : ℝ)) := by rw [closure_Ioi]; exact hsv1
    exact closure_minimal hsub hcl hmem
  have hgd : HasDerivAt (fun s ↦ Real.tan (ψ₀ * flatControl s) / ψ₀) 0 sv := by
    have hfs : HasDerivAt flatStep 0 sv := by
      rw [← hH']; exact (flatStep_contDiff.differentiable (by simp) sv).hasDerivAt
    have hin : HasDerivAt (fun s ↦ ψ₀ * flatControl s) 0 sv := by
      unfold flatControl; simpa using hfs.const_mul ψ₀
    have hcos : Real.cos (ψ₀ * flatControl sv) ≠ 0 := by
      unfold flatControl; rw [hH1, mul_one]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],
          by linarith [Real.pi_gt_three]⟩).ne'
    have htan := (Real.hasDerivAt_tan hcos).comp sv hin
    simpa using htan.div_const ψ₀
  have hβ' : HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (z s).C)
      (((z sv).Φ + d.η sv (z sv).C) * (Real.tan (ψ₀ * flatControl sv) / ψ₀) + Cf sv * 0)
        (Iic sv) sv := by
    have h := hCwithin.mul hgd.hasDerivWithinAt
    refine h.congr (fun s _ ↦ ?_) ?_
    · change (z s).C * Real.tan (ψ₀ * flatControl s) / ψ₀ = _
      rw [mul_div_assoc]; rfl
    · change (z sv).C * Real.tan (ψ₀ * flatControl sv) / ψ₀ = _
      rw [mul_div_assoc]; rfl
  have := (uniqueDiffWithinAt_Iic sv).eq_deriv _ hder hβ'
  rw [this]
  unfold dressedCoastSigma flatControl
  rw [hH1, mul_one, mul_zero, add_zero, mul_div_assoc]

/-- On the manoeuvre the feed coefficient is at most `1.3 ψ0^2`. -/
theorem hab_aux_landing_aux_abound {ψ₀ lam ϖ σc kh fd e : ℝ} (hσ : 0 < σc) (hk : 0.991 ≤ kh)
    (hfd : (1 / 1.0001) ^ 2 ≤ fd) (he : 1 + e ≤ 1.0015) (hϖ0 : 0 ≤ ϖ) (hϖσ : ϖ ≤ ψ₀ * (1.0067 * σc))
    (hlam : ψ₀ * lam = ϖ / (kh * σc)) :
    (1 + e) * ψ₀ * lam * ϖ / (σc * fd) ≤ 1.3 * ψ₀ ^ 2 := by
  have hkpos : 0 < kh := by linarith
  have hϖ2 : ϖ ^ 2 ≤ ψ₀ ^ 2 * (1.0067 ^ 2 * σc ^ 2) := by nlinarith
  have e1 : (1 + e) * ψ₀ * lam * ϖ / (σc * fd) = (1 + e) * ϖ ^ 2 / (kh * σc ^ 2 * fd) := by grind
  rw [e1, div_le_iff₀ (by positivity)]
  have hpos : 0 ≤ ψ₀ ^ 2 * σc ^ 2 := by positivity
  have hkfd : 0.99 ≤ kh * fd := by nlinarith
  have hkfd' : 1.0015 * 1.0067 ^ 2 ≤ 1.3 * (kh * fd) := by linarith
  have h := mul_le_mul_of_nonneg_left hkfd' hpos
  calc (1 + e) * ϖ ^ 2 ≤ 1.0015 * (ψ₀ ^ 2 * (1.0067 ^ 2 * σc ^ 2)) :=
        mul_le_mul he hϖ2 (sq_nonneg _) (by norm_num)
    _ = ψ₀ ^ 2 * σc ^ 2 * (1.0015 * 1.0067 ^ 2) := by ring
    _ ≤ ψ₀ ^ 2 * σc ^ 2 * (1.3 * (kh * fd)) := h
    _ = 1.3 * ψ₀ ^ 2 * (kh * σc ^ 2 * fd) := by ring

/-- During the hump the torque coefficient is nonpositive with `|b| ≤ 0.36`. -/
private theorem hab_aux_landing_aux_bbound {ψ₀ b e C β kh : ℝ}
    (hb : b = (1 + e) * (C * (1 - β) / otDen ψ₀ (β - 1) C) * kh)
    (he : 1 + e ≤ 1.0015) (he0 : 0 < 1 + e) (hk : kh ≤ 1.002) (hk0 : 0 < kh) (hC : 0 < C)
    (hβ1 : 1 ≤ β) (hβ2 : β ≤ 1.35) :
    b ≤ 0 ∧ |b| ≤ 0.36 := by
  have hden : 0 < otDen ψ₀ (β - 1) C := by
    unfold otDen; exact Real.sqrt_pos.2 (by positivity)
  have hCden : C / otDen ψ₀ (β - 1) C ≤ 1 := by
    rw [div_le_one hden]
    unfold otDen
    calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC.le).symm
      _ ≤ Real.sqrt (C ^ 2 + ψ₀ ^ 2 * (1 + (β - 1)) ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hq0 : C * (1 - β) / otDen ψ₀ (β - 1) C ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC.le (sub_nonpos.2 hβ1)) hden.le
  have hq1 : -(C * (1 - β) / otDen ψ₀ (β - 1) C) ≤ 0.35 := by
    have : -(C * (1 - β) / otDen ψ₀ (β - 1) C) = C / otDen ψ₀ (β - 1) C * (β - 1) := by ring
    rw [this]
    calc C / otDen ψ₀ (β - 1) C * (β - 1) ≤ 1 * 0.35 :=
          mul_le_mul hCden (by linarith) (sub_nonneg.2 hβ1) (by norm_num)
      _ = 0.35 := by norm_num
  have hnp : b ≤ 0 := by
    rw [hb]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he0.le hq0) hk0.le
  refine ⟨hnp, ?_⟩
  rw [abs_of_nonpos hnp, hb]
  have : -((1 + e) * (C * (1 - β) / otDen ψ₀ (β - 1) C) * kh) =
      (1 + e) * (-(C * (1 - β) / otDen ψ₀ (β - 1) C)) * kh := by
    norm_num
  rw [this]
  calc (1 + e) * (-(C * (1 - β) / otDen ψ₀ (β - 1) C)) * kh ≤ 1.0015 * 0.35 * 1.002 := by
        apply mul_le_mul (mul_le_mul he hq1 (by linarith) (by norm_num)) hk hk0.le (by norm_num)
    _ ≤ 0.36 := by norm_num

/-- The landed member's coefficients on the manoeuvre: `a ≤ 1.3 ψ0^2` and `|b| ≤ 0.36`, the
manoeuvre takes at most slow time `1.60` after a time `tv`, and from `tv` on the growth increases
while `whatD` stays positive until it vanishes at `t (k + 1)`. -/
theorem hab_aux_landing {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hκ : 0 < κ) (βnext : ℝ) (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext) (hdr : RunDressed T k run)
    (cstar : ControlMember flatScheme)
    (hcond : ∀ s ∈ Icc (T.t k) ((run cstar).t (k + 1)), StageRecords Cg Cε T (run cstar) k s)
    (tv : ℝ) (htv : ((run cstar).manStart (k + 1)) < tv ∧ tv < ((run cstar).t (k + 1)))
    (hbtv : (run cstar).xiN (k + 1) tv 0 = 0)
    (hbpos : ∀ u ∈ Ico (T.t k) tv, 0 < (run cstar).xiN (k + 1) u 0)
    (hvert : (run cstar).xiN (k + 1) ((run cstar).t (k + 1)) 0 = 0) (hDstar : cstar.D ≤ 1.556)
    (hpark : (run cstar).whatD (k + 1) ((run cstar).t (k + 1)) = 0)
    (hA4 : 0 < (run cstar).Aflat4 (k + 1))
    (hsig : Real.exp (-0.0033) * ((run cstar).varpiS k / (run cstar).psi0 (k + 1)) ≤
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ∧
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤
        Real.exp 1e-6 * ((run cstar).varpiS k / (run cstar).psi0 (k + 1)))
    (hkhat : ∀ u ∈ Icc ((run cstar).manStart (k + 1)) ((run cstar).t (k + 1)), 0.991 ≤
      (run cstar).khat k u ∧ (run cstar).khat k u ≤ 1.002)
    (hβex : ∀ sv σv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s)) < 1) →
      overTilt ((run cstar).psi0 (k + 1)) (flatControl sv)
        ((run cstar).childC k ((run cstar).ofSlow k sv)) = 1 →
      HasDerivWithinAt (fun s ↦
        overTilt ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s))) σv
        (Iic sv) sv →
      ∀ s ∈ Icc sv (sv + cstar.D),
        ReducedSystem.flatBeta ((run cstar).psi0 (k + 1)) σv cstar.D (s - sv)
        ((run cstar).childC k ((run cstar).ofSlow k s)) ≤ 1.35)
    (hGpos : ∀ u ∈ Icc (T.t k) ((run cstar).t (k + 1)), 0 < (run cstar).growth (k + 1) u)
    (hconta : ContinuousOn (fun u ↦
      -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
        (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) (Icc (T.t k)
          ((run cstar).t (k + 1)))) :
    (∀ u ∈ Icc tv ((run cstar).t (k + 1)), (run cstar).xiN (k + 1) u 0 ≤ 0) ∧
    (∀ u ∈ Icc tv ((run cstar).t (k + 1)),
      -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
          (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1)) ≤
            1.3 * (run cstar).psi0 (k + 1) ^ 2 ∧
      |(run cstar).xiN (k + 1) u 0| ≤ 0.36) ∧
    Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) * (run cstar).psi0 (k + 1) *
          ((run cstar).t (k + 1) - tv) ≤ 1.60 ∧
    MonotoneOn ((run cstar).growth (k + 1)) (Icc tv ((run cstar).t (k + 1))) ∧
    (∀ u ∈ Ico tv ((run cstar).t (k + 1)), 0 < (run cstar).whatD (k + 1) u) ∧
          (run cstar).whatD (k + 1) ((run cstar).t (k + 1)) = 0 := by
  obtain ⟨hψ800, c₀, Θ₀, w, hbox, d, hd1, hbig, hsmall, M, hMD, htraj⟩ := hdr cstar
  have hψ0 : 0 < (run cstar).psi0 (k + 1) := hbox.1.ψ₀_pos
  have hψ01 : (run cstar).psi0 (k + 1) ≤ 1 / 100 := hbox.1.ψ₀_le
  have hψ001 : (run cstar).psi0 (k + 1) ≤ 0.01 := hψ800.trans (by norm_num)
  obtain ⟨ψref, _, _, sv, σv, hsv, hbefore, hcross, hder, _, hSD⟩ := (hrun cstar).manoeuvre
  have hD : 0 < cstar.D := cstar.pos
  have hσc : 0 < Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) := Real.sqrt_pos.2 (mul_pos hκ hA4)
  have hϖ : 0 < (run cstar).varpiS k := by
    have h2 : 0 < (run cstar).varpiS k / (run cstar).psi0 (k + 1) := by
      by_contra hcon
      push Not at hcon
      have : Real.exp 1e-6 * ((run cstar).varpiS k / (run cstar).psi0 (k + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcon
      linarith [hsig.2]
    rcases div_pos_iff.1 h2 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · linarith
  have hms_tD : (run cstar).manStart (k + 1) < (run cstar).t (k + 1) := (hrun cstar).tD_gt.2
  have htk_ms : T.t k < (run cstar).manStart (k + 1) := (hrun cstar).win_pos
  have htIn : (run cstar).tIn (k + 1) = T.t k := by
    change (run cstar).t (k + 1 - 1) = T.t k
    simpa using ((hrun cstar).agrees.times k le_rfl).1
  have hslow_of : ∀ s, (run cstar).slow k ((run cstar).ofSlow k s) = s := by
    intro s
    unfold TowerData.slow TowerData.ofSlow
    have : (run cstar).psi0 (k + 1) *
        Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) =
        (run cstar).varpiS k := rfl
    rw [this, show (run cstar).manStart (k + 1) + s / (run cstar).varpiS k -
        (run cstar).manStart (k + 1) = s / (run cstar).varpiS k by ring, mul_div_cancel₀ _ hϖ.ne']
  have hof_slow : ∀ u, (run cstar).ofSlow k ((run cstar).slow k u) = u := by
    intro u
    unfold TowerData.slow TowerData.ofSlow
    have : (run cstar).psi0 (k + 1) *
        Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) =
        (run cstar).varpiS k := rfl
    rw [this]; field_simp; ring
  have hslow_mono : ∀ a b, a ≤ b → (run cstar).slow k a ≤ (run cstar).slow k b := by
    intro a b hab
    unfold TowerData.slow
    have : (run cstar).psi0 (k + 1) *
        Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) =
        (run cstar).varpiS k := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hofs_lt : ∀ a b, a < b → (run cstar).ofSlow k a < (run cstar).ofSlow k b := by
    intro a b h
    unfold TowerData.ofSlow
    have := div_lt_div_of_pos_right h hϖ
    linarith
  have hofs_le : ∀ a b, a ≤ b → (run cstar).ofSlow k a ≤ (run cstar).ofSlow k b := by
    intro a b h
    unfold TowerData.ofSlow
    have := div_le_div_of_nonneg_right h hϖ.le
    linarith
  have hofs0 : (run cstar).ofSlow k 0 = (run cstar).manStart (k + 1) := by
    unfold TowerData.ofSlow; simp
  have htD : (run cstar).ofSlow k (sv + cstar.D) = (run cstar).t (k + 1) := by rw [← hSD, hof_slow]
  have htv' : (run cstar).manStart (k + 1) < (run cstar).ofSlow k sv := by
    have := hofs_lt 0 sv hsv; rwa [hofs0] at this
  have hofs_mem : ∀ s ∈ Ioo 0 (sv + cstar.D), (run cstar).ofSlow k s ∈
      Ioo ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)) := by
    grind
  have hsizes : (∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015) ∧
      (∀ s, |d.Λ s| ≤ 0.00032) ∧
      ∀ s, |d.ηadd s| ≤ 0.002 := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · have h1 : k = 1 := by omega
      have hb := hbig h1
      exact ⟨fun s ↦ ⟨hb.eps1 s, hb.eps2 s, hb.eps3 s⟩, hb.lam, fun s ↦
          (hb.eta s).trans (by norm_num)⟩
    · have hb := hsmall h2
      exact ⟨fun s ↦ ⟨(hb.eps1 s).trans (by norm_num), (hb.eps2 s).trans (by norm_num),
          (hb.eps3 s).trans (by norm_num)⟩,
        fun s ↦ (hb.lam s).trans (by norm_num), fun s ↦ (hb.eta s).trans (by norm_num)⟩
  have hε2 : ∀ s, 1 + d.ε₂ s ≤ 1.0015 ∧ 0 < 1 + d.ε₂ s := fun s ↦ by
    have := (hsizes.1 s).2.1; rw [abs_le] at this; constructor <;> linarith
  have hε3 : ∀ s, 1 + d.ε₃ s ≤ 1.0015 ∧ 0 < 1 + d.ε₃ s := fun s ↦ by
    have := (hsizes.1 s).2.2; rw [abs_le] at this; constructor <;> linarith
  have hzC : ∀ s, ((run cstar).zOf k s).C = (run cstar).childC k ((run cstar).ofSlow k s) :=
    fun s ↦ by simp [TowerData.zOf, St.C]
  have hzΘ : ∀ s, ((run cstar).zOf k s).Θ = (run cstar).growth (k + 1) ((run cstar).ofSlow k s) :=
    fun s ↦ by simp [TowerData.zOf, St.Θ]
  have hzV : ∀ s, ((run cstar).zOf k s).V = (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
      (run cstar).whatD (k + 1) ((run cstar).ofSlow k s) := fun s ↦ by
    rfl
  have hMSD : M.SD = M.R.sv + cstar.D := by rw [← hMD]; rfl
  have hxz : ∀ s ∈ Icc 0 M.R.sv, M.R.x s = (run cstar).zOf k s := by
    intro s hs
    have h := htraj s ⟨hs.1, by rw [hMSD]; exact hs.2.trans (le_add_of_nonneg_right hD.le)⟩
    unfold FlatManoeuvre.traj at h
    rwa [ite_eq_left hs.2] at h
  have hOTtraj := M.overTilt
  have hyz : ∀ s ∈ Icc M.R.sv (M.R.sv + cstar.D), M.y s = (run cstar).zOf k s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hOTtraj.1]; exact hxz _ ⟨M.R.sv_pos.le, le_rfl⟩
    · have h' := htraj s ⟨M.R.sv_pos.le.trans hs.1, by rw [hMSD]; exact hs.2⟩
      unfold FlatManoeuvre.traj at h'
      rw [ite_eq_right (not_le.2 h), ite_eq_left (by rw [hMD]; exact hs.2)] at h'
      exact h'
  have hMsv : M.R.sv = sv := by
    rcases lt_trichotomy M.R.sv sv with h | h | h
    · exfalso
      have h1 := hbefore M.R.sv ⟨M.R.sv_pos.le, h⟩
      have h2 := M.R.crossing
      rw [hxz _ ⟨M.R.sv_pos.le, le_rfl⟩, hzC] at h2
      linarith
    · exact h
    · exfalso
      have h1 := M.R.before sv ⟨hsv.le, h⟩
      rw [hxz _ ⟨hsv.le, h.le⟩, hzC] at h1
      linarith [hcross]
  obtain ⟨hsv1, hCsv, -, -, hΦsv1, hσMpos, hCvpos, -⟩ :=
    stretch_bound_run_aux ⟨hbox.1, hbox.2⟩ d hd1 hsizes.1 hsizes.2.1 hsizes.2.2 M.R
  set σM := ReducedSystem.dressedCoastSigma ((run cstar).psi0 (k + 1)) d M.R.sv
      (M.R.x M.R.sv) with hσMdef
  rw [hMD] at hOTtraj
  rw [hMsv] at hOTtraj hxz hyz hsv1 hCsv
  obtain ⟨Rc, hKc⟩ := (hrun cstar).kin (k + 1) (by omega) le_rfl
  obtain ⟨hk1, hk2⟩ := hkhat ((run cstar).manStart (k + 1)) ⟨le_rfl, hms_tD.le⟩
  have hkpos : 0 < (run cstar).khat k ((run cstar).manStart (k + 1)) :=
    lt_of_lt_of_le (by norm_num) hk1
  have hAms : 0 < Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) := by
    have hϖ' : 0 < (run cstar).psi0 (k + 1) *
        Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) := hϖ
    rcases lt_or_ge 0 (Real.sqrt
        (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1)))) with h | h
    · exact h
    · exact absurd hϖ' (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hψ0.le h))
  have hlamdef : (run cstar).levelScale k =
      Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) /
      (Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) *
        (run cstar).khat k ((run cstar).manStart (k + 1))) := rfl
  have hlampos : 0 < (run cstar).levelScale k := by
    rw [hlamdef]; exact div_pos hAms (mul_pos hσc hkpos)
  have hlamϖ : (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) =
      (run cstar).varpiS k / (run cstar).khat k ((run cstar).manStart (k + 1)) := by
    rw [hlamdef]
    change _ = (run cstar).psi0 (k + 1) *
        Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) / _
    field_simp
  have hK : (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) * ((run cstar).varpiS k)⁻¹ *
      (run cstar).khat k ((run cstar).manStart (k + 1)) = 1 := by
    rw [hlamϖ]; field_simp
  obtain ⟨htan0, _, htan2⟩ := excursion_le_aux_tan _ hψ0 hψ001
  have hCv0 : 0 < (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) :=
    div_pos hψ0 htan0
  have hCv1 : (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) *
      (Real.tan ((run cstar).psi0 (k + 1)) / (run cstar).psi0 (k + 1)) = 1 := by
    field_simp
  have hCvlo : 1 / 1.0001 ≤ (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) htan0]; linarith only [htan2]
  have hfloor : ∀ u ∈ Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)),
      (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) ≤ (run cstar).childC k u := by
    intro u hu
    have hms_u : (run cstar).manStart (k + 1) ≤ u := htv'.le.trans hu.1
    have hdrv := (hcond u ⟨htk_ms.le.trans (htv'.le.trans hu.1), hu.2⟩).2.1
    refine hdrv.2.2.1 hms_u ⟨sv, ⟨hsv.le, ?_⟩, hcross⟩
    have := hslow_mono _ _ hu.1
    rwa [hslow_of] at this
  have hCpos : ∀ u ∈ Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)), 0 <
      (run cstar).childC k u := fun u hu ↦ hCv0.trans_le (hfloor u hu)
  have hOT : ∀ s ∈ Ioo sv (sv + cstar.D),
      (run cstar).xiN (k + 1) ((run cstar).ofSlow k s) 0 = (1 + d.ε₃ s) *
          ((run cstar).childC k ((run cstar).ofSlow k s) *
            (1 - flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
              ((run cstar).childC k ((run cstar).ofSlow k s))) /
            otDen ((run cstar).psi0 (k + 1))
              (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
                ((run cstar).childC k ((run cstar).ofSlow k s)) - 1)
              ((run cstar).childC k ((run cstar).ofSlow k s))) *
                (run cstar).khat k ((run cstar).manStart (k + 1)) ∧
      ((run cstar).whatD (k + 1) ((run cstar).ofSlow k s) ≠ 0 →
        -(inner ℝ (perp ((run cstar).xiN (k + 1) ((run cstar).ofSlow k s)))
          ((run cstar).Glt (k + 1) ((run cstar).ofSlow k s))) /
            (‖(run cstar).xiN (k + 1) ((run cstar).ofSlow k s)‖ ^ 2 * (run cstar).Aflat4 (k + 1)) =
          (1 + d.ε₂ s) * (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
            (run cstar).varpiS k /
            (Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) * feedDen ((run cstar).psi0 (k + 1))
              ((run cstar).childC k ((run cstar).ofSlow k s)))) ∧
      HasDerivAt (fun s ↦ ((run cstar).zOf k s).V) ((1 + d.ε₃ s) *
          ((run cstar).childC k ((run cstar).ofSlow k s) *
            (1 - flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
              ((run cstar).childC k ((run cstar).ofSlow k s))) /
            otDen ((run cstar).psi0 (k + 1))
              (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
                ((run cstar).childC k ((run cstar).ofSlow k s)) - 1)
              ((run cstar).childC k ((run cstar).ofSlow k s)) * (run cstar).growth (k + 1)
                ((run cstar).ofSlow k s))) s ∧
      HasDerivAt (fun s ↦ ((run cstar).zOf k s).Θ)
        ((1 + d.ε₂ s) * (((run cstar).zOf k s).V / feedDen ((run cstar).psi0 (k + 1))
          ((run cstar).childC k ((run cstar).ofSlow k s)))) s := by
    intro s hs
    have hd' : HasDerivAt ((run cstar).zOf k)
        (flatOverTiltField ((run cstar).psi0 (k + 1)) σM cstar.D sv d s
          ((run cstar).zOf k s)) s := by
      have h := hOTtraj.2.2 s hs
      rw [hyz s ⟨hs.1.le, hs.2.le⟩] at h
      exact h.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun s' hs' ↦
          (hyz s' ⟨hs'.1.le, hs'.2.le⟩).symm)
    obtain ⟨h2, h3⟩ := hab_aux_landing_aux_route (run cstar) k _ Rc hKc s
        (hofs_mem s ⟨hsv.trans hs.1, hs.2⟩) _ hd'
    have e3 : flatOverTiltField ((run cstar).psi0 (k + 1)) σM cstar.D sv d s ((run cstar).zOf k s)
        3 = (1 + d.ε₃ s) *
        (((run cstar).zOf k s).C *
          (1 - flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv) ((run cstar).zOf k s).C) /
          otDen ((run cstar).psi0 (k + 1))
            (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv) ((run cstar).zOf k s).C - 1)
            ((run cstar).zOf k s).C *
          ((run cstar).zOf k s).Θ) := rfl
    have e2 : flatOverTiltField ((run cstar).psi0 (k + 1)) σM cstar.D sv d s
        ((run cstar).zOf k s) 2 =
        (1 + d.ε₂ s) * (((run cstar).zOf k s).V / feedDen ((run cstar).psi0 (k + 1))
          ((run cstar).zOf k s).C) := rfl
    rw [e3, hzC, hzΘ] at h3
    rw [e2, hzC, hzV] at h2
    have hG : (run cstar).growth (k + 1) ((run cstar).ofSlow k s) ≠ 0 :=
      (hGpos _ ⟨by rw [← htIn]; exact (hofs_mem s ⟨hsv.trans hs.1, hs.2⟩).1.le,
        (hofs_mem s ⟨hsv.trans hs.1, hs.2⟩).2.le⟩).ne'
    refine ⟨hab_aux_landing_aux_solve hG hK h3.symm, fun hw ↦ ?_, ?_, ?_⟩
    · have hfd : feedDen ((run cstar).psi0 (k + 1))
          ((run cstar).childC k ((run cstar).ofSlow k s)) ≠ 0 := by
        unfold feedDen; positivity
      exact hab_aux_landing_aux_solve_a hw hσc.ne' hϖ.ne' hfd h2.symm
    · have := (hasDerivAt_pi.1 hd') 3
      rw [e3, hzC, hzΘ] at this
      exact this
    · have := (hasDerivAt_pi.1 hd') 2
      rw [e2, hzC] at this
      exact this
  have hexp : Real.exp (0.0033 : ℝ) ≤ 1.0067 := by cega
  have hτC : ∀ u ∈ Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)),
      1 ≤ (run cstar).childC k u *
        (Real.tan ((run cstar).psi0 (k + 1)) / (run cstar).psi0 (k + 1)) := by
    intro u hu
    calc (1 : ℝ) = (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) *
        (Real.tan ((run cstar).psi0 (k + 1)) / (run cstar).psi0 (k + 1)) := hCv1.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hfloor u hu) (div_pos htan0 hψ0).le
  have hsIcc : ∀ s ∈ Icc sv (sv + cstar.D), (run cstar).ofSlow k s ∈
      Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)) :=
    fun s hs ↦ ⟨hofs_le _ _ hs.1, by rw [← htD]; exact hofs_le _ _ hs.2⟩
  have hβge : ∀ s ∈ Icc sv (sv + cstar.D),
      1 ≤ flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
        ((run cstar).childC k ((run cstar).ofSlow k s)) := by
    intro s hs
    exact (flat_parking_exists_beta_aux hCv1 (div_pos htan0 hψ0).le hσMpos.le hD (sub_nonneg.2 hs.1)
        (by linarith only [hs.2])
      (hfloor _ (hsIcc s hs))).1
  have hβgt : ∀ s ∈ Ioo sv (sv + cstar.D),
      1 < flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
        ((run cstar).childC k ((run cstar).ofSlow k s)) :=
    fun s hs ↦ hab_aux_landing_aux_beta_gt (hτC _ (hsIcc s ⟨hs.1.le, hs.2.le⟩)) hσMpos
      (sub_pos.2 hs.1) (by linarith only [hs.2])
  have hGs : ∀ s ∈ Icc sv (sv + cstar.D), 0 < (run cstar).growth (k + 1) ((run cstar).ofSlow k s) :=
    fun s hs ↦ hGpos _ ⟨(htk_ms.trans htv').le.trans (hsIcc s hs).1, (hsIcc s hs).2⟩
  have hVcont : ContinuousOn (fun s ↦ ((run cstar).zOf k s).V) (Icc sv (sv + cstar.D)) :=
    (continuous_apply 3).comp_continuousOn (hOTtraj.2.1.congr fun s hs ↦ (hyz s hs).symm)
  have hΘcont : ContinuousOn (fun s ↦ ((run cstar).zOf k s).Θ) (Icc sv (sv + cstar.D)) :=
    (continuous_apply 2).comp_continuousOn (hOTtraj.2.1.congr fun s hs ↦ (hyz s hs).symm)
  have hVd : ∀ s ∈ Ioo sv (sv + cstar.D), deriv (fun s ↦ ((run cstar).zOf k s).V) s < 0 := by
    intro s hs
    rw [(hOT s hs).2.2.1.deriv]
    have hC := hCpos _ (hsIcc s ⟨hs.1.le, hs.2.le⟩)
    have hβ := hβgt s hs
    have hden : 0 < otDen ((run cstar).psi0 (k + 1))
        (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
          ((run cstar).childC k ((run cstar).ofSlow k s)) - 1)
        ((run cstar).childC k ((run cstar).ofSlow k s)) := by
      unfold otDen; exact Real.sqrt_pos.2 (by positivity)
    have h1 : (run cstar).childC k ((run cstar).ofSlow k s) *
        (1 - flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
          ((run cstar).childC k ((run cstar).ofSlow k s))) /
        otDen ((run cstar).psi0 (k + 1))
          (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
            ((run cstar).childC k ((run cstar).ofSlow k s)) - 1)
          ((run cstar).childC k ((run cstar).ofSlow k s)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hC (sub_neg.2 hβ)) hden
    exact mul_neg_of_pos_of_neg (hε3 s).2 (mul_neg_of_neg_of_pos h1 (hGs s ⟨hs.1.le, hs.2.le⟩))
  have hVanti : StrictAntiOn (fun s ↦ ((run cstar).zOf k s).V) (Icc sv (sv + cstar.D)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hVcont (by rw [interior_Icc]; exact hVd)
  have hVend : ((run cstar).zOf k (sv + cstar.D)).V = 0 := by rw [hzV, htD, hpark, mul_zero]
  have hVpos : ∀ s ∈ Ico sv (sv + cstar.D), 0 < ((run cstar).zOf k s).V := by
    intro s hs
    have := hVanti ⟨hs.1, hs.2.le⟩ ⟨by linarith only [hs.1, hs.2], le_rfl⟩ hs.2
    dsimp only at this
    rwa [hVend] at this
  have hwpos' : ∀ s ∈ Ico sv (sv + cstar.D), 0 <
      (run cstar).whatD (k + 1) ((run cstar).ofSlow k s) := by
    intro s hs
    have := hVpos s hs
    rw [hzV] at this
    exact (mul_pos_iff_of_pos_left (mul_pos hψ0 hlampos)).1 this
  have hΘmono : MonotoneOn (fun s ↦ ((run cstar).zOf k s).Θ) (Icc sv (sv + cstar.D)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hΘcont ?_ ?_
    · rw [interior_Icc]; exact fun s hs ↦ (hOT s hs).2.2.2.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hOT s hs).2.2.2.deriv]
      have hV : 0 ≤ ((run cstar).zOf k s).V := (hVpos s ⟨hs.1.le, hs.2⟩).le
      have hfd : 0 < feedDen ((run cstar).psi0 (k + 1))
          ((run cstar).childC k ((run cstar).ofSlow k s)) := by
        unfold feedDen; positivity
      exact mul_nonneg (hε2 s).2.le (div_nonneg hV hfd.le)
  have hsol := M.R.solves
  rw [hMsv] at hsol
  obtain ⟨hxc, hxd⟩ := hsol
  have hzc0 : ContinuousOn ((run cstar).zOf k) (Icc 0 sv) := hxc.congr fun s hs ↦ (hxz s hs).symm
  have hzd0 : ∀ s ∈ Ioo 0 sv, HasDerivAt ((run cstar).zOf k)
      (dressedRsField ((run cstar).psi0 (k + 1)) d s (flatControl s) ((run cstar).zOf k s)) s := by
    intro s hs
    have h := hxd s hs
    rw [hxz s ⟨hs.1.le, hs.2.le⟩] at h
    exact h.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun s' hs' ↦
        (hxz s' ⟨hs'.1.le, hs'.2.le⟩).symm)
  have hslow_lt : ∀ a b, a < b → (run cstar).slow k a < (run cstar).slow k b := by
    intro a b hab
    unfold TowerData.slow
    have : (run cstar).psi0 (k + 1) *
        Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) =
        (run cstar).varpiS k := rfl
    rw [this]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hab _) hϖ
  have hslow_ms : (run cstar).slow k ((run cstar).manStart (k + 1)) = 0 := by
    unfold TowerData.slow; simp
  have htveq : tv = (run cstar).ofSlow k sv := by
    rcases lt_trichotomy tv ((run cstar).ofSlow k sv) with h | h | h
    · exfalso
      have hs₀ : (run cstar).slow k tv ∈ Ioo 0 sv := by
        constructor
        · have := hslow_lt _ _ htv.1; rwa [hslow_ms] at this
        · have := hslow_lt _ _ h; rwa [hslow_of] at this
      have hu : (run cstar).ofSlow k ((run cstar).slow k tv) = tv := hof_slow tv
      obtain ⟨-, h3⟩ := hab_aux_landing_aux_route (run cstar) k _ Rc hKc _
        (by rw [hu, htIn]; exact ⟨htk_ms.trans htv.1, htv.2⟩) _ (hzd0 _ hs₀)
      have e3 : dressedRsField ((run cstar).psi0 (k + 1)) d ((run cstar).slow k tv)
          (flatControl ((run cstar).slow k tv))
          ((run cstar).zOf k ((run cstar).slow k tv)) 3 = (1 + d.ε₃ ((run cstar).slow k tv)) *
          (torque ((run cstar).psi0 (k + 1)) (flatControl ((run cstar).slow k tv))
            ((run cstar).zOf k ((run cstar).slow k tv)).C *
            ((run cstar).zOf k ((run cstar).slow k tv)).Θ) := rfl
      rw [e3, hzC, hzΘ, hu] at h3
      have hG : (run cstar).growth (k + 1) tv ≠ 0 :=
        (hGpos tv ⟨(htk_ms.trans htv.1).le, htv.2.le⟩).ne'
      have hb := hab_aux_landing_aux_solve hG hK h3.symm
      have hβ : overTilt ((run cstar).psi0 (k + 1)) (flatControl ((run cstar).slow k tv))
          ((run cstar).childC k tv) < 1 := by
        have := hbefore _ ⟨hs₀.1.le, hs₀.2⟩; dsimp only at this; rwa [hu] at this
      obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux ((run cstar).slow k tv)
      have hcos :
          0 < Real.cos ((run cstar).psi0 (k + 1) * flatControl ((run cstar).slow k tv)) := by
        unfold flatControl
        refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · linarith only [Real.pi_gt_three, mul_nonneg hψ0.le hH0]
        · have h1 := mul_le_mul_of_nonneg_left hH1 hψ0.le
          rw [mul_one] at h1
          linarith only [Real.pi_gt_three, h1, hψ01]
      have htq : 0 < torque ((run cstar).psi0 (k + 1)) (flatControl ((run cstar).slow k tv))
          ((run cstar).childC k tv) := by
        rw [ReducedSystem.hab_h1_signs_torque_aux _ _ _ hψ0.ne' hcos.ne']; exact mul_pos
            hcos (sub_pos.2 hβ)
      have : 0 < (run cstar).xiN (k + 1) tv 0 := by
        rw [hb]; exact mul_pos (mul_pos (hε3 _).2 htq) hkpos
      exact absurd hbtv this.ne'
    · exact h
    · exfalso
      set u := ((run cstar).ofSlow k sv + tv) / 2 with hu_def
      have hu1 : (run cstar).ofSlow k sv < u := by rw [hu_def]; linarith only [h]
      have hu2 : u < tv := by rw [hu_def]; linarith only [h]
      have hpos := hbpos u ⟨by linarith only [htk_ms, htv', hu1], hu2⟩
      have hs₁ : (run cstar).slow k u ∈ Ioo sv (sv + cstar.D) := by
        constructor
        · have := hslow_lt _ _ hu1; rwa [hslow_of] at this
        · have := hslow_lt _ _ (hu2.trans htv.2); rwa [hSD] at this
      have hb := (hOT _ hs₁).1
      rw [hof_slow] at hb
      have hC := hCpos u ⟨hu1.le, (hu2.trans htv.2).le⟩
      have hβ1 := hβge _ ⟨hs₁.1.le, hs₁.2.le⟩
      rw [hof_slow] at hβ1
      have hden : 0 ≤ otDen ((run cstar).psi0 (k + 1))
          (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D ((run cstar).slow k u - sv)
            ((run cstar).childC k u) - 1)
          ((run cstar).childC k u) := Real.sqrt_nonneg _
      have hle : (run cstar).xiN (k + 1) u 0 ≤ 0 := by
        rw [hb]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hε3 _).2.le
          (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hC.le (sub_nonpos.2 hβ1)) hden)) hkpos.le
      exact absurd hpos (not_lt.2 hle)
  have hdur : (run cstar).t (k + 1) - tv = cstar.D / (run cstar).varpiS k := by
    rw [htveq, ← htD]; unfold TowerData.ofSlow; ring
  have hsl : ∀ u ∈ Icc tv ((run cstar).t (k + 1)),
      (run cstar).slow k u ∈ Icc sv (sv + cstar.D) ∧
      (run cstar).ofSlow k ((run cstar).slow k u) = u := by
    intro u hu
    refine ⟨⟨?_, ?_⟩, hof_slow u⟩
    · have := hslow_mono _ _ hu.1; rwa [htveq, hslow_of] at this
    · have := hslow_mono _ _ hu.2; rwa [hSD] at this
  have hsl' : ∀ u ∈ Ioo tv ((run cstar).t (k + 1)), (run cstar).slow k u ∈
      Ioo sv (sv + cstar.D) := by
    intro u hu
    constructor
    · have := hslow_lt _ _ hu.1; rwa [htveq, hslow_of] at this
    · have := hslow_lt _ _ hu.2; rwa [hSD] at this
  have hσeq : σv = σM := by
    have h := hab_aux_landing_aux_sigma hd1 hψ0 hψ01 hsv1.le ((run cstar).zOf k) hzc0 hzd0
      (by simpa only [hzC] using hder)
    rw [h, hσMdef, hMsv, hxz sv ⟨hsv.le, le_rfl⟩]
  have hβle : ∀ s ∈ Icc sv (sv + cstar.D),
      flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
        ((run cstar).childC k ((run cstar).ofSlow k s)) ≤ 1.35 := by
    intro s hs
    have := hβex sv σv hsv hbefore hcross hder s hs
    rwa [hσeq] at this
  have hbI : ∀ u ∈ Ioo tv ((run cstar).t (k + 1)), (run cstar).xiN (k + 1) u 0 ≤ 0 ∧
      |(run cstar).xiN (k + 1) u 0| ≤ 0.36 := by
    intro u hu
    have hs := hsl' u hu
    have hb := (hOT _ hs).1
    rw [hof_slow] at hb
    have hC := hCpos u ⟨by rw [← htveq]; exact hu.1.le, hu.2.le⟩
    have hβ1 := hβge _ ⟨hs.1.le, hs.2.le⟩
    have hβ2 := hβle _ ⟨hs.1.le, hs.2.le⟩
    rw [hof_slow] at hβ1 hβ2
    exact hab_aux_landing_aux_bbound hb (hε3 _).1 (hε3 _).2 hk2 hkpos hC hβ1 hβ2
  have haI : ∀ u ∈ Ioo tv ((run cstar).t (k + 1)),
      -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
          (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1)) ≤
            1.3 * (run cstar).psi0 (k + 1) ^ 2 := by
    intro u hu
    have hs := hsl' u hu
    have hw : (run cstar).whatD (k + 1) u ≠ 0 := by
      have := hwpos' _ ⟨hs.1.le, hs.2⟩; rw [hof_slow] at this; exact this.ne'
    have h := (hOT _ hs).2.1
    rw [hof_slow] at h
    rw [h hw]
    have hC := hCpos u ⟨by rw [← htveq]; exact hu.1.le, hu.2.le⟩
    have hCf := hfloor u ⟨by rw [← htveq]; exact hu.1.le, hu.2.le⟩
    have hClo : 1 / 1.0001 ≤ (run cstar).childC k u := hCvlo.trans hCf
    have hfd : (1 / 1.0001) ^ 2 ≤ feedDen ((run cstar).psi0 (k + 1)) ((run cstar).childC k u) := by
      unfold feedDen
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 1.0001) hClo 2,
          sq_nonneg ((run cstar).psi0 (k + 1))]
    have hϖσ : (run cstar).varpiS k ≤
        (run cstar).psi0 (k + 1) * (1.0067 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1))) := by
      have h1 := hsig.1
      have h2 : (run cstar).varpiS k / (run cstar).psi0 (k + 1) ≤
          Real.exp 0.0033 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) := by
        have he : Real.exp (-0.0033) * Real.exp 0.0033 = 1 := by rw [← Real.exp_add]; norm_num
        calc (run cstar).varpiS k / (run cstar).psi0 (k + 1)
            = Real.exp 0.0033 * (Real.exp (-0.0033) *
              ((run cstar).varpiS k / (run cstar).psi0 (k + 1))) := by
              cas
          _ ≤ Real.exp 0.0033 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      rw [div_le_iff₀ hψ0] at h2
      calc (run cstar).varpiS k ≤ Real.exp 0.0033 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) *
            (run cstar).psi0 (k + 1) := h2
        _ ≤ 1.0067 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) *
            (run cstar).psi0 (k + 1) := by gcongr
        _ = (run cstar).psi0 (k + 1) *
            (1.0067 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1))) := by ring
    have hψlam : (run cstar).psi0 (k + 1) * (run cstar).levelScale k =
        (run cstar).varpiS k / ((run cstar).khat k ((run cstar).manStart (k + 1)) *
          Real.sqrt (κ * (run cstar).Aflat4 (k + 1))) := by
      rw [eq_div_iff (mul_ne_zero hkpos.ne' hσc.ne')]
      calc (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
            ((run cstar).khat k ((run cstar).manStart (k + 1)) *
              Real.sqrt (κ * (run cstar).Aflat4 (k + 1)))
          = (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
            Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) *
            (run cstar).khat k ((run cstar).manStart (k + 1)) := by ring
        _ = (run cstar).varpiS k / (run cstar).khat k ((run cstar).manStart (k + 1)) *
            (run cstar).khat k ((run cstar).manStart (k + 1)) := by rw [hlamϖ]
        _ = (run cstar).varpiS k := by field_simp
    exact hab_aux_landing_aux_abound hσc hk1 hfd (hε2 _).1 hϖ.le hϖσ hψlam
  refine ⟨?_, ?_, ?_, ?_, ?_, hpark⟩
  · intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h, hbtv]
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · rw [h', hvert]
    exact (hbI u ⟨h, h'⟩).1
  · intro u hu
    refine ⟨?_, ?_⟩
    · have hcl : closure (Ioo tv ((run cstar).t (k + 1))) =
          Icc tv ((run cstar).t (k + 1)) := closure_Ioo htv.2.ne
      exact le_on_closure (f := fun u ↦
          -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
          (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) (g :=
            fun _ ↦ 1.3 * (run cstar).psi0 (k + 1) ^ 2)
        haI (hconta.mono (by rw [hcl]; exact Icc_subset_Icc (htk_ms.trans htv.1).le le_rfl))
          continuousOn_const
        (by rw [hcl]; exact hu)
    · rcases eq_or_lt_of_le hu.1 with h | h
      · rw [← h, hbtv, abs_zero]; norm_num
      rcases eq_or_lt_of_le hu.2 with h' | h'
      · rw [h', hvert, abs_zero]; norm_num
      exact (hbI u ⟨h, h'⟩).2
  · rw [hdur]
    have h1 : Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) * (run cstar).psi0 (k + 1) *
        (cstar.D / (run cstar).varpiS k)
        = Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) /
          ((run cstar).varpiS k / (run cstar).psi0 (k + 1)) * cstar.D := by
      field_simp
    rw [h1]
    have hq : 0 < (run cstar).varpiS k / (run cstar).psi0 (k + 1) := div_pos hϖ hψ0
    have h2 : Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) /
        ((run cstar).varpiS k / (run cstar).psi0 (k + 1)) ≤ Real.exp 1e-6 := by
      rw [div_le_iff₀ hq]; exact hsig.2
    have he : Real.exp (1e-6 : ℝ) ≤ 1.000002 := by cega
    calc Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) /
          ((run cstar).varpiS k / (run cstar).psi0 (k + 1)) * cstar.D
        ≤ 1.000002 * 1.556 := mul_le_mul (h2.trans he) hDstar hD.le (by norm_num)
      _ ≤ 1.60 := by norm_num
  · intro u hu v hv huv
    have h := hΘmono (hsl u hu).1 (hsl v hv).1 (hslow_mono _ _ huv)
    simp only [hzΘ] at h
    rwa [(hsl u hu).2, (hsl v hv).2] at h
  · intro u hu
    have hs : (run cstar).slow k u ∈ Ico sv (sv + cstar.D) :=
      ⟨(hsl u ⟨hu.1, hu.2.le⟩).1.1, by have := hslow_lt _ _ hu.2; rwa [hSD] at this⟩
    have := hwpos' _ hs
    rwa [hof_slow] at this

end Tower
end BoussinesqBlowup
