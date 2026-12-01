/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.StageStep.Landing.Prefix
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Real.Pi.Bounds

import BoussinesqBlowup.StageStep.NextStage.DriveWindow
public import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget
import CAS.CEGA

/-!
# The child's gauge scalars and the strain of the stage

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `child_gauge_scalars_aux_logN`: For `Λ ≥ 0`, `log N = Λ / (m0 + β)`, so `log N ≥ 8 β Λ` and `N >
  0`, the first link of the frequency chain (9.12) of the book.
* `child_gauge_scalars_aux_abs14`: Consequences of the explicit condition `32 log (1/β) + 80 ≤ β L`:
  `L ≥ 6400`, `1/β ≤ L/80`, `16 log L ≤ β L` and the other size bounds used for the gauge.
* `child_gauge_scalars_aux_kappa`: `|log κ| ≤ 30` gives `κ ≤ e^30` and `κ⁻¹ ≤ e^30`.
* `child_gauge_scalars_aux_e30`: `e^30 ≤ 1.1e13`.
* `Omega_continuousOn_of_run`: The shear rates of the layers of `T'` are continuous on stage `k`,
  from the continuity of the amplitude propagators and the smoothness of the steering angle.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- For `Λ ≥ 0`, `log N = Λ / (m0 + β)`, so `log N ≥ 8 β Λ` and `N > 0`, the first link of the
frequency chain (9.12) of the book. -/
theorem child_gauge_scalars_aux_logN (p : LayerParams) (hΛ : 0 ≤ p.Λ) :
    Real.log p.N = p.Λ / (p.m0 + p.β) ∧ 8 * p.β * p.Λ ≤ Real.log p.N ∧ 0 < p.N := by
  have hβ := p.β_pos
  have hlog : Real.log p.N = p.Λ / (p.m0 + p.β) := by unfold LayerParams.N; rw [Real.log_exp]
  refine ⟨hlog, ?_, by unfold LayerParams.N; exact Real.exp_pos _⟩
  have hq := SolutionConstruction.Escalation.esc_available_q_aux p.β hβ p.β_le
  have hm0 : SolutionConstruction.Escalation.m0 p.β = p.m0 := rfl
  unfold SolutionConstruction.Escalation.qβ at hq
  rw [hm0] at hq
  have hD : 0 < (p.m0 : ℝ) + p.β := by positivity
  rw [hlog, le_div_iff₀ hD]
  rw [le_div_iff₀ hD] at hq
  have h1 : 8 * p.β * ((p.m0 : ℝ) + p.β) ≤ 1 := by nlinarith
  nlinarith

/-- Consequences of the explicit condition `32 log (1/β) + 80 ≤ β L`: `L ≥ 6400`, `1/β ≤ L/80`,
`16 log L ≤ β L` and the other size bounds used for the gauge. -/
theorem child_gauge_scalars_aux_abs14 (β L : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80)
    (h : 32 * Real.log (1 / β) + 80 ≤ β * L) :
    6400 ≤ L ∧ 1 / β ≤ L / 80 ∧ 16 * Real.log L ≤ β * L ∧ Real.exp 30 ≤ L ^ (4 : ℝ) ∧
      Real.log 10 + 2 * Real.log L ≤ 2 * (β * L) ∧ 1 ≤ L := by
  have hib : 80 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith
  have hlb : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by linarith)
  have h80 : 80 ≤ β * L := by linarith
  have hL : 6400 ≤ L := by nlinarith
  have hL1 : 1 ≤ L := by linarith
  refine ⟨hL, ?_, ?_, ?_, ?_, hL1⟩
  · rw [div_le_div_iff₀ hβ (by norm_num)]; linarith
  · have hy : 0 < β * L := by positivity
    have hsplit : Real.log L = Real.log (β * L) + Real.log (1 / β) := by cas
    have h32 : Real.log (β * L) ≤ β * L / 32 + Real.log 32 - 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < β * L / 32 by positivity)
      rw [Real.log_div hy.ne' (by norm_num)] at this; linarith
    have hl32 : Real.log 32 ≤ 3.5 := by cega
    rw [hsplit]; nlinarith
  · have he : Real.exp 8 ≤ 6400 := by cega
    calc Real.exp 30 ≤ Real.exp 32 := Real.exp_le_exp.2 (by norm_num)
      _ = Real.exp 8 ^ (4 : ℝ) := by rw [← Real.exp_mul]; norm_num
      _ ≤ L ^ (4 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le (he.trans hL) (by norm_num)
  · have h10 : Real.log 10 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
    have h16 : 16 * Real.log L ≤ β * L := by
      have hy : 0 < β * L := by positivity
      have hsplit : Real.log L = Real.log (β * L) + Real.log (1 / β) := by cas
      have h32 : Real.log (β * L) ≤ β * L / 32 + Real.log 32 - 1 := by
        have := Real.log_le_sub_one_of_pos (show 0 < β * L / 32 by positivity)
        rw [Real.log_div hy.ne' (by norm_num)] at this; linarith
      have hl32 : Real.log 32 ≤ 3.5 := by cega
      rw [hsplit]; nlinarith
    linarith

/-- `|log κ| ≤ 30` gives `κ ≤ e^30` and `κ⁻¹ ≤ e^30`. -/
theorem child_gauge_scalars_aux_kappa {κ : ℝ} (hκ : 0 < κ) (hlog : |Real.log κ| ≤ 30) :
    κ ≤ Real.exp 30 ∧ κ⁻¹ ≤ Real.exp 30 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hlog
  constructor
  · calc κ = Real.exp (Real.log κ) := (Real.exp_log hκ).symm
      _ ≤ Real.exp 30 := Real.exp_le_exp.2 h2
  · calc κ⁻¹ = Real.exp (-Real.log κ) := by rw [Real.exp_neg, Real.exp_log hκ]
      _ ≤ Real.exp 30 := Real.exp_le_exp.2 (by linarith)

/-- `e^30 ≤ 1.1e13`. -/
theorem child_gauge_scalars_aux_e30 : Real.exp 30 ≤ 1.1e13 := by cega

/-- The shear rates of the layers of `T'` are continuous on stage `k`, from the continuity of the
amplitude propagators and the smoothness of the steering angle. -/
theorem Omega_continuousOn_of_run {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (t₁ : ℝ)
    (ht0 : 0 ≤ T.t k) (htin : ∀ m, m ≤ k + 1 → T'.tIn m ≤ T.t k) (hkt₁ : T.t k ≤ t₁)
    (hsmooth : ContDiffOn ℝ ∞ T'.ψ (Icc 0 t₁))
    (hRc : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ T'.Rhat m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁)) :
    ∀ m, m ≤ k → ContinuousOn (T'.Omega m) (Icc (T.t k) t₁) := by
  have hsub : Icc (T.t k) t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc ht0 le_rfl
  have hW : ∀ m, 1 ≤ m → m ≤ k + 1 → ContinuousOn (T'.whatD m) (Icc (T.t k) t₁) := by
    intro m hm1 hm
    have hRc := hRc m hm1 hm
    have htin' : T'.tIn m ≤ T.t k := htin m (by omega)
    have hmaps : MapsTo (fun t : ℝ ↦ (t, T'.tIn m)) (Icc (T.t k) t₁)
        (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) :=
      fun t ht ↦ ⟨⟨htin'.trans ht.1, ht.2⟩, ⟨le_rfl, htin'.trans (ht.1.trans ht.2)⟩⟩
    have hsl : ContinuousOn (fun t ↦ T'.Rhat m t (T'.tIn m)) (Icc (T.t k) t₁) :=
      hRc.comp (continuousOn_id.prodMk continuousOn_const) hmaps
    have hv : ContinuousOn (fun t ↦ T'.Rhat m t (T'.tIn m) (e 0)) (Icc (T.t k) t₁) :=
      (ContinuousLinearMap.apply ℝ R2 (e 0)).continuous.comp_continuousOn hsl
    exact (continuous_apply 1).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hv)
  have hramp : ∀ m, ContinuousOn (T'.ramp m) (Icc (T.t k) t₁) := fun m ↦
    (Pr.hw.smooth.continuous.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hOm0 : ContinuousOn T'.Om0 (Icc (T.t k) t₁) := by
    have hfun : T'.Om0 = fun t' ↦ κ * T'.base.A0 * ∫ τ in (0 : ℝ)..t', Real.sin (T'.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T'.ψ τ)) (uIcc 0 t₁) volume := by
      rw [uIcc_of_le (ht0.trans hkt₁)]
      exact (Real.continuous_sin.comp_continuousOn hsmooth.continuousOn).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le (ht0.trans hkt₁)] at hprim
    exact (continuousOn_const.mul hprim).mono hsub
  intro m hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; have : T'.Omega 0 = T'.Om0 := by funext s; simp [TowerData.Omega]
    rw [this]; exact hOm0
  · have heq : T'.Omega m = fun s ↦
        TowerData.sgnAmp * (T'.nu m * (T'.ramp m s * (T'.P m).thetaSeed * T'.whatD m s)) := by
      funext s; simp [TowerData.Omega, Nat.pos_iff_ne_zero.1 hpos]
    rw [heq]
    exact continuousOn_const.mul
        (continuousOn_const.mul ((((hramp m).mul continuousOn_const)).mul (hW m hpos (by omega))))

end Tower
end BoussinesqBlowup
