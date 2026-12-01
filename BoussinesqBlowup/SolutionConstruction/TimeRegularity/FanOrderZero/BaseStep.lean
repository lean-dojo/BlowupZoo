/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds

/-!
# The slow step on the base stage

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `fan_step_slow_base_aux_slots_of`: The slow slots of the base layer are smooth, given the
  order-zero facts and the base kinematics.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg

/-- The slow slots of the base layer are smooth, given the order-zero facts and the base kinematics.
-/
theorem fan_step_slow_base_aux_slots_of {NStar : ℝ → ℝ} (T : TowerData κ Pr)
    (hF : FanOrder0Facts NStar T)
    (hatoms :
      ContDiffOn ℝ ∞ (T.xiN 0) (Icc 0 (T.t 1)) ∧ ContDiffOn ℝ ∞ (T.xiN 1) (Icc 0 (T.t 1)) ∧
      ContDiffOn ℝ ∞ (T.Dlt 0) (Icc 0 (T.t 1)) ∧ ContDiffOn ℝ ∞ (T.Dlt 1) (Icc 0 (T.t 1)) ∧
      ContDiffOn ℝ ∞ (T.Glt 1) (Icc 0 (T.t 1)) ∧ ContDiffOn ℝ ∞ (T.Omega 0) (Icc 0 (T.t 1)) ∧
      (∀ u ∈ Icc 0 (T.t 1), T.xiN 0 u ≠ 0 ∧ T.xiN 1 u ≠ 0 ∧
        0 < inner ℝ (perp (T.xiN 1 u)) (T.xiN 0 u)) ∧
      0 < T.Aflat4 1 ∧ 0 < T.t 1) :
    0 < T.slow 0 (T.t 1) ∧
    ContDiffOn ℝ ∞ (T.realEps1 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (T.realEps2 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (T.realEps3 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (T.realLam 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (T.realEta 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (fun s ↦ T.zOf 0 s 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (fun s ↦ T.zOf 0 s 1) (Icc 0 (T.slow 0 (T.t 1))) := by
  obtain ⟨hx0, hx1, hD0, hD1, hG1, hΩ, hnz, hAf4, _⟩ := hatoms
  obtain ⟨hψpos, hAf, hAms', -, -, hSpos⟩ := fan_order0_aux_stage T hF 0
  have hκ := hF.core.kpos
  have hSR := hF.core.state 1 le_rfl
  have ht0 : T.t 0 = 0 := hSR.t_zero
  have hms := hSR.man_mem 1 le_rfl le_rfl
  simp only [Nat.sub_self] at hms
  rw [ht0] at hms
  have hA0 : ∀ u, T.Agrad 0 u = T.base.A0 :=
    fun u ↦ (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).2.2.1
  have hAms : 0 < T.Agrad 0 (T.manStart (0 + 1)) := by linarith
  have hσpos : 0 < Real.sqrt (κ * T.Agrad 0 (T.manStart (0 + 1))) :=
    Real.sqrt_pos.2 (mul_pos hκ hAms)
  have hϖ : 0 < T.varpiS 0 := mul_pos hψpos hσpos
  have hmaps : MapsTo (T.ofSlow 0) (Icc 0 (T.slow 0 (T.t 1))) (Icc 0 (T.t 1)) := by
    intro s hs
    have h1 : 0 ≤ s / T.varpiS 0 := div_nonneg hs.1 hϖ.le
    have h2 : s / T.varpiS 0 ≤ T.t 1 - T.manStart (0 + 1) := by
      rw [div_le_iff₀ hϖ]; unfold TowerData.slow at hs
      have : T.varpiS 0 = T.psi0 (0 + 1) * Real.sqrt (κ * T.Agrad 0 (T.manStart (0 + 1))) := rfl
      rw [← this] at hs; linarith [hs.2]
    unfold TowerData.ofSlow
    simp only [Nat.zero_add] at hms ⊢
    exact ⟨by linarith [hms.1], by linarith⟩
  have hof : ContDiff ℝ ∞ (T.ofSlow 0) := by
    have : T.ofSlow 0 = fun s ↦ T.manStart (0 + 1) + s / T.varpiS 0 := rfl
    rw [this]; exact contDiff_const.add (contDiff_id.div_const _)
  have hofOn : ContDiffOn ℝ ∞ (T.ofSlow 0) (Icc 0 (T.slow 0 (T.t 1))) := hof.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun u ↦ perp (T.xiN 1 u)) (Icc 0 (T.t 1)) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hx1
  have hp0 : ContDiffOn ℝ ∞ (fun u ↦ perp (T.xiN 0 u)) (Icc 0 (T.t 1)) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hx0
  have hn0 : ContDiffOn ℝ ∞ (fun u ↦ ‖T.xiN 0 u‖) (Icc 0 (T.t 1)) :=
    hx0.norm ℝ fun u hu ↦ (hnz u hu).1
  have hn1 : ContDiffOn ℝ ∞ (fun u ↦ ‖T.xiN 1 u‖) (Icc 0 (T.t 1)) :=
    hx1.norm ℝ fun u hu ↦ (hnz u hu).2.1
  have hunit : ContDiffOn ℝ ∞ (fun u ↦ (‖T.xiN 0 u‖)⁻¹ • T.xiN 0 u) (Icc 0 (T.t 1)) :=
    (hn0.inv fun u hu ↦ norm_ne_zero_iff.2 (hnz u hu).1).smul hx0
  have hkh : ContDiffOn ℝ ∞ (fun u ↦ inner ℝ (perp (T.xiN 1 u)) ((‖T.xiN 0 u‖)⁻¹ • T.xiN 0 u))
      (Icc 0 (T.t 1)) :=
    hp1.inner ℝ hunit
  have hkh0 : ∀ u ∈ Icc 0 (T.t 1),
      inner ℝ (perp (T.xiN 1 u)) ((‖T.xiN 0 u‖)⁻¹ • T.xiN 0 u) ≠ 0 := by
    intro u hu
    rw [real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hnz u hu).1)) (hnz u hu).2.2.ne'
  have hlev0 : ∀ u ∈ Icc 0 (T.t 1), inner ℝ (perp (T.xiN 1 u)) (T.xiN 0 u) ≠ 0 :=
    fun u hu ↦ (hnz u hu).2.2.ne'
  have hC : ContDiffOn ℝ ∞ (T.childC 0) (Icc 0 (T.t 1)) := by
    have := ((contDiffOn_const (c := T.psi0 (0 + 1))).mul (hx1.inner ℝ hunit)).div hkh hkh0
    exact this.congr fun u _ ↦ by unfold TowerData.childC; rfl
  have hCJ : ContDiffOn ℝ ∞ (fun s ↦ T.childC 0 (T.ofSlow 0 s)) (Icc 0 (T.slow 0 (T.t 1))) :=
    hC.comp hofOn hmaps
  have hΩJ : ContDiffOn ℝ ∞ (fun s ↦ (T.Omega 0 (T.ofSlow 0 s) - T.Omega 0 (T.manStart (0 + 1))) /
      Real.sqrt (κ * T.Agrad 0 (T.manStart (0 + 1)))) (Icc 0 (T.slow 0 (T.t 1))) :=
    ((hΩ.comp hofOn hmaps).sub contDiffOn_const).div_const _
  have hE1 : ContDiffOn ℝ ∞ (T.realEps1 0) (Icc 0 (T.slow 0 (T.t 1))) := by
    have : T.realEps1 0 = fun _ ↦ T.base.A0 / T.base.A0 - 1 := by
      funext s; unfold TowerData.realEps1; rw [hA0, hA0]
    rw [this]; exact contDiffOn_const
  have hfd : ContDiffOn ℝ ∞ (fun u ↦ feedDen (T.psi0 (0 + 1)) (T.childC 0 u)) (Icc 0 (T.t 1)) := by
    unfold feedDen; exact contDiffOn_const.add (hC.pow 2)
  have hden2 : ∀ u ∈ Icc 0 (T.t 1), ‖T.xiN 1 u‖ ^ 2 * T.Aflat4 (0 + 1) ≠ 0 := fun u hu ↦
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hnz u hu).2.1)) hAf4.ne'
  have hE2lab : ContDiffOn ℝ ∞ (fun u ↦ Real.sqrt (κ * T.Aflat4 (0 + 1)) *
      (-(inner ℝ (perp (T.xiN (0 + 1) u)) (T.Glt (0 + 1) u)) /
        (‖T.xiN (0 + 1) u‖ ^ 2 * T.Aflat4 (0 + 1))) *
      feedDen (T.psi0 (0 + 1)) (T.childC 0 u) / (T.psi0 (0 + 1) * T.levelScale 0 * T.varpiS 0) -
        1) (Icc 0 (T.t 1)) := by
    have hq : ContDiffOn ℝ ∞ (fun u ↦ -(inner ℝ (perp (T.xiN (0 + 1) u)) (T.Glt (0 + 1) u)) /
        (‖T.xiN (0 + 1) u‖ ^ 2 * T.Aflat4 (0 + 1))) (Icc 0 (T.t 1)) := by
      have := ((hp1.inner ℝ hG1).neg).div ((hn1.pow 2).mul contDiffOn_const) hden2
      exact this.congr fun u _ ↦ rfl
    exact (((contDiffOn_const.mul hq).mul hfd).div_const _).sub contDiffOn_const
  have hE2 : ContDiffOn ℝ ∞ (T.realEps2 0) (Icc 0 (T.slow 0 (T.t 1))) :=
    (hE2lab.comp hofOn hmaps).congr fun s _ ↦ by unfold TowerData.realEps2; rfl
  have hE3lab : ContDiffOn ℝ ∞ (fun u ↦
      T.psi0 (0 + 1) * T.levelScale 0 * Real.sqrt (κ * T.Aflat4 (0 + 1)) *
      inner ℝ (perp (T.xiN (0 + 1) u)) ((‖T.xiN 0 u‖)⁻¹ • T.xiN 0 u) / T.varpiS 0 -
        1) (Icc 0 (T.t 1)) :=
    ((contDiffOn_const.mul hkh).div_const _).sub contDiffOn_const
  have hE3 : ContDiffOn ℝ ∞ (T.realEps3 0) (Icc 0 (T.slow 0 (T.t 1))) :=
    (hE3lab.comp hofOn hmaps).congr fun s _ ↦ by unfold TowerData.realEps3; rfl
  have hdenL : ∀ u ∈ Icc 0 (T.t 1), ‖T.xiN 0 u‖ ^ 2 * T.varpiS 0 ≠ 0 := fun u hu ↦
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hnz u hu).1)) hϖ.ne'
  have hDd : ContDiffOn ℝ ∞ (fun u ↦ T.Dlt (0 + 1) u - T.Dlt 0 u) (Icc 0 (T.t 1)) := hD1.sub hD0
  have hLlab : ContDiffOn ℝ ∞ (fun u ↦
      -((inner ℝ (T.xiN 0 u) ((T.Dlt (0 + 1) u - T.Dlt 0 u) (T.xiN 0 u)) -
          inner ℝ (perp (T.xiN 0 u)) ((T.Dlt (0 + 1) u - T.Dlt 0 u) (perp (T.xiN 0 u)))) +
        (inner ℝ (T.xiN 0 u) (T.Dlt 0 u (T.xiN 0 u)) -
          inner ℝ (perp (T.xiN 0 u)) (T.Dlt 0 u (perp (T.xiN 0 u))))) /
      (‖T.xiN 0 u‖ ^ 2 * T.varpiS 0)) (Icc 0 (T.t 1)) := by
    have hnum : ContDiffOn ℝ ∞ (fun u ↦
        -((inner ℝ (T.xiN 0 u) ((T.Dlt (0 + 1) u - T.Dlt 0 u) (T.xiN 0 u)) -
            inner ℝ (perp (T.xiN 0 u)) ((T.Dlt (0 + 1) u - T.Dlt 0 u) (perp (T.xiN 0 u)))) +
          (inner ℝ (T.xiN 0 u) (T.Dlt 0 u (T.xiN 0 u)) -
            inner ℝ (perp (T.xiN 0 u)) (T.Dlt 0 u (perp (T.xiN 0 u)))))) (Icc 0 (T.t 1)) :=
      (((hx0.inner ℝ (hDd.clm_apply hx0)).sub (hp0.inner ℝ (hDd.clm_apply hp0))).add
        ((hx0.inner ℝ (hD0.clm_apply hx0)).sub (hp0.inner ℝ (hD0.clm_apply hp0)))).neg
    have := hnum.div ((hn0.pow 2).mul contDiffOn_const) hdenL
    exact this.congr fun u _ ↦ rfl
  have hL : ContDiffOn ℝ ∞ (T.realLam 0) (Icc 0 (T.slow 0 (T.t 1))) :=
    (hLlab.comp hofOn hmaps).congr fun s _ ↦ by unfold TowerData.realLam; rfl
  have hdenR : ∀ u ∈ Icc 0 (T.t 1), inner ℝ (perp (T.xiN (0 + 1) u)) (T.xiN 0 u) ^ 2 ≠
      0 := fun u hu ↦
    pow_ne_zero 2 (hlev0 u hu)
  have hRlab : ContDiffOn ℝ ∞ (fun u ↦
      ((-(inner ℝ (T.xiN (0 + 1) u) (T.Dlt (0 + 1) u (T.xiN 0 u))) -
            inner ℝ (T.Dlt 0 u (T.xiN (0 + 1) u)) (T.xiN 0 u)) *
          inner ℝ (perp (T.xiN (0 + 1) u)) (T.xiN 0 u) -
        inner ℝ (T.xiN (0 + 1) u) (T.xiN 0 u) *
          (inner ℝ (T.xiN (0 + 1) u) (T.Dlt (0 + 1) u (perp (T.xiN 0 u))) -
            inner ℝ (T.Dlt 0 u (perp (T.xiN (0 + 1) u))) (T.xiN 0 u))) /
      inner ℝ (perp (T.xiN (0 + 1) u)) (T.xiN 0 u) ^ 2) (Icc 0 (T.t 1)) := by
    have hnum : ContDiffOn ℝ ∞ (fun u ↦
        (-(inner ℝ (T.xiN (0 + 1) u) (T.Dlt (0 + 1) u (T.xiN 0 u))) -
              inner ℝ (T.Dlt 0 u (T.xiN (0 + 1) u)) (T.xiN 0 u)) *
            inner ℝ (perp (T.xiN (0 + 1) u)) (T.xiN 0 u) -
          inner ℝ (T.xiN (0 + 1) u) (T.xiN 0 u) *
            (inner ℝ (T.xiN (0 + 1) u) (T.Dlt (0 + 1) u (perp (T.xiN 0 u))) -
              inner ℝ (T.Dlt 0 u (perp (T.xiN (0 + 1) u))) (T.xiN 0 u))) (Icc 0 (T.t 1)) :=
      ((((hx1.inner ℝ (hD1.clm_apply hx0)).neg).sub ((hD0.clm_apply hx1).inner ℝ hx0)).mul
        (hp1.inner ℝ hx0)).sub
        ((hx1.inner ℝ hx0).mul ((hx1.inner ℝ (hD1.clm_apply hp0)).sub
          ((hD0.clm_apply hp1).inner ℝ hx0)))
    have := hnum.div ((hp1.inner ℝ hx0).pow 2) hdenR
    exact this.congr fun u _ ↦ rfl
  have hR : ContDiffOn ℝ ∞ (T.realRaw 0) (Icc 0 (T.slow 0 (T.t 1))) :=
    (hRlab.comp hofOn hmaps).congr fun s _ ↦ by unfold TowerData.realRaw; rfl
  have hEta : ContDiffOn ℝ ∞ (T.realEta 0) (Icc 0 (T.slow 0 (T.t 1))) := by
    have :=
      ((((contDiffOn_const (c := T.psi0 (0 + 1))).mul hR).div_const (T.varpiS 0)).sub hΩJ).sub
          (hL.mul hCJ)
    exact this.congr fun s _ ↦ by unfold TowerData.realEta; rfl
  have hZ0 : ContDiffOn ℝ ∞ (fun s ↦ T.zOf 0 s 0) (Icc 0 (T.slow 0 (T.t 1))) :=
    hCJ.congr fun s _ ↦ by simp only [TowerData.zOf, Matrix.cons_val_zero]
  have hZ1 : ContDiffOn ℝ ∞ (fun s ↦ T.zOf 0 s 1) (Icc 0 (T.slow 0 (T.t 1))) :=
    hΩJ.congr fun s _ ↦ by simp only [TowerData.zOf, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact ⟨hSpos, hE1, hE2, hE3, hL, hEta, hZ0, hZ1⟩

end SolutionConstruction
end BoussinesqBlowup
