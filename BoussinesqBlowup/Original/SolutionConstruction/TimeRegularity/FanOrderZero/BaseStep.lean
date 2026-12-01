/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds

/-!
# The slow step on the base stage

On the base stage the dressing errors and the lever coordinates have bounded slow derivatives at
every order (`fan_step_slow_base`). The proof reads the smoothness and nonvanishing facts of the
base stage from the order-zero facts and the base kinematics, so that the slow slots of the base
layer and the reduced coordinates of the base stage are smooth in slow time
(`fan_step_slow_base_aux_slots_of`).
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

/-- The smoothness and nonvanishing facts of the base stage used by the slow step. -/
private theorem fan_step_slow_base_aux_atoms (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ContDiffOn ℝ ∞ (T.xiN 0) (Icc 0 (T.t 1)) ∧ ContDiffOn ℝ ∞ (T.xiN 1) (Icc 0 (T.t 1)) ∧
    ContDiffOn ℝ ∞ (T.Dlt 0) (Icc 0 (T.t 1)) ∧ ContDiffOn ℝ ∞ (T.Dlt 1) (Icc 0 (T.t 1)) ∧
    ContDiffOn ℝ ∞ (T.Glt 1) (Icc 0 (T.t 1)) ∧ ContDiffOn ℝ ∞ (T.Omega 0) (Icc 0 (T.t 1)) ∧
    (∀ u ∈ Icc 0 (T.t 1), T.xiN 0 u ≠ 0 ∧ T.xiN 1 u ≠ 0 ∧
      0 < inner ℝ (perp (T.xiN 1 u)) (T.xiN 0 u)) ∧
    0 < T.Aflat4 1 ∧ 0 < T.t 1 := by
  have hSR := (hT.state 1 le_rfl).1
  have ht0 : T.t 0 = 0 := hSR.t_zero
  have ht01 : T.t 0 < T.t 1 := hSR.t_mono (by simp) (by simp) (by norm_num)
  have ht1 : 0 < T.t 1 := by rw [ht0] at ht01; exact ht01
  have hI : T.t 1 ∈ T.I 1 := ⟨le_rfl, by
    have h := (hT.state 2 (by norm_num)).1.t_mono
    exact (h.le_iff_le (by simp) (by simp)).2 (by norm_num)⟩
  have htIn1 : T.tIn 1 = 0 := by rw [show T.tIn 1 = T.t 0 from rfl, ht0]
  have htIn0 : T.tIn 0 = 0 := by rw [show T.tIn 0 = T.t 0 from rfl, ht0]
  obtain ⟨hD1, hG1⟩ := bg_coeff_smooth NStar Cg hNuni T hT 1 1 le_rfl _ hI
  obtain ⟨hD0, -⟩ := bg_coeff_smooth NStar Cg hNuni T hT 0 1 (by norm_num) _ hI
  obtain ⟨R1, hK1, hwf1⟩ := fan_order0_aux_kin NStar Cg T hT 1 1 le_rfl le_rfl _ hI
  obtain ⟨hx1, hDlt1, hne1⟩ := fan_order0_aux_xiN_smooth T 1 le_rfl _ R1 hK1 hwf1 hD1
  rw [htIn1] at hx1 hDlt1 hne1 hG1
  rw [htIn0] at hD0
  have hDlt0 : ContDiffOn ℝ ∞ (T.Dlt 0) (Icc 0 (T.t 1)) := hD0.congr fun u hu ↦ by
    simp only [TowerData.Dlt, Background.D, TowerData.bg, min_self, min_eq_left hu.2]
  have hGlt1 : ContDiffOn ℝ ∞ (T.Glt 1) (Icc 0 (T.t 1)) := hG1.congr fun u hu ↦ by
    simp only [TowerData.Glt, Background.G, TowerData.bg, min_self, min_eq_left hu.2]
  obtain ⟨_, hrun1⟩ := hT.run 1 le_rfl
  have hψ : ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t 1)) := hrun1.smooth.mono (Icc_subset_Icc_right hI.2)
  have hx0 : ContDiffOn ℝ ∞ (T.xiN 0) (Icc 0 (T.t 1)) := by
    have heq : T.xiN 0 = fun u ↦ frameE2 (T.ψ u) := by funext u; simp [TowerData.xiN]
    have hfr : ContDiff ℝ ∞ (fun θ : ℝ ↦ frameE2 θ) := by
      unfold frameE2
      exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
    rw [heq]; exact hfr.comp_contDiffOn hψ
  have hΩ : ContDiffOn ℝ ∞ (T.Omega 0) (Icc 0 (T.t 1)) := by
    have hfun : T.Omega 0 = T.Om0 := by funext s; simp [TowerData.Omega]
    rw [hfun]; exact base_time_rows_aux_Om0_smooth T _ ht1 hψ
  have hne0 : ∀ u, T.xiN 0 u ≠ 0 := by
    intro u h; have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).1
    rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hlev : ∀ u ∈ Icc 0 (T.t 1), 0 < inner ℝ (perp (T.xiN 1 u)) (T.xiN 0 u) := fun u hu ↦
    (hT.drive 0 u ⟨by rw [ht0]; exact hu.1, hu.2⟩).2.2.2.1
  have hAf4 : 0 < T.Aflat4 1 := by
    obtain ⟨-, -, ⟨R, -, -, K, _, hG, -⟩, -⟩ := hT.older 1 le_rfl (T.t 1) hI 1 le_rfl le_rfl
    have hAf : (T.bg 1 (T.t 1)).Aflat = T.Aflat4 1 := by
      simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
          Tower.TowerData.bg,
        min_self, min_eq_left (show T.tIn 1 ≤ T.t 1 by rw [htIn1]; exact ht1.le)]
    rw [← hAf]; linarith [hG.Aflat.1]
  exact ⟨hx0, hx1, hDlt0, hDlt1, hGlt1, hΩ, fun u hu ↦ ⟨hne0 u, hne1 u hu, hlev u hu⟩, hAf4, ht1⟩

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

/-- The base stage's reduced coordinates are smooth in slow time. -/
private theorem fan_step_slow_base_aux_slots (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    0 < T.slow 0 (T.t 1) ∧
    ContDiffOn ℝ ∞ (T.realEps1 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (T.realEps2 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (T.realEps3 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (T.realLam 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (T.realEta 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (fun s ↦ T.zOf 0 s 0) (Icc 0 (T.slow 0 (T.t 1))) ∧
    ContDiffOn ℝ ∞ (fun s ↦ T.zOf 0 s 1) (Icc 0 (T.slow 0 (T.t 1))) :=
  fan_step_slow_base_aux_slots_of T (fanOrder0Facts_of_spec NStar Cg T hT)
    (fan_step_slow_base_aux_atoms NStar Cg hNuni T hT)

/-- The slow step on the base stage: bounded slow derivatives of the dressing errors and the lever
coordinates at every order. -/
theorem fan_step_slow_base (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (a : ℕ) :
    (∃ C : ℝ, ∀ s ∈ Icc 0 (T.slow 0 (T.t 1)),
      |iteratedDerivWithin (a + 1) (T.realEps1 0) (Icc 0 (T.slow 0 (T.t 1))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.realEps2 0) (Icc 0 (T.slow 0 (T.t 1))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.realEps3 0) (Icc 0 (T.slow 0 (T.t 1))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.realLam 0) (Icc 0 (T.slow 0 (T.t 1))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.realEta 0) (Icc 0 (T.slow 0 (T.t 1))) s| ≤ C) ∧
    (∃ C : ℝ, ∀ s ∈ Icc 0 (T.slow 0 (T.t 1)), ∀ j : Fin 4, (j = 0 ∨ j = 1) →
      |iteratedDerivWithin (a + 2) (fun s' ↦ T.zOf 0 s' j) (Icc 0 (T.slow 0 (T.t 1))) s| ≤ C) := by
  obtain ⟨hSpos, hE1, hE2, hE3, hL, hEta, hZ0, hZ1⟩ :=
    fan_step_slow_base_aux_slots NStar Cg hNuni T hT
  obtain ⟨C1, hC1⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hE1 (a + 1)
  obtain ⟨C2, hC2⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hE2 (a + 1)
  obtain ⟨C3, hC3⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hE3 (a + 1)
  obtain ⟨C4, hC4⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hL (a + 1)
  obtain ⟨C5, hC5⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hEta (a + 1)
  obtain ⟨D0, hD0⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hZ0 (a + 2)
  obtain ⟨D1, hD1⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hZ1 (a + 2)
  set C : ℝ := max (max (max (max C1 C2) C3) C4) C5
  have h1 : C1 ≤ C :=
    (le_max_left C1 C2).trans
        ((le_max_left _ C3).trans ((le_max_left _ C4).trans (le_max_left _ C5)))
  have h2 : C2 ≤ C :=
    (le_max_right C1 C2).trans
        ((le_max_left _ C3).trans ((le_max_left _ C4).trans (le_max_left _ C5)))
  have h3 : C3 ≤ C := (le_max_right _ C3).trans ((le_max_left _ C4).trans (le_max_left _ C5))
  have h4 : C4 ≤ C := (le_max_right _ C4).trans (le_max_left _ C5)
  have h5 : C5 ≤ C := le_max_right _ C5
  refine ⟨⟨C, fun s hs ↦ ⟨(hC1 s hs).trans h1, (hC2 s hs).trans h2, (hC3 s hs).trans h3,
      (hC4 s hs).trans h4,
    (hC5 s hs).trans h5⟩⟩, ⟨max D0 D1, fun s hs j hj ↦ ?_⟩⟩
  rcases hj with rfl | rfl
  · exact (hD0 s hs).trans (le_max_left _ _)
  · exact (hD1 s hs).trans (le_max_right _ _)

end SolutionConstruction
end BoussinesqBlowup
