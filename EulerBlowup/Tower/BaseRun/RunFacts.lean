/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import EulerBlowup.Layer.Stage.LayerForce
import EulerBlowup.Layer.Stage.NodeLip
import EulerBlowup.StageStep.NextStage.ChainClosed
import EulerBlowup.StageStep.NextStage.NodeBackgrounds

public import EulerBlowup.Tower.BaseRun.RunFacts.SlotBox

/-!
# The site jets and the cell conditions of a base run

The site jets of the base layer are uniform: the constant `baseLayerSiteJetsConst` bounds the jets
up to order `M` at the centre of the base swirl, vorticity and velocity (`baseLayerSiteJets_ring`),
and `steerSiteJetsConst` those of the steering flow. Three cell conditions bound the velocity
gradient, the background jets and the layer velocity at node one (`base_exists_cell_Dlt`,
`base_exists_cell_bgjets1`, `base_exists_cell_vlip1`). The base prefix `IsBasePrefixRing`, the run
facts `BaseRunFactsPre` and `BaseRunFactsAt`, the slot box and the stage sizes are in
`EulerBlowup.Tower.BaseRun.RunFacts.SlotBox`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- The jet of order `j ≤ M` at 0 of a function is at most `2^M` times its `C^j` norm. -/
private theorem baseLayerSiteJets_ring_s_pot_0_aux_jet (j M : ℕ) (hj : j ≤ M) (f : R2 → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (hfin : Analysis.cnorm j f ≠ ⊤) (B : ℝ) (hB : Analysis.cn j f ≤ B) : ‖iteratedFDeriv ℝ j f 0‖ ≤
      2 ^ M * B := by
  have hb : Analysis.cnorm j f ≤ ENNReal.ofReal (Analysis.cn j f) := (ENNReal.ofReal_toReal hfin).ge
  have h := chainR_pde_layer_aux_stJ_s_for_2_aux_bridge j f hf _ (Analysis.cn_nonneg _ _) hb 0
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hj
  exact h.trans (mul_le_mul h2 hB (Analysis.cn_nonneg _ _) (by positivity))

/-- Uniform jet bounds for the base layer velocity at the centre: one constant bounds its
derivatives up to order `M` for every centre within `ℓ₀/4`, unit `ξ` and `|Ω₀| ≤ 3.3 √10⁵`. -/
private theorem baseLayerSiteJets_ring_s_pot_0_aux_vel (g : RingGeom) (Pr : Profiles)
    (b : RingBaseParams g)
    (N0 : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (xc ξ : R2) (c Om0 : ℝ), ‖xc‖ ≤ b.ell0 / 4 → ‖ξ‖ = 1 →
    |Om0| ≤ 33 / 10 * Real.sqrt 1e5 → ∀ j ≤ M,
      (∀ i : Fin 2, ContDiff ℝ j (fun x : R2 ↦
        vOfPsi g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
          Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x) i)) ∧
      ∀ i : Fin 2, ‖iteratedFDeriv ℝ j (fun x : R2 ↦
        vOfPsi g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
          Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x) i) 0‖ ≤ C := by
  obtain ⟨Φ, hΦs, hΦc, hΦ⟩ := ReducedSystem.exists_smooth_inv_rad g
  obtain ⟨hFs, hFc, hFz⟩ := baseLayerSiteJets_ring_s_pot_0_aux_F Pr b
  have hr := g.r₀_pos
  have hℓ := b.ell0_pos
  have hℓr : b.ell0 < 3 / 4 * g.r₀ := by linarith [b.ell0_le, g.R₀_le]
  set cnΦ : ℝ := Analysis.cn (M + 2) Φ
  set cnF : ℝ := Analysis.cn (M + 2) (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) with hcnF
  set Kmax : ℝ := 33 / 10 * Real.sqrt 1e5 / N0 ^ 2 * g.r₀ with hKmax
  set AΨ : ℝ := Kmax * (2 ^ (M + 2) * (2 * max 1 |N0| ^ (M + 2)) * cnF) with hAΨ
  have hcnΦ0 : 0 ≤ cnΦ := Analysis.cn_nonneg _ _
  have hcnF0 : 0 ≤ cnF := Analysis.cn_nonneg _ _
  have hAΨ0 : 0 ≤ AΨ := by positivity
  have hle2 : ∀ {h : R2 → ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ ((M + 2 : ℕ) : ℕ∞) h :=
    fun hh ↦ hh.of_le (by exact_mod_cast le_top)
  have hΦfin : Analysis.cnorm (M + 2) Φ ≠ ⊤ := (Analysis.cnorm_lt_top (hle2 hΦs) hΦc).ne
  refine ⟨2 ^ M * (2 ^ (M + 2) * cnΦ * AΨ), by positivity, fun xc ξ c Om0 hxc hξ hOm j hj ↦ ?_⟩
  set K : ℝ := Om0 / N0 ^ 2 * g.r₀ with hK
  have hKle : |K| ≤ Kmax := by
    rw [hK, hKmax, abs_mul, abs_div, abs_of_pos hr, abs_of_nonneg (sq_nonneg N0)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hOm (sq_nonneg N0)) hr.le
  obtain ⟨hΨs, hΨc, hΨfin, hΨle, -, hz1, -⟩ :=
    baseLayerSiteJets_ring_s_pot_0_aux_Psi Pr b M K N0 c xc ξ hξ
  set Ψa : R2 → ℝ := fun x ↦
      K * (Real.cos (N0 * (inner ℝ ξ x + c)) * Pr.f (b.ell0⁻¹ • (xc + x))) with hΨa
  have hΨA : Analysis.cn (M + 2) Ψa ≤ AΨ := hΨle.trans (by
    rw [hAΨ]; exact mul_le_mul_of_nonneg_right hKle (by positivity))
  have hΨeq : (fun z : R2 ↦ Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (xc + z - xc) + c)) *
      Pr.f (b.ell0⁻¹ • (xc + z))) = Ψa := by
    cas
  have hD := fun k : Fin 2 ↦ chainR_pde_layer_aux_stJ_s_for_2_aux_cn_pd k Ψa j hΨs hΨc
  have hDA : ∀ k : Fin 2, Analysis.cn j (∂[k] Ψa) ≤ AΨ := fun k ↦
    ((hD k).2.2.2.trans (Analysis.cn_mono (by omega) hΨfin)).trans hΨA
  obtain ⟨hΦa_fin, hΦa_le⟩ :=
    chainR_pde_layer_aux_stJ_s_for_2_aux_cn_shift xc Φ j (hΦs.of_le (by exact_mod_cast le_top)) hΦc
  have hΦaA : Analysis.cn j (fun x ↦ Φ (xc + x)) ≤ cnΦ :=
    hΦa_le.trans (Analysis.cn_mono (by omega) hΦfin)
  have hΦa_s : ContDiff ℝ ∞ (fun x ↦ Φ (xc + x)) := hΦs.comp (contDiff_const.add contDiff_id)
  have hP := fun k : Fin 2 ↦
      baseLayerSiteJets_ring_s_pot_0_aux_mul j _ _ hΦa_s (hD k).1 hΦa_fin (hD k).2.1
      _ _ hΦaA (hDA k)
  have hrepr : ∀ i : Fin 2, ∃ (s : ℝ) (k : Fin 2), |s| = 1 ∧
      (fun x : R2 ↦ vOfPsi g (fun y ↦
        Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) *
        Pr.f (b.ell0⁻¹ • y)) (xc + x) i) = fun x ↦ s * (Φ (xc + x) * ∂[k] Ψa x) := by
    have hpdk : ∀ (k : Fin 2) (x : R2),
        pd k (fun y ↦ Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) *
        Pr.f (b.ell0⁻¹ • y)) (xc + x) = ∂[k] Ψa x := by
      intro k x; rw [baseLayerSiteJets_ring_s_pot_0_aux_pd_shift, hΨeq]
    have hcase : ∀ (k : Fin 2) (x : R2), -((Ring3D.rr g.r₀ (xc + x))⁻¹) * ∂[k] Ψa x =
        -(Φ (xc + x) * ∂[k] Ψa x) := by
      intro k x
      by_cases hx : ‖xc + x‖ ≤ 3 / 4 * g.r₀
      · rw [hΦ _ hx]; change -(g.r₀ + (xc + x) 1)⁻¹ * _ = _; rw [neg_mul]
      · have hx' : b.ell0 < ‖xc + x‖ := by push Not at hx; linarith
        rw [hz1 k x hx', mul_zero, mul_zero, neg_zero]
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · refine ⟨1, 1, abs_one, funext fun x ↦ ?_⟩
      change (-((Ring3D.rr g.r₀ (xc + x))⁻¹) • perpGrad _ (xc + x)) 0 = _
      rw [PiLp.smul_apply, smul_eq_mul, (perpGrad_apply _ _).1,
          hpdk, mul_neg, hcase]; ring
    · refine ⟨-1, 0, by simp, funext fun x ↦ ?_⟩
      change (-((Ring3D.rr g.r₀ (xc + x))⁻¹) • perpGrad _ (xc + x)) 1 = _
      rw [PiLp.smul_apply, smul_eq_mul, (perpGrad_apply _ _).2, hpdk, hcase]; ring
  have hmain : ∀ i : Fin 2,
      ContDiff ℝ j (fun x : R2 ↦
        vOfPsi g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) *
        Pr.f (b.ell0⁻¹ • y)) (xc + x) i) ∧
      ‖iteratedFDeriv ℝ j (fun x : R2 ↦
        vOfPsi g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) *
        Pr.f (b.ell0⁻¹ • y)) (xc + x) i) 0‖ ≤ 2 ^ M * (2 ^ (M + 2) * cnΦ * AΨ) := by
    intro i
    obtain ⟨s, k, hs1, hfun⟩ := hrepr i
    obtain ⟨hQs, _, hQfin, hQle⟩ :=
      baseLayerSiteJets_ring_s_pot_0_aux_smul j s _ (hP k).1 (hP k).2.1 _ (hP k).2.2.2
    rw [hfun]
    refine ⟨hQs.of_le (by exact_mod_cast le_top),
        (baseLayerSiteJets_ring_s_pot_0_aux_jet j M hj _ hQs hQfin _ hQle).trans ?_⟩
    rw [hs1, one_mul]
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ (M + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 2 ^ j * cnΦ * AΨ ≤ 2 ^ (M + 2) * cnΦ * AΨ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hcnΦ0) hAΨ0
    exact mul_le_mul_of_nonneg_left this (by positivity)
  exact ⟨fun i ↦ (hmain i).1, fun i ↦ (hmain i).2⟩

/-- Uniform jet bounds for the base layer vorticity at the centre, in the same range of
parameters. -/
private theorem baseLayerSiteJets_ring_s_pot_0_aux_omega (g : RingGeom) (Pr : Profiles)
    (b : RingBaseParams g) (N0 : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (xc ξ : R2) (c Om0 : ℝ), ‖xc‖ ≤ b.ell0 / 4 → ‖ξ‖ = 1 →
    |Om0| ≤ 33 / 10 * Real.sqrt 1e5 → ∀ j ≤ M,
      ContDiff ℝ j (fun x : R2 ↦ -(g.rad (xc + x))⁻¹ *
        opL g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
          Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x)) ∧
      ‖iteratedFDeriv ℝ j (fun x : R2 ↦ -(g.rad (xc + x))⁻¹ *
        opL g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
          Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x)) 0‖ ≤ C := by
  obtain ⟨Φ, hΦs, hΦc, hΦ⟩ := ReducedSystem.exists_smooth_inv_rad g
  obtain ⟨hFs, hFc, hFz⟩ := baseLayerSiteJets_ring_s_pot_0_aux_F Pr b
  have hr := g.r₀_pos
  have hℓ := b.ell0_pos
  have hℓr : b.ell0 < 3 / 4 * g.r₀ := by linarith [b.ell0_le, g.R₀_le]
  set cnΦ : ℝ := Analysis.cn (M + 2) Φ
  set cnF : ℝ := Analysis.cn (M + 2) (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) with hcnF
  set Kmax : ℝ := 33 / 10 * Real.sqrt 1e5 / N0 ^ 2 * g.r₀ with hKmax
  set AΨ : ℝ := Kmax * (2 ^ (M + 2) * (2 * max 1 |N0| ^ (M + 2)) * cnF) with hAΨ
  set BI : ℝ := AΨ + 1 * (2 ^ (M + 2) * cnΦ * AΨ) + AΨ with hBI
  have hcnΦ0 : 0 ≤ cnΦ := Analysis.cn_nonneg _ _
  have hcnF0 : 0 ≤ cnF := Analysis.cn_nonneg _ _
  have hAΨ0 : 0 ≤ AΨ := by positivity
  have hBI0 : 0 ≤ BI := by positivity
  have hle2 : ∀ {h : R2 → ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ ((M + 2 : ℕ) : ℕ∞) h :=
    fun hh ↦ hh.of_le (by exact_mod_cast le_top)
  have hΦfin : Analysis.cnorm (M + 2) Φ ≠ ⊤ := (Analysis.cnorm_lt_top (hle2 hΦs) hΦc).ne
  refine ⟨2 ^ M * (1 * (2 ^ (M + 2) * cnΦ * BI)), by positivity,
      fun xc ξ c Om0 hxc hξ hOm j hj ↦ ?_⟩
  set K : ℝ := Om0 / N0 ^ 2 * g.r₀ with hK
  have hKle : |K| ≤ Kmax := by
    rw [hK, hKmax, abs_mul, abs_div, abs_of_pos hr, abs_of_nonneg (sq_nonneg N0)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hOm (sq_nonneg N0)) hr.le
  obtain ⟨hΨs, hΨc, hΨfin, hΨle, -, hz1, hz2⟩ :=
    baseLayerSiteJets_ring_s_pot_0_aux_Psi Pr b M K N0 c xc ξ hξ
  set Ψa : R2 → ℝ := fun x ↦
      K * (Real.cos (N0 * (inner ℝ ξ x + c)) * Pr.f (b.ell0⁻¹ • (xc + x))) with hΨa
  have hΨA : Analysis.cn (M + 2) Ψa ≤ AΨ := hΨle.trans (by
    rw [hAΨ]; exact mul_le_mul_of_nonneg_right hKle (by positivity))
  have hΨeq : (fun z : R2 ↦ Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (xc + z - xc) + c)) *
      Pr.f (b.ell0⁻¹ • (xc + z))) = Ψa := by
    cas
  have hD := fun k : Fin 2 ↦ chainR_pde_layer_aux_stJ_s_for_2_aux_cn_pd k Ψa j hΨs hΨc
  have hD' := fun k : Fin 2 ↦ chainR_pde_layer_aux_stJ_s_for_2_aux_cn_pd k Ψa (j + 1) hΨs hΨc
  have hDA : ∀ k : Fin 2, Analysis.cn j (∂[k] Ψa) ≤ AΨ := fun k ↦
    ((hD k).2.2.2.trans (Analysis.cn_mono (by omega) hΨfin)).trans hΨA
  have hD2 := fun k : Fin 2 ↦
      chainR_pde_layer_aux_stJ_s_for_2_aux_cn_pd k (∂[k] Ψa) j (hD k).1 (hD k).2.1
  have hD2A : ∀ k : Fin 2, Analysis.cn j (∂[k] (∂[k] Ψa)) ≤ AΨ := fun k ↦
    ((hD2 k).2.2.2.trans ((hD' k).2.2.2.trans (Analysis.cn_mono (by omega) hΨfin))).trans hΨA
  obtain ⟨hΦa_fin, hΦa_le⟩ :=
    chainR_pde_layer_aux_stJ_s_for_2_aux_cn_shift xc Φ j (hΦs.of_le (by exact_mod_cast le_top)) hΦc
  have hΦaA : Analysis.cn j (fun x ↦ Φ (xc + x)) ≤ cnΦ :=
    hΦa_le.trans (Analysis.cn_mono (by omega) hΦfin)
  have hΦa_s : ContDiff ℝ ∞ (fun x ↦ Φ (xc + x)) := hΦs.comp (contDiff_const.add contDiff_id)
  obtain ⟨hP1s, hP1c, -, hP1le⟩ :=
    baseLayerSiteJets_ring_s_pot_0_aux_mul j _ _ hΦa_s (hD 1).1 hΦa_fin (hD 1).2.1 _ _ hΦaA (hDA 1)
  obtain ⟨hQ1s, hQ1c, -, hQ1le⟩ :=
    baseLayerSiteJets_ring_s_pot_0_aux_smul j (-1) _ hP1s hP1c _ hP1le
  obtain ⟨hS1s, hS1c, -, hS1le⟩ :=
    baseLayerSiteJets_ring_s_pot_0_aux_add j _ _ (hD2 1).1 hQ1s (hD2 1).2.1 hQ1c _ _ (hD2A 1) hQ1le
  obtain ⟨hIs, hIc, -, hIle⟩ :=
    baseLayerSiteJets_ring_s_pot_0_aux_add j _ _ hS1s (hD2 0).1 hS1c (hD2 0).2.1 _ _ hS1le (hD2A 0)
  have hIle' : Analysis.cn j (fun x ↦ ∂[1] (∂[1] Ψa) x +
      -1 * (Φ (xc + x) * ∂[1] Ψa x) + ∂[0] (∂[0] Ψa) x) ≤ BI := by
    refine hIle.trans ?_
    rw [hBI, abs_neg, abs_one]
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ (M + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 2 ^ j * cnΦ * AΨ ≤ 2 ^ (M + 2) * cnΦ * AΨ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hcnΦ0) hAΨ0
    linarith
  obtain ⟨hRs, hRc, _, hRle⟩ :=
    baseLayerSiteJets_ring_s_pot_0_aux_mul j _ _ hΦa_s hIs hΦa_fin hIc _ _ hΦaA hIle'
  obtain ⟨hWs, _, hWfin, hWle⟩ := baseLayerSiteJets_ring_s_pot_0_aux_smul j (-1) _ hRs hRc _ hRle
  have hpdk : ∀ (k : Fin 2) (x : R2),
      pd k (fun y ↦ Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) *
      Pr.f (b.ell0⁻¹ • y)) (xc + x) = ∂[k] Ψa x := by
    intro k x; rw [baseLayerSiteJets_ring_s_pot_0_aux_pd_shift, hΨeq]
  have hpdk' : ∀ k : Fin 2,
      (fun z ↦ pd k (fun y ↦ Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) *
      Pr.f (b.ell0⁻¹ • y)) (xc + z)) = ∂[k] Ψa := fun k ↦ funext (hpdk k)
  have hpdkk : ∀ (k : Fin 2) (x : R2),
      pd k (pd k (fun y ↦ Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) *
      Pr.f (b.ell0⁻¹ • y))) (xc + x) = ∂[k] (∂[k] Ψa) x := by
    intro k x; rw [baseLayerSiteJets_ring_s_pot_0_aux_pd_shift, hpdk' k]
  have hfun : (fun x : R2 ↦ -(g.rad (xc + x))⁻¹ *
        opL g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
          Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x)) =
      fun x ↦ -1 * (Φ (xc + x) * (∂[1] (∂[1] Ψa) x +
        -1 * (Φ (xc + x) * ∂[1] Ψa x) + ∂[0] (∂[0] Ψa) x)) := by
    funext x
    change -(Ring3D.rr g.r₀ (xc + x))⁻¹ *
        (pd 1 (pd 1 _) (xc + x) - (Ring3D.rr g.r₀ (xc + x))⁻¹ * pd 1 _ (xc + x) +
      pd 0 (pd 0 _) (xc + x)) = _
    rw [hpdkk, hpdkk, hpdk]
    by_cases hx : ‖xc + x‖ ≤ 3 / 4 * g.r₀
    · rw [hΦ _ hx]; simp only [Ring3D.rr]; ring
    · have hx' : b.ell0 < ‖xc + x‖ := by push Not at hx; linarith
      rw [hz1 1 x hx', hz2 1 1 x hx', hz2 0 0 x hx']; ring
  rw [hfun]
  refine ⟨hWs.of_le (by exact_mod_cast le_top),
      (baseLayerSiteJets_ring_s_pot_0_aux_jet j M hj _ hWs hWfin _ hWle).trans ?_⟩
  rw [abs_neg, abs_one]
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ (M + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have : 1 * (2 ^ j * cnΦ * BI) ≤ 1 * (2 ^ (M + 2) * cnΦ * BI) := by
    rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 hcnΦ0) hBI0
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- A smooth function of `(q, x)` has jets at `x = 0` bounded uniformly for `q` in a compact set. -/
private theorem baseLayerSiteJets_ring_s_for_3_aux_sliceBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (f : E × R2 → ℝ) (hf : ContDiff ℝ ∞ f) (K : Set E) (hK : IsCompact K) (j : ℕ) :
    ∃ C : ℝ, ∀ q ∈ K, ‖iteratedFDeriv ℝ j (fun x : R2 ↦ f (q, x)) 0‖ ≤ C := by
  have hcont : Continuous (iteratedFDeriv ℝ j f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hK' : IsCompact ((fun q : E ↦ ((q, (0 : R2)) : E × R2)) '' K) :=
    hK.image (continuous_id.prodMk continuous_const)
  obtain ⟨C0, hC0⟩ := hK'.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C0 0 * ∏ _i : Fin j, ‖ContinuousLinearMap.inr ℝ E R2‖, fun q hq ↦ ?_⟩
  have hshift : ContDiff ℝ ∞ (fun w : E × R2 ↦ f (((q, (0 : R2)) : E × R2) + w)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have hfun : (fun x : R2 ↦ f (q, x)) = (fun w : E × R2 ↦ f (((q, (0 : R2)) : E × R2) + w)) ∘
      (ContinuousLinearMap.inr ℝ E R2) := by
    funext x; simp
  rw [hfun, (ContinuousLinearMap.inr ℝ E R2).iteratedFDeriv_comp_right hshift 0
      (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  rw [iteratedFDeriv_comp_add_left]
  have h0 : ((q, (0 : R2)) : E × R2) + (ContinuousLinearMap.inr ℝ E R2) 0 = (q, 0) := by simp
  rw [h0]
  exact (hC0 _ ⟨q, hq, rfl⟩).trans (le_max_left _ _)

/-- Any phase shift `c` can be replaced by one in `[0, 2π/|N₀|]` without changing `sin` and `cos` of
`N₀(a + c)`. -/
private theorem baseLayerSiteJets_ring_s_for_3_aux_period (N0 : ℝ) (c : ℝ) :
    ∃ c' : ℝ, c' ∈ Icc 0 (2 * π / |N0|) ∧ ∀ a : ℝ,
      Real.sin (N0 * (a + c)) = Real.sin (N0 * (a + c')) ∧ Real.cos (N0 * (a + c)) =
        Real.cos (N0 * (a + c')) := by
  rcases eq_or_ne N0 0 with h0 | hN0
  · refine ⟨0, ⟨le_rfl, by rw [h0, abs_zero, div_zero]⟩, fun a ↦ ?_⟩
    simp [h0]
  have hA : 0 < |N0| := abs_pos.2 hN0
  have hT : 0 < 2 * π / |N0| := div_pos Real.two_pi_pos hA
  refine ⟨toIcoMod hT 0 c, ?_, fun a ↦ ?_⟩
  · have hmem := toIcoMod_mem_Ico hT 0 c
    rw [zero_add] at hmem
    exact ⟨hmem.1, hmem.2.le⟩
  · have hdecomp : toIcoMod hT 0 c + (toIcoDiv hT 0 c : ℝ) * (2 * π / |N0|) = c := by norm_num
    rcases lt_or_gt_of_ne hN0 with hneg | hpos
    · have habs : |N0| = -N0 := abs_of_neg hneg
      have hq : N0 * (2 * π / |N0|) = -(2 * π) := by rw [habs]; field_simp
      have harg : N0 * (a + c) = N0 * (a + toIcoMod hT 0 c) +
          ((-toIcoDiv hT 0 c : ℤ) : ℝ) * (2 * π) := by
        grind
      rw [harg, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      exact ⟨rfl, rfl⟩
    · have habs : |N0| = N0 := abs_of_pos hpos
      have harg : N0 * (a + c) = N0 * (a + toIcoMod hT 0 c) + (toIcoDiv hT 0 c : ℝ) * (2 * π) := by
        grind
      rw [harg, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      exact ⟨rfl, rfl⟩

/-- Uniform jet bounds for the base layer swirl at the centre. -/
private theorem baseLayerSiteJets_ring_s_for_3_aux_theta (g : RingGeom) (Pr : Profiles)
    (b : RingBaseParams g) (N0 A0 : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (xc ξ : R2) (c : ℝ), ‖xc‖ ≤ b.ell0 / 4 → ‖ξ‖ = 1 → ∀ j ≤ M,
      ContDiff ℝ j (fun x : R2 ↦
        -(A0 / N0) * Real.sin (N0 * (inner ℝ ξ x + c)) * Pr.f (b.ell0⁻¹ • (xc + x))) ∧
      ‖iteratedFDeriv ℝ j (fun x : R2 ↦
        -(A0 / N0) * Real.sin (N0 * (inner ℝ ξ x + c)) * Pr.f (b.ell0⁻¹ • (xc + x))) 0‖ ≤ C := by
  obtain ⟨F, hF⟩ : ∃ F : (R2 × (R2 × ℝ)) × R2 → ℝ, F = fun z ↦
      -(A0 / N0) * Real.sin (N0 * (inner ℝ z.1.2.1 z.2 + z.1.2.2)) *
        Pr.f (b.ell0⁻¹ • (z.1.1 + z.2)) := ⟨_, rfl⟩
  have hfs : ContDiff ℝ ∞ Pr.f := Pr.hf.smooth.smooth
  have hxc : ContDiff ℝ ∞ (fun z : (R2 × (R2 × ℝ)) × R2 ↦ z.1.1) := contDiff_fst.comp contDiff_fst
  have hξ : ContDiff ℝ ∞ (fun z : (R2 × (R2 × ℝ)) × R2 ↦ z.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hc : ContDiff ℝ ∞ (fun z : (R2 × (R2 × ℝ)) × R2 ↦ z.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hx : ContDiff ℝ ∞ (fun z : (R2 × (R2 × ℝ)) × R2 ↦ z.2) := contDiff_snd
  have hFsm : ContDiff ℝ ∞ F := by
    rw [hF]
    exact (contDiff_const.mul
        (Real.contDiff_sin.comp (contDiff_const.mul ((hξ.inner ℝ hx).add hc)))).mul
      (hfs.comp ((hxc.add hx).const_smul _))
  obtain ⟨K, hK⟩ : ∃ K : Set (R2 × (R2 × ℝ)),
      K = Metric.closedBall 0 (b.ell0 / 4) ×ˢ (Metric.sphere 0 1 ×ˢ Icc 0 (2 * π / |N0|)) :=
        ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]; exact (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod isCompact_Icc)
  have hb : ∀ j : ℕ, ∃ C : ℝ, ∀ q ∈ K, ‖iteratedFDeriv ℝ j (fun x : R2 ↦ F (q, x)) 0‖ ≤ C := fun j ↦
    baseLayerSiteJets_ring_s_for_3_aux_sliceBound F hFsm K hKc j
  choose Cj hCj using hb
  refine ⟨∑ j ∈ Finset.range (M + 1), |Cj j|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  intro xc ξ c hxc1 hξ1 j hj
  obtain ⟨c', hc'mem, hc'eq⟩ := baseLayerSiteJets_ring_s_for_3_aux_period N0 c
  have hfun : (fun x : R2 ↦
      -(A0 / N0) * Real.sin (N0 * (inner ℝ ξ x + c)) * Pr.f (b.ell0⁻¹ • (xc + x))) =
      fun x : R2 ↦ F (((xc, (ξ, c')) : R2 × (R2 × ℝ)), x) := by grind
  rw [hfun]
  have hq : ((xc, (ξ, c')) : R2 × (R2 × ℝ)) ∈ K := by
    rw [hK]; exact ⟨mem_closedBall_zero_iff.2 hxc1, mem_sphere_zero_iff_norm.2 hξ1, hc'mem⟩
  refine ⟨(hFsm.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast le_top), ?_⟩
  calc ‖iteratedFDeriv ℝ j (fun x : R2 ↦ F (((xc, (ξ, c')) : R2 × (R2 × ℝ)), x)) 0‖ ≤
        Cj j := hCj j _ hq
    _ ≤ |Cj j| := le_abs_self _
    _ ≤ ∑ j' ∈ Finset.range (M + 1), |Cj j'| :=
      Finset.single_le_sum (f := fun j' ↦ |Cj j'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega))

/-- Uniform site jets of the base layer: one constant `C` bounds the jets up to order `M` at the
centre of the base swirl, vorticity and velocity, for every centre within `ℓ₀/4`, unit `ξ`, phase
shift and `|Ω₀| ≤ 3.3 √10⁵`. -/
theorem baseLayerSiteJets_ring (g : RingGeom) (Pr : Profiles) (b : RingBaseParams g)
    (N0 A0 : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (xc ξ : R2) (c Om0 : ℝ), ‖xc‖ ≤ b.ell0 / 4 → ‖ξ‖ = 1 →
    |Om0| ≤ 33 / 10 * Real.sqrt 1e5 →
      ∀ j ≤ M,
        ContDiff ℝ j (fun x : R2 ↦
          -(A0 / N0) * Real.sin (N0 * (inner ℝ ξ x + c)) * Pr.f (b.ell0⁻¹ • (xc + x))) ∧
        ContDiff ℝ j (fun x : R2 ↦ -(g.rad (xc + x))⁻¹ *
          opL g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
            Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x)) ∧
        (∀ i : Fin 2, ContDiff ℝ j (fun x : R2 ↦
          vOfPsi g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
            Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x) i)) ∧
        ‖iteratedFDeriv ℝ j (fun x : R2 ↦
          -(A0 / N0) * Real.sin (N0 * (inner ℝ ξ x + c)) * Pr.f (b.ell0⁻¹ • (xc + x))) 0‖ ≤ C ∧
        ‖iteratedFDeriv ℝ j (fun x : R2 ↦ -(g.rad (xc + x))⁻¹ *
          opL g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
            Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x)) 0‖ ≤ C ∧
        ∀ i : Fin 2, ‖iteratedFDeriv ℝ j (fun x : R2 ↦
          vOfPsi g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
            Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x) i) 0‖ ≤ C := by
  obtain ⟨Cθ, hCθ0, hθ⟩ := baseLayerSiteJets_ring_s_for_3_aux_theta g Pr b N0 A0 M
  obtain ⟨Cω, hCω0, hω⟩ := baseLayerSiteJets_ring_s_pot_0_aux_omega g Pr b N0 M
  obtain ⟨Cu, hCu0, hu⟩ := baseLayerSiteJets_ring_s_pot_0_aux_vel g Pr b N0 M
  refine ⟨Cθ + Cω + Cu, add_nonneg (add_nonneg hCθ0 hCω0) hCu0, ?_⟩
  intro xc ξ c Om0 hxc hξ hOm j hj
  obtain ⟨h1, h4⟩ := hθ xc ξ c hxc hξ j hj
  obtain ⟨h2, h5⟩ := hω xc ξ c Om0 hxc hξ hOm j hj
  obtain ⟨h3, h6⟩ := hu xc ξ c Om0 hxc hξ hOm j hj
  exact ⟨h1, h2, h3, h4.trans (by linarith), h5.trans (by linarith), fun i ↦
      (h6 i).trans (by linarith)⟩

/-- The constant of `baseLayerSiteJets_ring`. -/
noncomputable def baseLayerSiteJetsConst (g : RingGeom) (Pr : Profiles) (b : RingBaseParams g)
    (N0 A0 : ℝ) (M : ℕ) : ℝ :=
  Classical.choose (baseLayerSiteJets_ring g Pr b N0 A0 M)

/-- The jet bounds of `baseLayerSiteJets_ring` with the constant `baseLayerSiteJetsConst`. -/
private theorem baseLayerSiteJetsConst_spec (g : RingGeom) (Pr : Profiles) (b : RingBaseParams g)
    (N0 A0 : ℝ) (M : ℕ) :
    0 ≤ baseLayerSiteJetsConst g Pr b N0 A0 M ∧ ∀ (xc ξ : R2) (c Om0 : ℝ), ‖xc‖ ≤ b.ell0 / 4 →
    ‖ξ‖ = 1 → |Om0| ≤ 33 / 10 * Real.sqrt 1e5 →
      ∀ j ≤ M,
        ContDiff ℝ j (fun x : R2 ↦
          -(A0 / N0) * Real.sin (N0 * (inner ℝ ξ x + c)) * Pr.f (b.ell0⁻¹ • (xc + x))) ∧
        ContDiff ℝ j (fun x : R2 ↦ -(g.rad (xc + x))⁻¹ *
          opL g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
            Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x)) ∧
        (∀ i : Fin 2, ContDiff ℝ j (fun x : R2 ↦
          vOfPsi g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
            Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x) i)) ∧
        ‖iteratedFDeriv ℝ j (fun x : R2 ↦
          -(A0 / N0) * Real.sin (N0 * (inner ℝ ξ x + c)) * Pr.f (b.ell0⁻¹ • (xc + x))) 0‖ ≤
          baseLayerSiteJetsConst g Pr b N0 A0 M ∧
        ‖iteratedFDeriv ℝ j (fun x : R2 ↦ -(g.rad (xc + x))⁻¹ *
          opL g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
            Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x)) 0‖ ≤
            baseLayerSiteJetsConst g Pr b N0 A0 M ∧
        ∀ i : Fin 2, ‖iteratedFDeriv ℝ j (fun x : R2 ↦
          vOfPsi g (fun y ↦ Om0 / N0 ^ 2 * g.r₀ *
            Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * Pr.f (b.ell0⁻¹ • y)) (xc + x) i) 0‖ ≤
            baseLayerSiteJetsConst g Pr b N0 A0 M := by
  exact Classical.choose_spec (baseLayerSiteJets_ring g Pr b N0 A0 M)

/-- Constant bounding the jets up to order `M` of the ring steering flow at the centre. -/
noncomputable def steerSiteJetsConst (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (M : ℕ) : ℝ :=
  Classical.choose (chainR_pde_layer_aux_stJ g η hη M)

/-- The jets up to order `M` of the steering velocity and vorticity at the centre are at most
`steerSiteJetsConst`, for a centre within `min(R₀/4, r₀/2)` and `|ψ'| ≤ 1`. -/
theorem steerSiteJetsConst_spec (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (M : ℕ) :
    0 ≤ steerSiteJetsConst g η hη M ∧ ∀ (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ), ‖xc t‖ ≤
      min (g.R₀ / 4) (g.r₀ / 2) → |deriv ψ t| ≤ 1 →
      ∀ j ≤ M, ContDiff ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) ∧
        (∀ i : Fin 2, ContDiff ℝ j (fun y ↦ ReducedSystem.vSt g η xc ψ t (xc t + y) i)) ∧
        ‖iteratedFDeriv ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) 0‖ ≤
          steerSiteJetsConst g η hη M ∧
        ∀ i : Fin 2, ‖iteratedFDeriv ℝ j (fun y ↦ ReducedSystem.vSt g η xc ψ t (xc t + y) i) 0‖ ≤
          steerSiteJetsConst g η hη M := by
  exact Classical.choose_spec (chainR_pde_layer_aux_stJ g η hη M)

/-- The coordinates of the basis vectors are at most 1 in size. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_e_apply_abs (j k : Fin 2) : |(e j) k| ≤ 1 := by
  fin_cases j <;> fin_cases k <;> simp [e]

/-- A `C³` function on an open set and its partials are differentiable there. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_diffAt {U : Set R2} (hU : IsOpen U) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ 3 f U)
    {x : R2} (hx : x ∈ U) (j : Fin 2) : DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (pd j f) x := by
  refine ⟨(hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx), ?_⟩
  have h : ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ f x (e j)) U :=
    (hf.fderiv_of_isOpen (m := 2) hU (by norm_num)).clm_apply contDiffOn_const
  change DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x (e j)) x
  exact (h.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)

/-- Functions that agree on an open set have the same second partials there. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_pd2_congr {U : Set R2} (hU : IsOpen U)
    {f₁ f₂ : R2 → ℝ}
    (h : ∀ x ∈ U, f₁ x = f₂ x) {y : R2} (hy : y ∈ U) (j l : Fin 2) :
    pd l (pd j f₁) y = pd l (pd j f₂) y := by
  have h1 : ∀ x ∈ U, pd j f₁ x = pd j f₂ x := by
    intro x hx
    have hev : f₁ =ᶠ[𝓝 x] f₂ := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun z hz ↦ h z hz)
    change fderiv ℝ f₁ x (e j) = fderiv ℝ f₂ x (e j)
    rw [hev.fderiv_eq]
  have hev : pd j f₁ =ᶠ[𝓝 y] pd j f₂ :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (fun z hz ↦ h1 z hz)
  change fderiv ℝ (pd j f₁) y (e l) = fderiv ℝ (pd j f₂) y (e l)
  rw [hev.fderiv_eq]

/-- Product rule for partial derivatives. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_pd_mul {U : Set R2} (hU : IsOpen U) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ 3 f U) (hg : ContDiffOn ℝ 3 g U) {x : R2} (hx : x ∈ U) (j : Fin 2) :
    pd j (fun z ↦ f z * g z) x = f x * pd j g x + g x * pd j f x := by
  have hfd := (base_exists_cell_Dlt_s_for_2_aux_diffAt hU hf hx j).1
  have hgd := (base_exists_cell_Dlt_s_for_2_aux_diffAt hU hg hx j).1
  change fderiv ℝ (fun z ↦ f z * g z) x (e j) = f x * fderiv ℝ g x (e j) + g x * fderiv ℝ f x (e j)
  rw [fderiv_fun_mul hfd hgd]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- Product rule for second partial derivatives. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_pd2_mul {U : Set R2} (hU : IsOpen U) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ 3 f U) (hg : ContDiffOn ℝ 3 g U) {y : R2} (hy : y ∈ U) (j l : Fin 2) :
    pd l (pd j (fun z ↦ f z * g z)) y =
      pd l f y * pd j g y + f y * pd l (pd j g) y +
        (pd l g y * pd j f y + g y * pd l (pd j f) y) := by
  have hev : pd j (fun z ↦ f z * g z) =ᶠ[𝓝 y] fun x ↦ f x * pd j g x + g x * pd j f x :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy)
      (fun x hx ↦ base_exists_cell_Dlt_s_for_2_aux_pd_mul hU hf hg hx j)
  obtain ⟨hfd, hpf⟩ := base_exists_cell_Dlt_s_for_2_aux_diffAt hU hf hy j
  obtain ⟨hgd, hpg⟩ := base_exists_cell_Dlt_s_for_2_aux_diffAt hU hg hy j
  change fderiv ℝ (pd j fun z ↦ f z * g z) y (e l) = _
  rw [hev.fderiv_eq, fderiv_fun_add (hfd.fun_mul hpg) (hgd.fun_mul hpf), fderiv_fun_mul hfd hpg,
      fderiv_fun_mul hgd hpf]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change f y * pd l (pd j g) y + pd j g y * pd l f y +
      (g y * pd l (pd j f) y + pd j f y * pd l g y) = _
  ring

/-- Second partials of a product of functions with values and derivatives up to order 2 bounded by
`M_f`, `M_g` are at most `4 M_f M_g`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_pd2_mul_bound {U : Set R2}
    (hU : IsOpen U) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ 3 f U) (hg : ContDiffOn ℝ 3 g U) {Mf Mg : ℝ} (hMf : 0 ≤ Mf)
    (bf : ∀ x ∈ U, |f x| ≤ Mf ∧ (∀ j, |pd j f x| ≤ Mf) ∧ ∀ j l, |pd l (pd j f) x| ≤ Mf)
    (bg : ∀ x ∈ U, |g x| ≤ Mg ∧ (∀ j, |pd j g x| ≤ Mg) ∧ ∀ j l, |pd l (pd j g) x| ≤ Mg)
    {y : R2} (hy : y ∈ U) (j l : Fin 2) :
    |pd l (pd j (fun z ↦ f z * g z)) y| ≤ 4 * (Mf * Mg) := by
  rw [base_exists_cell_Dlt_s_for_2_aux_pd2_mul hU hf hg hy j l]
  obtain ⟨hf0, hf1, hf2⟩ := bf y hy
  obtain ⟨hg0, hg1, hg2⟩ := bg y hy
  have h1 : |pd l f y * pd j g y| ≤ Mf * Mg := by
    rw [abs_mul]; exact mul_le_mul (hf1 l) (hg1 j) (abs_nonneg _) hMf
  have h2 : |f y * pd l (pd j g) y| ≤ Mf * Mg := by
    rw [abs_mul]; exact mul_le_mul hf0 (hg2 j l) (abs_nonneg _) hMf
  have h3 : |pd l g y * pd j f y| ≤ Mf * Mg := by
    rw [abs_mul, mul_comm]; exact mul_le_mul (hf1 j) (hg1 l) (abs_nonneg _) hMf
  have h4 : |g y * pd l (pd j f) y| ≤ Mf * Mg := by
    rw [abs_mul, mul_comm]; exact mul_le_mul (hf2 j l) hg0 (abs_nonneg _) hMf
  calc |pd l f y * pd j g y + f y * pd l (pd j g) y + (pd l g y * pd j f y + g y * pd l (pd j f) y)|
      ≤ |pd l f y * pd j g y| + |f y * pd l (pd j g) y| +
        (|pd l g y * pd j f y| + |g y * pd l (pd j f) y|) := by
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    _ ≤ Mf * Mg + Mf * Mg + (Mf * Mg + Mf * Mg) := by gcongr
    _ = 4 * (Mf * Mg) := by ring

/-- Second partials are linear. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_pd2_lin {U : Set R2} (hU : IsOpen U) {P Q : R2 → ℝ}
    (hP : ContDiffOn ℝ 3 P U) (hQ : ContDiffOn ℝ 3 Q U) (a c : ℝ) {y : R2} (hy : y ∈ U)
    (j l : Fin 2) :
    pd l (pd j (fun z ↦ a * P z + c * Q z)) y = a * pd l (pd j P) y + c * pd l (pd j Q) y := by
  have h1 : ∀ x ∈ U, pd j (fun z ↦ a * P z + c * Q z) x = a * pd j P x + c * pd j Q x := by
    intro x hx
    obtain ⟨hPd, -⟩ := base_exists_cell_Dlt_s_for_2_aux_diffAt hU hP hx j
    obtain ⟨hQd, -⟩ := base_exists_cell_Dlt_s_for_2_aux_diffAt hU hQ hx j
    change fderiv ℝ (fun z ↦ a * P z + c * Q z) x (e j) = a * fderiv ℝ P x (e j) +
        c * fderiv ℝ Q x (e j)
    rw [fderiv_fun_add (hPd.const_mul a) (hQd.const_mul c), fderiv_const_mul hPd a,
        fderiv_const_mul hQd c]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hev : pd j (fun z ↦ a * P z + c * Q z) =ᶠ[𝓝 y] fun x ↦ a * pd j P x + c * pd j Q x :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (fun x hx ↦ h1 x hx)
  obtain ⟨-, hPd⟩ := base_exists_cell_Dlt_s_for_2_aux_diffAt hU hP hy j
  obtain ⟨-, hQd⟩ := base_exists_cell_Dlt_s_for_2_aux_diffAt hU hQ hy j
  change fderiv ℝ (pd j fun z ↦ a * P z + c * Q z) y (e l) = a * fderiv ℝ (pd j P) y (e l) +
      c * fderiv ℝ (pd j Q) y (e l)
  rw [hev.fderiv_eq, fderiv_fun_add (hPd.const_mul a) (hQd.const_mul c), fderiv_const_mul hPd a,
      fderiv_const_mul hQd c]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- Functions that agree on an open set have the same partials there. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_pd_congr {U : Set R2} (hU : IsOpen U)
    {f₁ f₂ : R2 → ℝ}
    (h : ∀ x ∈ U, f₁ x = f₂ x) {y : R2} (hy : y ∈ U) (j : Fin 2) : pd j f₁ y = pd j f₂ y := by
  have hev : f₁ =ᶠ[𝓝 y] f₂ := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (fun z hz ↦ h z hz)
  change fderiv ℝ f₁ y (e j) = fderiv ℝ f₂ y (e j)
  rw [hev.fderiv_eq]

/-- `z ↦ r + z₁` has derivative `proj 1`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_rad_hasFDerivAt (r : ℝ) (x : R2) :
    HasFDerivAt (fun z : R2 ↦ r + z 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt).const_add r

/-- `z ↦ 1/(r + z₁)` is `C³` where `r + z₁ > 0`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_inv_smooth (r : ℝ) :
    ContDiffOn ℝ 3 (fun z : R2 ↦ (r + z 1)⁻¹) {z : R2 | 0 < r + z 1} := by cas

/-- The set `{z : r + z₁ > 0}` is open. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_inv_isOpen (r : ℝ) :
    IsOpen {z : R2 | 0 < r + z 1} :=
  isOpen_lt continuous_const
    (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous))

/-- Partials of `1/(r + z₁)`: `-(e_j)₁ (r + z₁)⁻²`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_inv_pd (r : ℝ) {x : R2}
    (hx : 0 < r + x 1) (j : Fin 2) :
    pd j (fun z : R2 ↦ (r + z 1)⁻¹) x = -((e j) 1) * ((r + x 1)⁻¹ * (r + x 1)⁻¹) := by
  have h : HasFDerivAt (fun z : R2 ↦ (r + z 1)⁻¹)
      ((-((r + x 1) ^ 2)⁻¹) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ)) x :=
    (hasDerivAt_inv (ne_of_gt hx)).comp_hasFDerivAt x
      (base_exists_cell_Dlt_s_for_2_aux_rad_hasFDerivAt r x)
  change fderiv ℝ (fun z : R2 ↦ (r + z 1)⁻¹) x (e j) = _
  rw [h.fderiv, smul_apply, smul_eq_mul]
  have he : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ) (e j) = (e j) 1 := rfl
  rw [he, pow_two, mul_inv]
  ring

/-- Second partials of `1/(r + z₁)`: `2 (e_j)₁ (e_l)₁ (r + z₁)⁻³`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_inv_pd2 (r : ℝ) {y : R2} (hy : 0 < r + y 1)
    (j l : Fin 2) :
    pd l (pd j (fun z : R2 ↦ (r + z 1)⁻¹)) y =
      2 * ((e j) 1 * (e l) 1) * ((r + y 1)⁻¹ * (r + y 1)⁻¹ * (r + y 1)⁻¹) := by
  have hU := base_exists_cell_Dlt_s_for_2_aux_inv_isOpen r
  have hι := base_exists_cell_Dlt_s_for_2_aux_inv_smooth r
  have h1 : pd l (pd j (fun z : R2 ↦ (r + z 1)⁻¹)) y =
      pd l (fun z : R2 ↦ -((e j) 1) * ((r + z 1)⁻¹ * (r + z 1)⁻¹)) y :=
    base_exists_cell_Dlt_s_for_2_aux_pd_congr hU
      (fun x hx ↦ base_exists_cell_Dlt_s_for_2_aux_inv_pd r hx j) hy l
  obtain ⟨_, -⟩ := base_exists_cell_Dlt_s_for_2_aux_diffAt hU hι hy l
  rw [h1, pd_const_mul _ _ l _,
    base_exists_cell_Dlt_s_for_2_aux_pd_mul hU hι hι hy l,
      base_exists_cell_Dlt_s_for_2_aux_inv_pd r hy l]
  ring

/-- Where `r + z₁ ≥ 2`, `1/(r + z₁)` and its first and second partials are at most 1. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_inv_bounds (r : ℝ) {x : R2} (hx : 2 ≤ r + x 1) :
    |(r + x 1)⁻¹| ≤ 1 ∧ (∀ j, |pd j (fun z : R2 ↦ (r + z 1)⁻¹) x| ≤ 1) ∧
      ∀ j l, |pd l (pd j (fun z : R2 ↦ (r + z 1)⁻¹)) x| ≤ 1 := by
  have hpos : 0 < r + x 1 := by linarith
  have hι0 : 0 ≤ (r + x 1)⁻¹ := inv_nonneg.mpr hpos.le
  have hι1 : (r + x 1)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hx
  have hιa : |(r + x 1)⁻¹| ≤ 1 := by rw [abs_of_nonneg hι0]; linarith
  refine ⟨hιa, fun j ↦ ?_, fun j l ↦ ?_⟩
  · rw [base_exists_cell_Dlt_s_for_2_aux_inv_pd r hpos j]
    simp only [abs_mul, abs_neg]
    have he := base_exists_cell_Dlt_s_for_2_aux_e_apply_abs j 1
    calc |(e j) 1| * (|(r + x 1)⁻¹| * |(r + x 1)⁻¹|) ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by ring
  · rw [base_exists_cell_Dlt_s_for_2_aux_inv_pd2 r hpos j l]
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
    simp only [abs_mul, abs_of_nonneg hι0, h2]
    have hej := base_exists_cell_Dlt_s_for_2_aux_e_apply_abs j 1
    have hel := base_exists_cell_Dlt_s_for_2_aux_e_apply_abs l 1
    calc 2 * (|(e j) 1| * |(e l) 1|) * ((r + x 1)⁻¹ * (r + x 1)⁻¹ * (r + x 1)⁻¹)
        ≤ 2 * (1 * 1) * (1 / 2 * (1 / 2) * (1 / 2)) := by gcongr
      _ ≤ 1 := by norm_num

/-- The affine phase `N(⟪ξ, z⟫ + c)` has derivative `N ⟪ξ, ·⟫`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_phase_hasFDerivAt (N c : ℝ) (ξ : R2) (x : R2) :
    HasFDerivAt (fun z : R2 ↦ N * (inner ℝ ξ z + c)) (N • innerSL ℝ ξ) x := by
  have h1 : HasFDerivAt (fun z : R2 ↦ inner ℝ ξ z)
      ((innerSL ℝ ξ).comp (ContinuousLinearMap.id ℝ R2)) x :=
    (innerSL ℝ ξ).hasFDerivAt.comp x (hasFDerivAt_id x)
  rw [ContinuousLinearMap.comp_id] at h1
  exact (h1.add_const c).const_mul N

/-- `sin(N(⟪ξ, z⟫ + c))` is `C³`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_sin_smooth (N c : ℝ) (ξ : R2) :
    ContDiff ℝ 3 (fun z : R2 ↦ Real.sin (N * (inner ℝ ξ z + c))) :=
  Real.contDiff_sin.comp (contDiff_const.mul (((innerSL ℝ ξ).contDiff).add contDiff_const))

/-- Partials of `sin(N(⟪ξ, z⟫ + c))`: `cos(...) N ξ_j`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_sin_pd (N c : ℝ) (ξ : R2) (x : R2) (j : Fin 2) :
    pd j (fun z : R2 ↦ Real.sin (N * (inner ℝ ξ z + c))) x =
      Real.cos (N * (inner ℝ ξ x + c)) * (N * ξ j) := by
  have h := (base_exists_cell_Dlt_s_for_2_aux_phase_hasFDerivAt N c ξ x).sin
  change fderiv ℝ (fun z : R2 ↦ Real.sin (N * (inner ℝ ξ z + c))) x (e j) = _
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [_root_.BoussinesqBlowup.inner_e_right]

/-- Second partials of `sin(N(⟪ξ, z⟫ + c))`: `-sin(...) N² ξ_l ξ_j`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_sin_pd2 (N c : ℝ) (ξ : R2) (y : R2) (j l : Fin 2) :
    pd l (pd j (fun z : R2 ↦ Real.sin (N * (inner ℝ ξ z + c)))) y =
      -(Real.sin (N * (inner ℝ ξ y + c))) * (N * ξ l) * (N * ξ j) := by
  have h1 : pd j (fun z : R2 ↦ Real.sin (N * (inner ℝ ξ z + c))) =
      fun z ↦ Real.cos (N * (inner ℝ ξ z + c)) * (N * ξ j) := by
    funext z; exact base_exists_cell_Dlt_s_for_2_aux_sin_pd N c ξ z j
  rw [h1]
  have h := ((base_exists_cell_Dlt_s_for_2_aux_phase_hasFDerivAt N c ξ y).cos).mul_const (N * ξ j)
  change fderiv ℝ (fun z : R2 ↦ Real.cos (N * (inner ℝ ξ z + c)) * (N * ξ j)) y (e l) = _
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [_root_.BoussinesqBlowup.inner_e_right]
  ring

/-- For unit `ξ`, `sin(N(⟪ξ, x⟫ + c))` and its first and second partials are at most `1 + N²`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_sin_bounds (N c : ℝ) (ξ : R2)
    (hξ : ‖ξ‖ = 1) (x : R2) :
    |Real.sin (N * (inner ℝ ξ x + c))| ≤ 1 + N ^ 2 ∧
      (∀ j, |pd j (fun z : R2 ↦ Real.sin (N * (inner ℝ ξ z + c))) x| ≤ 1 + N ^ 2) ∧
      ∀ j l, |pd l (pd j (fun z : R2 ↦ Real.sin (N * (inner ℝ ξ z + c)))) x| ≤ 1 + N ^ 2 := by
  have hN2 : 0 ≤ N ^ 2 := sq_nonneg N
  have hξj : ∀ j : Fin 2, |ξ j| ≤ 1 := fun j ↦ (abs_apply_le_norm ξ j).trans hξ.le
  have hNa : |N| ≤ 1 + N ^ 2 := by
    have h := sq_abs N; nlinarith [abs_nonneg N, sq_nonneg (|N| - 1)]
  refine ⟨(Real.abs_sin_le_one _).trans (by linarith), fun j ↦ ?_, fun j l ↦ ?_⟩ <;>
      have hξj' := hξj j
  · rw [base_exists_cell_Dlt_s_for_2_aux_sin_pd]
    simp only [abs_mul]
    calc |Real.cos (N * (inner ℝ ξ x + c))| * (|N| * |ξ j|) ≤ 1 * ((1 + N ^ 2) * 1) := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = 1 + N ^ 2 := by ring
  · have hξl' := hξj l
    rw [base_exists_cell_Dlt_s_for_2_aux_sin_pd2]
    simp only [abs_mul, abs_neg]
    calc |Real.sin (N * (inner ℝ ξ x + c))| * (|N| * |ξ l|) * (|N| * |ξ j|) ≤
          1 * (|N| * 1) * (|N| * 1) := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = |N| ^ 2 := by ring
      _ = N ^ 2 := sq_abs N
      _ ≤ 1 + N ^ 2 := by linarith

/-- Partials of a coordinate function: `(e_j)_k`, and zero second partials. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_coord_pd (k : Fin 2) (x : R2) (j l : Fin 2) :
    pd j (fun z : R2 ↦ z k) x = (e j) k ∧ pd l (pd j (fun z : R2 ↦ z k)) x = 0 := by
  have h1 : ∀ x : R2, pd j (fun z : R2 ↦ z k) x = (e j) k := by
    intro x
    have h : HasFDerivAt (fun z : R2 ↦ z k) (EuclideanSpace.proj (𝕜 := ℝ) k : R2 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k : R2 →L[ℝ] ℝ).hasFDerivAt
    change fderiv ℝ (fun z : R2 ↦ z k) x (e j) = _
    rw [h.fderiv]; rfl
  refine ⟨h1 x, ?_⟩
  have h2 : pd j (fun z : R2 ↦ z k) = fun _ ↦ (e j) k := funext h1
  rw [h2]
  change fderiv ℝ (fun _ : R2 ↦ (e j) k) x (e l) = 0
  simp

/-- On the ball of radius `R ≥ 1` a coordinate function and its partials are at most `R`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_coord_bounds (k : Fin 2) {R : ℝ}
    (hR : 1 ≤ R) {x : R2}
    (hx : ‖x‖ ≤ R) :
    |x k| ≤ R ∧ (∀ j, |pd j (fun z : R2 ↦ z k) x| ≤ R) ∧
        ∀ j l, |pd l (pd j (fun z : R2 ↦ z k)) x| ≤ R := by
  refine ⟨(abs_apply_le_norm x k).trans hx, fun j ↦ ?_, fun j l ↦ ?_⟩
  · rw [(base_exists_cell_Dlt_s_for_2_aux_coord_pd k x j j).1]
    exact (base_exists_cell_Dlt_s_for_2_aux_e_apply_abs j k).trans hR
  · rw [(base_exists_cell_Dlt_s_for_2_aux_coord_pd k x j l).2, abs_zero]; linarith

/-- The model velocity component `a z_k/(r + z₁) + c' sin(N(⟪ξ, z⟫ + c))/(r + z₁)` is `C³` on `U`
with second partials at most `4|a| R + 4|c'| (1 + N²)`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_model {U : Set R2} (hU : IsOpen U)
    (r N c a c' R : ℝ)
    (ξ : R2) (hξ : ‖ξ‖ = 1)
    (k : Fin 2) (hR : 1 ≤ R) (hUr : ∀ x ∈ U, 2 ≤ r + x 1) (hUR : ∀ x ∈ U, ‖x‖ ≤ R) :
    ContDiffOn ℝ 3 (fun z : R2 ↦
      a * ((r + z 1)⁻¹ * z k) + c' * ((r + z 1)⁻¹ * Real.sin (N * (inner ℝ ξ z + c)))) U ∧
    ∀ y ∈ U, ∀ j l : Fin 2,
      |pd l (pd j (fun z : R2 ↦
          a * ((r + z 1)⁻¹ * z k) + c' * ((r + z 1)⁻¹ * Real.sin (N * (inner ℝ ξ z + c))))) y|
        ≤ |a| * (4 * R) + |c'| * (4 * (1 + N ^ 2)) := by
  have hsub : U ⊆ {z : R2 | 0 < r + z 1} := fun x hx ↦ lt_of_lt_of_le (by norm_num) (hUr x hx)
  have hι : ContDiffOn ℝ 3 (fun z : R2 ↦ (r + z 1)⁻¹) U :=
    (base_exists_cell_Dlt_s_for_2_aux_inv_smooth r).mono hsub
  have hκ : ContDiffOn ℝ 3 (fun z : R2 ↦ z k) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k : R2 →L[ℝ] ℝ).contDiff).contDiffOn
  have hσ : ContDiffOn ℝ 3 (fun z : R2 ↦ Real.sin (N * (inner ℝ ξ z + c))) U :=
    (base_exists_cell_Dlt_s_for_2_aux_sin_smooth N c ξ).contDiffOn
  have hP : ContDiffOn ℝ 3 (fun z : R2 ↦ (r + z 1)⁻¹ * z k) U := hι.mul hκ
  have hQ : ContDiffOn ℝ 3 (fun z : R2 ↦ (r + z 1)⁻¹ * Real.sin (N * (inner ℝ ξ z + c))) U :=
    hι.mul hσ
  refine ⟨(contDiffOn_const.mul hP).add (contDiffOn_const.mul hQ), fun y hy j l ↦ ?_⟩
  have bι : ∀ x ∈ U, |(r + x 1)⁻¹| ≤ 1 ∧ (∀ j, |pd j (fun z : R2 ↦ (r + z 1)⁻¹) x| ≤ 1) ∧
      ∀ j l, |pd l (pd j (fun z : R2 ↦ (r + z 1)⁻¹)) x| ≤ 1 :=
    fun x hx ↦ base_exists_cell_Dlt_s_for_2_aux_inv_bounds r (hUr x hx)
  have bκ : ∀ x ∈ U, |x k| ≤ R ∧ (∀ j, |pd j (fun z : R2 ↦ z k) x| ≤ R) ∧
      ∀ j l, |pd l (pd j (fun z : R2 ↦ z k)) x| ≤ R :=
    fun x hx ↦ base_exists_cell_Dlt_s_for_2_aux_coord_bounds k hR (hUR x hx)
  have bσ : ∀ x ∈ U, |Real.sin (N * (inner ℝ ξ x + c))| ≤ 1 + N ^ 2 ∧
      (∀ j, |pd j (fun z : R2 ↦ Real.sin (N * (inner ℝ ξ z + c))) x| ≤ 1 + N ^ 2) ∧
      ∀ j l, |pd l (pd j (fun z : R2 ↦ Real.sin (N * (inner ℝ ξ z + c)))) x| ≤ 1 + N ^ 2 :=
    fun x _ ↦ base_exists_cell_Dlt_s_for_2_aux_sin_bounds N c ξ hξ x
  have h1 := base_exists_cell_Dlt_s_for_2_aux_pd2_mul_bound hU hι hκ zero_le_one bι bκ hy j l
  have h2 := base_exists_cell_Dlt_s_for_2_aux_pd2_mul_bound hU hι hσ zero_le_one bι bσ hy j l
  rw [base_exists_cell_Dlt_s_for_2_aux_pd2_lin hU hP hQ a c' hy j l]
  calc |a * pd l (pd j fun z : R2 ↦ (r + z 1)⁻¹ * z k) y +
          c' * pd l (pd j fun z : R2 ↦ (r + z 1)⁻¹ * Real.sin (N * (inner ℝ ξ z + c))) y|
      ≤ |a| * |pd l (pd j fun z : R2 ↦ (r + z 1)⁻¹ * z k) y| +
          |c'| * |pd l (pd j fun z : R2 ↦ (r + z 1)⁻¹ * Real.sin (N * (inner ℝ ξ z + c))) y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |a| * (4 * (1 * R)) + |c'| * (4 * (1 * (1 + N ^ 2))) := by gcongr
    _ = |a| * (4 * R) + |c'| * (4 * (1 + N ^ 2)) := by ring

/-- `|Ω/N₀² · r₀ · N₀| ≤ |Ω| r₀` for `N₀ ≥ 1`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_amp (Om N0 r0 : ℝ) (hN : 1 ≤ N0) (hr : 0 ≤ r0) :
    |Om / N0 ^ 2 * r0 * N0| ≤ |Om| * r0 := by
  have hN0 : 0 < N0 := lt_of_lt_of_le one_pos hN
  have e1 : Om / N0 ^ 2 * r0 * N0 = Om * r0 / N0 := by field_simp
  rw [e1, abs_div, abs_mul, abs_of_nonneg hr, abs_of_pos hN0]
  exact div_le_self (by positivity) hN

/-- `2 ≤ √10⁵`. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_sqrt5 : (2 : ℝ) ≤ Real.sqrt 1e5 := by cega

/-- Hessian bound for the background of layer 1 on the base run: there is `S_d` such that, under the
run facts, `‖D² Vlt 1‖ ≤ S_d` on the segment from the centre to node 1. -/
private theorem base_exists_cell_Dlt_s_for_2_aux_hess (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (N₀ A₀ : ℝ) :
    ∃ Sd : ℝ, 0 ≤ Sd ∧ ∀ (p : Tower.BaseParams), p.N0 = N₀ → p.A0 = A₀ → b.kapC * p.A0 = 1e5 →
    ∀ (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
    ∀ (μδ ρ κδ Kφ : ℝ) (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      ∀ t ∈ Icc 0 t₁, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel 1 t),
        DifferentiableAt ℝ (T'.Vlt 1 t) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt 1 t)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt 1 t)) x‖ ≤ Sd := by
  set C₂ : ℝ := 33 / 10 * Real.sqrt 1e5 * g.r₀ with hC₂
  set M : ℝ := 2 * g.r₀ * (4 * g.R₀) + C₂ * (4 * (1 + N₀ ^ 2)) with hM
  have hr₀ := g.r₀_pos
  have hR₀ := g.R₀_pos
  have hRr := g.R₀_le
  have hR1 := g.one_le_R₀
  have hM0 : 0 ≤ M := by positivity
  refine ⟨8 * M, by positivity, ?_⟩
  intro p hpN _ hnorm T₀ Λ₁ hT₀ μδ ρ κδ Kφ T' c t₁ hfacts t ht x hx
  have hpre := hfacts.pre
  have hrun := hpre.run
  have hB' := hpre.baseOK
  obtain ⟨-, hxcρ, -, hnρ, hnrρ, -⟩ := hpre.conf t ht
  have hρℓ : ρ ≤ b.ell0 / 4 := hpre.core.trans (min_le_left _ _)
  have hℓ := b.ell0_pos
  have hℓR := b.ell0_le
  have hψd : |deriv T'.pl.ψ t| ≤ 1 := (hfacts.dpsi_le t ht).2
  have hbase : T'.pl.base = p := hrun.1.pl.base.trans hT₀.base
  have hΩ : |T'.pl.Om0 t| ≤ 33 / 10 * Real.sqrt 1e5 := by
    have h := hfacts.om0_le t ht
    rw [hbase, hnorm] at h
    exact h
  have hN01 : 1 ≤ T'.pl.base.N0 := by
    have h := hB'.N0_ge
    rw [hbase] at h ⊢
    rw [hnorm] at h
    have h2 := base_exists_cell_Dlt_s_for_2_aux_sqrt5
    linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsteer, -, -, -⟩ := id hrun
  have hSt : T'.SteerAlongRun η t₁ := hsteer
  have hvSt : T'.vSt t = ReducedSystem.vSt g η T'.xc T'.pl.ψ t := (hSt.2 t ht).1
  have hxcs : ‖T'.xc t‖ ≤ g.r₀ / 2 := by linarith
  obtain ⟨hform, -, -, -⟩ := ReducedSystem.vSt_eq_rotation_near_node g η hη T'.xc T'.pl.ψ t hxcs
  obtain ⟨-, hu, -⟩ := hB'.layer0 t ht.1
  set xc : R2 := T'.xc t with hxc
  set rc : ℝ := g.rc T'.xc t
  set ξ : R2 := T'.pl.xiN 0 t with hξ
  set dψ : ℝ := deriv T'.pl.ψ t
  set N0 : ℝ := T'.pl.base.N0 with hN0
  set A : ℝ := T'.pl.Om0 t / N0 ^ 2 * g.r₀ with hA
  set c₀ : ℝ := T'.basePhaseOff t
  have hrcdef : rc = g.r₀ + xc 1 := rfl
  have hxc1 : |xc 1| ≤ ρ := (abs_apply_le_norm xc 1).trans hxcρ
  have hrcpos : 0 < rc := by rw [hrcdef]; have := (abs_le.mp hxc1).1; linarith
  have hrcle : rc ≤ 2 * g.r₀ := by rw [hrcdef]; have := (abs_le.mp hxc1).2; linarith
  have hξdef : ξ = frameE2 (T'.pl.ψ t) := by rw [hξ]; unfold Tower.TowerData.xiN; simp
  have hξn : ‖ξ‖ = 1 := by
    rw [hξdef]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hN0eq : N0 = N₀ := by rw [hN0, hbase, hpN]
  set F0 : R2 → ℝ := fun y ↦ Pr.f (b.ell0⁻¹ • y)
  set Φ : R2 → ℝ := fun y ↦ A * Real.cos (N0 * (inner ℝ ξ (y - xc) + c₀)) with hΦ
  have hu0 : ∀ y, T'.pl.uL 0 t (y - xc) = vOfPsi g (fun y ↦ Φ y * F0 y) y := by omega
  have hF : Differentiable ℝ F0 :=
    (Pr.hf.smooth.smooth.differentiable (by simp)).comp
      ((differentiable_id (𝕜 := ℝ) (E := R2)).const_smul b.ell0⁻¹)
  have hΦs : ContDiff ℝ ∞ Φ := by
    rw [hΦ]
    refine contDiff_const.mul (Real.contDiff_cos.comp ?_)
    exact contDiff_const.mul
        (((innerSL ℝ ξ).contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const)
  have hv0s : ContDiff ℝ ∞ (vOfPsi g (fun y ↦ Φ y * F0 y)) :=
    base_velocity_siteJets_ring_s_asm_1_aux_v0_smooth g b Pr Φ hΦs
  have hvsm : ContDiff ℝ ∞ (ReducedSystem.vSt g η T'.xc T'.pl.ψ t) :=
    (ReducedSystem.vSt_localized_divFree g η hη T'.xc T'.pl.ψ t hxcs).1.1
  have hVeq : T'.Vlt 1 t = fun z ↦
      ReducedSystem.vSt g η T'.xc T'.pl.ψ t (xc + z) + vOfPsi g (fun y ↦ Φ y * F0 y) (xc + z) := by
    funext z
    change T'.vStS t z + ∑ i ∈ Finset.range 1, T'.pl.uL i t z = _
    rw [Finset.sum_range_one]
    change T'.vSt t (xc + z) + T'.pl.uL 0 t z = _
    have h2 := hu0 (xc + z)
    rw [add_sub_cancel_left] at h2
    rw [hvSt, h2]
  have hVs : ContDiff ℝ ∞ (T'.Vlt 1 t) := by
    rw [hVeq]
    exact (hvsm.comp (contDiff_const.add contDiff_id)).add
        (hv0s.comp (contDiff_const.add contDiff_id))
  set U : Set R2 := {z : R2 | ‖z‖ < g.R₀ / 2 ∧ ‖xc + z‖ < b.ell0 / 2}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt ((continuous_const.add continuous_id).norm) continuous_const)
  have hxU : x ∈ U := by
    obtain ⟨a', b', ha', hb', hab, hxe⟩ := hx
    rw [← hxe, smul_zero, zero_add]
    have hn1 : ‖b' • T'.nodeRel 1 t‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb']
      have hb1 : b' ≤ 1 := by linarith
      calc b' * ‖T'.nodeRel 1 t‖ ≤ 1 * ρ := mul_le_mul hb1 hnrρ (norm_nonneg _) zero_le_one
        _ = ρ := one_mul ρ
    have hn2 : ‖xc + b' • T'.nodeRel 1 t‖ ≤ ρ := by
      have e1 : xc + b' • T'.nodeRel 1 t = a' • xc + b' • T'.node 1 t := by
        have ha1 : a' = 1 - b' := by linarith
        rw [hxc, ha1]; unfold Tower.TowerData.nodeRel
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [e1]
      calc ‖a' • xc + b' • T'.node 1 t‖ ≤ ‖a' • xc‖ + ‖b' • T'.node 1 t‖ := norm_add_le _ _
        _ = a' * ‖xc‖ + b' * ‖T'.node 1 t‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg ha', abs_of_nonneg hb']
        _ ≤ a' * ρ + b' * ρ := add_le_add (mul_le_mul_of_nonneg_left hxcρ ha')
            (mul_le_mul_of_nonneg_left hnρ hb')
        _ = ρ := by rw [← add_mul, hab, one_mul]
    exact ⟨by linarith, by linarith⟩
  have hUr : ∀ z ∈ U, 2 ≤ rc + z 1 := by
    intro z hz
    have hz1 := (abs_le.mp (abs_apply_le_norm z 1)).1
    have hzn : ‖z‖ < g.R₀ / 2 := hz.1
    rw [hrcdef]
    have := (abs_le.mp hxc1).1
    linarith
  have hUR : ∀ z ∈ U, ‖z‖ ≤ g.R₀ := fun z hz ↦ by have h : ‖z‖ < g.R₀ / 2 := hz.1; linarith
  have hball : ∀ z : R2, ‖z‖ < b.ell0 / 2 → F0 z = 1 := by
    intro z hz
    change Pr.f (b.ell0⁻¹ • z) = 1
    apply Pr.hf.eq_one
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ), inv_mul_le_iff₀ hℓ]
    linarith
  have hflat : ∀ y : R2, ‖y‖ < b.ell0 / 2 → F0 y = 1 ∧ ∀ j, pd j F0 y = 0 := by
    intro y hy
    refine ⟨hball y hy, fun j ↦ ?_⟩
    have hev : F0 =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hy)
        (fun z hz ↦ hball z hz)
    change fderiv ℝ F0 y (e j) = 0
    rw [hev.fderiv_eq]; simp
  have hJ0 : ∀ v : R2, (Frame.rotJ v) 0 = -(v 1) := fun v ↦ by simp [Frame.rotJ]
  have hJ1 : ∀ v : R2, (Frame.rotJ v) 1 = v 0 := fun v ↦ by simp [Frame.rotJ]
  have hW : ∀ z ∈ U,
      T'.Vlt 1 t z 0 = -(dψ * rc) * ((rc + z 1)⁻¹ * z 1) +
        -(A * N0 * ξ 1) * ((rc + z 1)⁻¹ * Real.sin (N0 * (inner ℝ ξ z + c₀))) ∧
      T'.Vlt 1 t z 1 = (dψ * rc) * ((rc + z 1)⁻¹ * z 0) +
        (A * N0 * ξ 0) * ((rc + z 1)⁻¹ * Real.sin (N0 * (inner ℝ ξ z + c₀))) := by
    intro z hz
    have hzn : ‖z‖ < g.R₀ / 2 := hz.1
    have hyn : ‖xc + z‖ < b.ell0 / 2 := hz.2
    obtain ⟨hv, -⟩ := row11_Lnode0_ring_aux_vOfPsi g A N0 c₀ ξ xc F0 hF (xc + z)
    have hΨ : (fun y ↦ Φ y * F0 y) = fun y ↦
        A * Real.cos (N0 * (inner ℝ ξ (y - xc) + c₀)) * F0 y := by
      rfl
    obtain ⟨hF1, hFd⟩ := hflat (xc + z) hyn
    have hpg : perpGrad F0 (xc + z) = 0 := by
      unfold perpGrad; rw [hFd 0, hFd 1]; simp
    have hrad : g.rad (xc + z) = rc + z 1 := by
      rw [hrcdef]; change g.r₀ + (xc + z) 1 = _; rw [PiLp.add_apply]; ring
    have hV : T'.Vlt 1 t z = (dψ * (rc / (rc + z 1))) • Frame.rotJ z +
        ((rc + z 1)⁻¹ * (A * N0 * Real.sin (N0 * (inner ℝ ξ z + c₀)))) • Frame.rotJ ξ := by
      rw [hVeq]
      change ReducedSystem.vSt g η T'.xc T'.pl.ψ t (xc + z) +
          vOfPsi g (fun y ↦ Φ y * F0 y) (xc + z) = _
      rw [hform z hzn.le, hΨ, hv, hpg, smul_zero, add_zero, hF1, mul_one, add_sub_cancel_left, hrad]
    rw [hV]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hJ0, hJ1, div_eq_mul_inv]
    constructor <;> ring
  have hmod0 := base_exists_cell_Dlt_s_for_2_aux_model hUo rc N0 c₀ (-(dψ * rc)) (-(A * N0 * ξ 1))
      g.R₀ ξ hξn 1 hR1 hUr hUR
  have hmod1 := base_exists_cell_Dlt_s_for_2_aux_model hUo rc N0 c₀ (dψ * rc) (A * N0 * ξ 0) g.R₀ ξ
      hξn 0 hR1 hUr hUR
  have ha : |dψ * rc| ≤ 2 * g.r₀ := by
    rw [abs_mul, abs_of_pos hrcpos]
    calc |dψ| * rc ≤ 1 * (2 * g.r₀) := mul_le_mul hψd hrcle hrcpos.le zero_le_one
      _ = 2 * g.r₀ := one_mul _
  have hAN : |A * N0| ≤ C₂ := by
    rw [hA]
    refine (base_exists_cell_Dlt_s_for_2_aux_amp _ _ _ hN01 hr₀.le).trans ?_
    rw [hC₂]
    exact mul_le_mul_of_nonneg_right hΩ hr₀.le
  have hξj : ∀ j : Fin 2, |ξ j| ≤ 1 := fun j ↦ (abs_apply_le_norm ξ j).trans hξn.le
  have hc' : ∀ j : Fin 2, |A * N0 * ξ j| ≤ C₂ := fun j ↦ by
    rw [abs_mul]
    calc |A * N0| * |ξ j| ≤ C₂ * 1 := mul_le_mul hAN (hξj j) (abs_nonneg _)
          (by rw [hC₂]; positivity)
      _ = C₂ := mul_one _
  have hbound : ∀ (a c' : ℝ), |a| ≤ 2 * g.r₀ → |c'| ≤ C₂ →
      |a| * (4 * g.R₀) + |c'| * (4 * (1 + N0 ^ 2)) ≤ M := by
    intro a c' ha' hc''
    rw [hM, ← hN0eq]
    have h1 : |a| * (4 * g.R₀) ≤ 2 * g.r₀ * (4 * g.R₀) :=
      mul_le_mul_of_nonneg_right ha' (by positivity)
    have h2 : |c'| * (4 * (1 + N0 ^ 2)) ≤ C₂ * (4 * (1 + N0 ^ 2)) :=
      mul_le_mul_of_nonneg_right hc'' (by positivity)
    linarith
  have hV3 : ContDiffOn ℝ 3 (T'.Vlt 1 t) U := (hVs.of_le (by norm_cast)).contDiffOn
  have hsec : ∀ i j l : Fin 2, |fderiv ℝ (fun x ↦ fderiv ℝ (fun x' ↦ T'.Vlt 1 t x' i) x (e j)) x
      (e l)| ≤ M := by
    intro i j l
    change |pd l (pd j (fun x' ↦ T'.Vlt 1 t x' i)) x| ≤ M
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [base_exists_cell_Dlt_s_for_2_aux_pd2_congr hUo (fun z hz ↦ (hW z hz).1) hxU j l]
      refine (hmod0.2 x hxU j l).trans (hbound _ _ ?_ ?_)
      · rw [abs_neg]; exact ha
      · rw [abs_neg]; exact hc' 1
    · rw [base_exists_cell_Dlt_s_for_2_aux_pd2_congr hUo (fun z hz ↦ (hW z hz).2) hxU j l]
      exact (hmod1.2 x hxU j l).trans (hbound _ _ ha (hc' 0))
  refine ⟨(hV3.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hxU),
    ((hV3.fderiv_of_isOpen (m := 2) hUo (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hUo.mem_nhds hxU),
    olderBackground_C2_near_site_aux_opnorm2 hUo hxU hV3 hM0 hsec⟩

/-- First cell condition of the base run: the planar gradient `Dlt 1` and the node background
gradient of layer 1 differ by at most `K_D ρ`. -/
theorem base_exists_cell_Dlt (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (N₀ A₀ : ℝ) :
    ∃ KD : ℝ, 0 ≤ KD ∧ ∀ (p : Tower.BaseParams), p.N0 = N₀ → p.A0 = A₀ → b.kapC * p.A0 = 1e5 →
    Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 →
    3e4 ≤ p.N0 * g.r₀ → 2 ≤ p.firstFreeLength → ∀ (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
    ∀ (μδ ρ κδ Kφ : ℝ),
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      ∀ t ∈ Icc 0 t₁, ‖T'.pl.Dlt 1 t - (T'.nbg 1 t₁).D t‖ ≤ KD * ρ := by
  obtain ⟨Sd, hSd0, hH⟩ := base_exists_cell_Dlt_s_for_2_aux_hess g Pr Kop hK χ₀ hχ η hη Cg b N₀ A₀
  refine ⟨Sd, hSd0, ?_⟩
  intro p hN0 hA0 hnorm _ _ _ T₀ Λ₁ hT₀ μδ ρ κδ Kφ T' c t₁ hfacts t ht
  have hC2 := hH p hN0 hA0 hnorm T₀ Λ₁ hT₀ μδ ρ κδ Kφ T' c t₁ hfacts t ht
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hfacts.pre.baseOK.t_zero
  have hst := nbg_D_le_along_run_aux_steerJet Kop hK χ₀ hχ η b T₀ T' 0 c (1 / 80) _ _ t₁
      hfacts.pre.run hfacts.pre.regular t ht
  have hdiff : ∀ i < 1, DifferentiableAt ℝ (T'.pl.uL i t) 0 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    have hV := (hC2 0 (left_mem_segment _ _ _)).1
    have h : T'.pl.uL 0 t = fun x ↦ T'.Vlt 1 t x - T'.vStS t x := by
      funext x; simp [Tower.TowerData.Vlt]
    rw [h]; exact hV.sub hst.differentiableAt
  obtain ⟨E, hE, hEn⟩ := K0f'_nbg_D_eq_Dlt T' 1 t₁ t (by rw [htIn]; exact ht.1) ht.2
      hst hdiff Sd hC2
  obtain ⟨-, -, -, -, hnr, -⟩ := hfacts.pre.conf t ht
  rw [hE, sub_add_cancel_left, norm_neg]
  exact hEn.trans (mul_le_mul_of_nonneg_left hnr hSd0)

/-- A function equal near 0 to the constant `a` has every jet at 0 of norm at most `|a|`. -/
private theorem base_exists_cell_bgjets1_s_asm_4_aux_jet_const {f : R2 → ℝ} {a : ℝ}
    (h : f =ᶠ[𝓝 0] fun _ ↦ a) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f 0‖ ≤ |a| := by
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
  cases n with
  | zero => simp
  | succ k => rw [iteratedFDeriv_succ_const]; simp

/-- Every jet of the constant function `a` has norm at most `|a|`. -/
private theorem base_exists_cell_bgjets1_s_asm_4_aux_jet_const' (a : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun _ : R2 ↦ a) 0‖ ≤ |a| :=
  base_exists_cell_bgjets1_s_asm_4_aux_jet_const (Filter.Eventually.of_forall fun _ ↦ rfl) n

/-- Core of the background jet cell: the jets of `Wlt 1`, `GamFlat 1` and `Vtil 1` at the centre are
at most the steering and base layer jet constants, plus `Γ̄₀`, plus the speed bound of the
centre. -/
private theorem base_exists_cell_bgjets1_s_asm_4_aux_core (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg Cd : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (μδ ρ κδ Kφ : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 ^ 2) →
      ∀ u ∈ Icc (T'.pl.tIn 1) t₁, ∀ n ≤ (T'.pl.P 1).M,
      ContDiff ℝ n (T'.Wlt 1 u) ∧ ContDiff ℝ n (T'.GamFlat 1 u) ∧
      (∀ i : Fin 2, ContDiff ℝ n (fun x ↦ T'.Vtil 1 u x i)) ∧
      ‖iteratedFDeriv ℝ n (T'.Wlt 1 u) 0‖ ≤
        steerSiteJetsConst g η hη (T'.pl.P 1).M + baseLayerSiteJetsConst g Pr b p.N0 p.A0
          (T'.pl.P 1).M ∧
      ‖iteratedFDeriv ℝ n (T'.GamFlat 1 u) 0‖ ≤
        b.Gbar0 + baseLayerSiteJetsConst g Pr b p.N0 p.A0 (T'.pl.P 1).M ∧
      ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T'.Vtil 1 u x i) 0‖ ≤
        steerSiteJetsConst g η hη (T'.pl.P 1).M + baseLayerSiteJetsConst g Pr b p.N0 p.A0
          (T'.pl.P 1).M + 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 ^ 2 := by
  intro T' c t₁ hfacts hspeed u hu n hn
  have hB' := hfacts.pre.baseOK
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hB'.t_zero
  have hu0 : u ∈ Icc 0 t₁ := by rw [htIn] at hu; exact hu
  obtain ⟨-, hxcρ, -, -, -, -⟩ := hfacts.pre.conf u hu0
  have hcore := hfacts.pre.core
  have hℓ := b.ell0_pos
  have hℓR := b.ell0_le
  have hRr := g.R₀_le
  have hxcℓ : ‖T'.xc u‖ ≤ b.ell0 / 4 := hxcρ.trans (hcore.trans (min_le_left _ _))
  have hxcs : ‖T'.xc u‖ ≤ min (g.R₀ / 4) (g.r₀ / 2) := le_min (by linarith) (by linarith)
  have hdψ : |deriv T'.pl.ψ u| ≤ 1 := (hfacts.dpsi_le u hu0).2
  have hbase : T'.pl.base = p := by rw [hfacts.pre.run.1.pl.base, hT₀.base]
  have hOm : |T'.pl.Om0 u| ≤ 33 / 10 * Real.sqrt 1e5 := by
    have h := hfacts.om0_le u hu0
    rwa [hbase, hnorm] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsteer, -, -, -⟩ := id hfacts.pre.run
  have hSt : T'.SteerAlongRun η t₁ := hsteer
  obtain ⟨-, hStEq⟩ := hSt
  have hvSt : T'.vSt u = ReducedSystem.vSt g η T'.xc T'.pl.ψ u := (hStEq u hu0).1
  have homSt : T'.omSt u = vorPhi (ReducedSystem.vSt g η T'.xc T'.pl.ψ u) := (hStEq u hu0).2.1
  obtain ⟨hCst0, hst⟩ := steerSiteJetsConst_spec g η hη (T'.pl.P 1).M
  obtain ⟨hcdωst, hcdvst, hjωst, hjvst⟩ := hst T'.xc T'.pl.ψ u hxcs hdψ n hn
  set xc : R2 := T'.xc u with hxcdef
  set ξ : R2 := T'.pl.xiN 0 u with hξdef
  set cφ : ℝ := T'.basePhaseOff u
  set Om : ℝ := T'.pl.Om0 u
  set Ψ0 : R2 → ℝ := fun y ↦ Om / p.N0 ^ 2 * g.r₀ * Real.cos (p.N0 * (inner ℝ ξ (y - xc) + cφ)) *
      Pr.f (b.ell0⁻¹ • y)
    with hΨ0
  have hξ1 : ‖ξ‖ = 1 := by
    rw [hξdef]; simp [Tower.TowerData.xiN,
        BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2]
  obtain ⟨hCJ0, hJ⟩ := baseLayerSiteJetsConst_spec g Pr b p.N0 p.A0 (T'.pl.P 1).M
  obtain ⟨hcdθ, hcdω, hcdu, hjθ, hjω, hju⟩ := hJ xc ξ cφ Om hxcℓ hξ1 hOm n hn
  have hL0 := hB'.layer0 u hu0.1
  have hθfun : T'.pl.θL 0 u = fun x ↦
      -(p.A0 / p.N0) * Real.sin (p.N0 * (inner ℝ ξ x + cφ)) * Pr.f (b.ell0⁻¹ • (xc + x)) := by
    funext x
    have h := hL0.1 (xc + x)
    simp only [hxcdef, add_sub_cancel_left] at h
    rw [hxcdef, h, hbase]
    rfl
  have hωfun : T'.pl.omL 0 u = fun x ↦ -(g.rad (xc + x))⁻¹ * opL g Ψ0 (xc + x) := by
    funext x
    have h := hL0.2.2 (xc + x)
    simp only [hxcdef, add_sub_cancel_left] at h
    rw [hxcdef, h, hΨ0, hbase]
  have hufun : ∀ i : Fin 2, (fun x ↦ T'.pl.uL 0 u x i) = fun x ↦ vOfPsi g Ψ0 (xc + x) i := by
    intro i; funext x
    have h := hL0.2.1 (xc + x)
    simp only [hxcdef, add_sub_cancel_left] at h
    rw [hxcdef, h, hΨ0, hbase]
  have hGfun : T'.GamBarS u = fun x ↦ b.GamBar (xc + x) := by
    funext x; change T'.GamBar (T'.xc u + x) = _; rw [hB'.GamBar_eq]
  have hGev : T'.GamBarS u =ᶠ[𝓝 0] fun _ ↦ b.Gbar0 := by
    rw [hGfun]
    have hpos : 0 < g.R₀ / 2 - ‖xc‖ := by linarith
    filter_upwards [Metric.ball_mem_nhds (0 : R2) hpos] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hn : ‖xc + x‖ ≤ g.R₀ / 2 := by have := norm_add_le xc x; linarith
    change b.Gbar0 * b.η ‖xc + x‖ = b.Gbar0
    rw [b.η_one _ hn, mul_one]
  have hGcd : ContDiff ℝ n (T'.GamBarS u) := by
    rw [hGfun, ← hB'.GamBar_eq]
    exact (hfacts.pre.regular.gamBar.comp (contDiff_const.add contDiff_id)).of_le
        (by exact_mod_cast le_top)
  have hGjet : ‖iteratedFDeriv ℝ n (T'.GamBarS u) 0‖ ≤ b.Gbar0 := by
    have h := base_exists_cell_bgjets1_s_asm_4_aux_jet_const hGev n
    rwa [abs_of_pos b.Gbar0_pos] at h
  have hV0 : 0 ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 ^ 2 :=
    le_trans (norm_nonneg _) (hspeed u hu0)
  set Cst := steerSiteJetsConst g η hη (T'.pl.P 1).M
  set CJ := baseLayerSiteJetsConst g Pr b p.N0 p.A0 (T'.pl.P 1).M
  set Vc := 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 ^ 2
  have hWfun : T'.Wlt 1 u = (fun x ↦ vorPhi (ReducedSystem.vSt g η T'.xc T'.pl.ψ u) (T'.xc u + x)) +
      fun x ↦ -(g.rad (xc + x))⁻¹ * opL g Ψ0 (xc + x) := by
    funext x
    change T'.omStS u x + ∑ i ∈ Finset.range 1, T'.pl.omL i u x = _
    rw [Finset.sum_range_one, hωfun]
    change T'.omSt u (T'.xc u + x) + _ = _
    rw [homSt]; rfl
  have hWcd : ContDiff ℝ n (T'.Wlt 1 u) := by rw [hWfun]; exact hcdωst.add hcdω
  have hWjet : ‖iteratedFDeriv ℝ n (T'.Wlt 1 u) 0‖ ≤ Cst + CJ := by
    rw [hWfun, iteratedFDeriv_add_apply hcdωst.contDiffAt hcdω.contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add hjωst hjω)
  have hΓfun : T'.GamFlat 1 u = T'.GamBarS u + fun x ↦
      -(p.A0 / p.N0) * Real.sin (p.N0 * (inner ℝ ξ x + cφ)) * Pr.f (b.ell0⁻¹ • (xc + x)) := by
    funext x
    change T'.GamBarS u x + ∑ i ∈ Finset.range 1, T'.pl.θL i u x = _
    rw [Finset.sum_range_one, hθfun]; rfl
  have hΓcd : ContDiff ℝ n (T'.GamFlat 1 u) := by rw [hΓfun]; exact hGcd.add hcdθ
  have hΓjet : ‖iteratedFDeriv ℝ n (T'.GamFlat 1 u) 0‖ ≤ b.Gbar0 + CJ := by
    rw [hΓfun, iteratedFDeriv_add_apply hGcd.contDiffAt hcdθ.contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add hGjet hjθ)
  have hVfun : ∀ i : Fin 2, (fun x ↦ T'.Vtil 1 u x i) =
      ((fun x ↦ ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + x) i) +
      fun x ↦ vOfPsi g Ψ0 (xc + x) i) + fun _ ↦ -(T'.xcDot u i) := by
    intro i; funext x
    change (T'.Vlt 1 u x - T'.xcDot u) i = _
    have hV : T'.Vlt 1 u x = T'.vSt u (T'.xc u + x) + T'.pl.uL 0 u x := by
      change T'.vStS u x + ∑ i ∈ Finset.range 1, T'.pl.uL i u x = _
      rw [Finset.sum_range_one]; rfl
    rw [hV, hvSt, PiLp.sub_apply, PiLp.add_apply]
    have hu' := congrFun (hufun i) x
    simp only at hu'
    simp only [Pi.add_apply, hu']
    ring
  have hVcd : ∀ i : Fin 2, ContDiff ℝ n (fun x ↦ T'.Vtil 1 u x i) := fun i ↦ by
    rw [hVfun i]; exact ((hcdvst i).add (hcdu i)).add contDiff_const
  have hVjet : ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T'.Vtil 1 u x i) 0‖ ≤ Cst + CJ + Vc := by
    intro i
    have h1 :
        ContDiff ℝ n ((fun x ↦ ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + x) i) + fun x ↦
        vOfPsi g Ψ0 (xc + x) i) :=
      (hcdvst i).add (hcdu i)
    rw [hVfun i, iteratedFDeriv_add_apply h1.contDiffAt contDiff_const.contDiffAt,
      iteratedFDeriv_add_apply (hcdvst i).contDiffAt (hcdu i).contDiffAt]
    have hc : ‖iteratedFDeriv ℝ n (fun _ : R2 ↦ -(T'.xcDot u i)) 0‖ ≤ Vc :=
      (base_exists_cell_bgjets1_s_asm_4_aux_jet_const' _ n).trans
        ((abs_neg _).le.trans ((abs_apply_le_norm _ i).trans (hspeed u hu0)))
    exact (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (hjvst i) (hju i))) hc)
  exact ⟨hWcd, hΓcd, hVcd, hWjet, hΓjet, hVjet⟩

/-- Second cell condition of the base run: the background of layer 1 has jets of order `n ≤ M` at
the centre at most `2^n P^(n+1)`, and `|Vtil 1 (0)| ≤ P + 2 (log N₁)²`. -/
theorem base_exists_cell_bgjets1 (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg Cr Cd : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (μδ ρ κδ Kφ : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      steerSiteJetsConst g η hη (T'.pl.P 1).M + baseLayerSiteJetsConst g Pr b p.N0 p.A0
        (T'.pl.P 1).M + b.Gbar0
        + 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 ^ 2 ≤ T'.gaugeL Cr 1 →
      1 ≤ T'.gaugeL Cr 1 →
      (∀ u ∈ Icc 0 t₁, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 ^ 2) →
      ∀ u ∈ Icc (T'.pl.tIn 1) t₁, ∀ n ≤ (T'.pl.P 1).M,
      ‖iteratedFDeriv ℝ n (T'.GamFlat 1 u) 0‖ ≤ 2 ^ n * T'.gaugeL Cr 1 ^ (n + 1) ∧
      ‖iteratedFDeriv ℝ n (T'.Wlt 1 u) 0‖ ≤ 2 ^ n * T'.gaugeL Cr 1 ^ (n + 1) ∧
      (1 ≤ n → ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T'.Vtil 1 u x i) 0‖ ≤
        2 ^ n * T'.gaugeL Cr 1 ^ (n + 1)) ∧
      (∀ i : Fin 2, |T'.Vtil 1 u 0 i| ≤ T'.gaugeL Cr 1 + 2 * Real.log (T'.pl.N 1) ^ 2) := by
  intro T' c t₁ hfacts hbgJ hG1 hspeed u hu n hn
  have hcore := base_exists_cell_bgjets1_s_asm_4_aux_core g Pr Kop hK χ₀ hχ η hη Cg Cd b p
      hnorm T₀ Λ₁ hT₀
    μδ ρ κδ Kφ T' c t₁ hfacts hspeed u hu
  obtain ⟨-, -, -, hW, hΓ, hV⟩ := hcore n hn
  obtain ⟨-, -, -, -, -, hV0⟩ := hcore 0 (Nat.zero_le _)
  have hG0 : 0 ≤ T'.gaugeL Cr 1 := zero_le_one.trans hG1
  have hCst0 := (steerSiteJetsConst_spec g η hη (T'.pl.P 1).M).1
  have hCJ0 := (baseLayerSiteJetsConst_spec g Pr b p.N0 p.A0 (T'.pl.P 1).M).1
  have hGb0 := b.Gbar0_pos.le
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hfacts.pre.baseOK.t_zero
  have hV00 : 0 ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 ^ 2 :=
    le_trans (norm_nonneg _) (hspeed u (by rw [htIn] at hu; exact hu))
  have hGn : T'.gaugeL Cr 1 ≤ 2 ^ n * T'.gaugeL Cr 1 ^ (n + 1) :=
    calc T'.gaugeL Cr 1 = T'.gaugeL Cr 1 ^ 1 := (pow_one _).symm
      _ ≤ T'.gaugeL Cr 1 ^ (n + 1) := pow_le_pow_right₀ hG1 (by omega)
      _ = 1 * T'.gaugeL Cr 1 ^ (n + 1) := (one_mul _).symm
      _ ≤ 2 ^ n * T'.gaugeL Cr 1 ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (pow_nonneg hG0 _)
  have hL2 : 0 ≤ 2 * Real.log (T'.pl.N 1) ^ 2 := by positivity
  refine ⟨?_, ?_, fun _ i ↦ ?_, fun i ↦ ?_⟩
  · linarith [hΓ]
  · linarith [hW]
  · linarith [hV i]
  · have h0 : |T'.Vtil 1 u 0 i| = ‖iteratedFDeriv ℝ 0 (fun x ↦ T'.Vtil 1 u x i) 0‖ := by norm_num
    rw [h0]; linarith [hV0 i]

/-- Third cell condition of the base run: the velocity of layer 1 is Lipschitz near the centre in
the form of `stage_nodeVel_lipschitz_ring`, with an explicit shear amplitude. -/
theorem base_exists_cell_vlip1 (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg Cr : ℝ → ℝ) (hCr0 : 0 ≤ Cr (1 / 80)) (b : RingBaseParams g)
    (T₀ : TowerData g b.kapC Pr) (μδ ρ κδ Kφ : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).stagePDE T' Cr 1 t₁ →
      NvlNthrRingOf g Kop hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ ≤ T'.pl.N 1 →
      ∀ R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 t₁), T'.IsKinOnRing 1 t₁ R →
      (∀ u ∈ Icc (T'.pl.tIn 1) t₁, ∀ x : R2, T'.pl.uL 1 u x =
        Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) ∧
        (∀ u ∈ Icc (T'.pl.tIn 1) t₁, ‖Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u 0‖ ≤
          NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ * Real.log (T'.pl.N 1) ^
            NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ *
            6 * (T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) * T'.pl.N 1 ^
              (-2 + 3 / 2 * (T'.pl.P 1).β)) ∧
        (∀ u ∈ Icc (T'.pl.tIn 1) t₁, ∀ δ : R2, ‖δ‖ ≤ T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) →
          |inner ℝ ((‖R.xi (T'.pl.P 1).N u‖)⁻¹ • R.xi (T'.pl.P 1).N u)
            (Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u δ)| ≤
          NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ * Real.log (T'.pl.N 1) ^
              NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ *
            6 * (T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) * T'.pl.N 1 ^
              (-2 + (T'.pl.P 1).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T'.pl.tIn 1) t₁, |ωk1 u| ≤
              6 * (T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) * T'.pl.N 1 ^
              ((T'.pl.P 1).β / 2) *
            (NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ * Real.log (T'.pl.N 1) ^
              NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T'.pl.tIn 1) t₁, ∀ δ : R2, ‖δ‖ ≤ T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) →
            ‖Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u δ -
              Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi 1 u)))
                  (Layer.perp (Tower.unitVec (T'.pl.xi 1 u))) δ‖ ≤
              6 * (T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) *
                (NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ *
                  Real.log (T'.pl.N 1) ^ NvlCRingOf g Kop hK Pr (T'.pl.P 1).β
                  (Cr (T'.pl.P 1).β) χ₀ hχ) *
                (T'.pl.N 1 ^ (-(3 / 2 * (T'.pl.P 1).β)) * ‖δ‖ +
                  T'.pl.N 1 ^ (1 + (T'.pl.P 1).β / 2) * ‖δ‖ ^ 2))) := by
  intro T' c t₁ hfacts hpde hthrN R' hKin'
  classical
  obtain ⟨R, hKin, hAmp, Kc, hRec, -, -⟩ := hpde
  have hβ : (T'.pl.P 1).β = 1 / 80 := hfacts.pre.baseOK.beta1
  have hNm : T'.pl.N 1 = (T'.pl.P 1).N := by rfl
  have hNpos : 0 < (T'.pl.P 1).N := (T'.pl.P 1).N_pos
  have hCr : 0 ≤ Cr (T'.pl.P 1).β := by rw [hβ]; exact hCr0
  have hCrm : max (Cr (T'.pl.P 1).β) 0 = Cr (T'.pl.P 1).β := max_eq_left hCr
  have hGL : T'.gaugeL Cr 1 = (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0) := by rw [hCrm]; rfl
  have hthr' : NvlNthrRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ ≤
      (T'.pl.P 1).N := by
    grind
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Layer.vLayer_nodeLip_struct_ring g Kop hK Pr (T'.pl.P 1).β (max (Cr (T'.pl.P 1).β) 0)
      (le_max_right (Cr (T'.pl.P 1).β) 0) χ₀ hχ))
  have h := hspec (T'.pl.P 1) rfl hthr' R Kc (T'.pl.N (1 - 1))
    (Layer.targets_ring_s_cyl_8_aux_recipeMono _ R Kc _ (le_max_left _ 0) hRec) hAmp
  have hcong := layerR_congr_of_isKinOnRing Kop T' 1 t₁ (T'.pl.N (1 - 1)) χ₀ R R' hKin hKin'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := id hfacts.pre.run
  obtain ⟨R₀, hKin₀, -, -, hu₀, -⟩ := hreal 1 le_rfl le_rfl
  have hcong₀ := layerR_congr_of_isKinOnRing Kop T' 1 t₁ (T'.pl.N (1 - 1)) χ₀ R₀ R' hKin₀ hKin'
  set NC : ℝ := NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ
  have hsplit : (T'.pl.P 1).N ^ (T'.pl.P 1).β =
      (T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu x
    rw [hu₀ u hu x]
    exact (hcong₀ u hu (x - T'.nodeRel 1 u)).2.2.1
  · intro u hu
    have hu' : u ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ := hu
    obtain ⟨ha, hr2, -, -⟩ := h u hu'
    rw [← (hcong u hu 0).2.2.1]
    refine hr2.trans ?_
    have hx0 : 0 ≤ NC * Real.log (T'.pl.P 1).N ^ NC *
        ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) :=
      (abs_nonneg _).trans ha
    rw [hNm, hGL]
    have e1 : (T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N ^ (-2 + (T'.pl.P 1).β) =
        (T'.pl.P 1).N ^ (-2 + 3 / 2 * (T'.pl.P 1).β) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have hN0 : 0 ≤ (T'.pl.P 1).N ^ (-2 + (T'.pl.P 1).β) := Real.rpow_nonneg hNpos.le _
    calc NC * Real.log (T'.pl.P 1).N ^ NC *
          ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) *
          (T'.pl.P 1).N ^ (-2 + (T'.pl.P 1).β)
        ≤ 6 * (NC * Real.log (T'.pl.P 1).N ^ NC *
          ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0))) *
          (T'.pl.P 1).N ^ (-2 + (T'.pl.P 1).β) := by
          apply mul_le_mul_of_nonneg_right _ hN0; linarith
      _ = NC * Real.log (T'.pl.P 1).N ^ NC * 6 *
          ((T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) *
          ((T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N ^ (-2 + (T'.pl.P 1).β)) := by
            rw [hsplit]; ring
      _ = _ := by rw [e1]
  · intro u hu δ hδ
    have hu' : u ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ := hu
    obtain ⟨ha, -, hr3, -⟩ := h u hu'
    rw [hNm] at hδ
    have hxiR : R'.xi (T'.pl.P 1).N u = R.xi (T'.pl.P 1).N u := by
      change (T'.pl.P 1).N • R'.xiN u = (T'.pl.P 1).N • R.xiN u
      rw [← hKin'.xiN_eq u hu, ← hKin.xiN_eq u hu]
    rw [← (hcong u hu δ).2.2.1, hxiR]
    refine (hr3 δ hδ).trans ?_
    have hx0 : 0 ≤ NC * Real.log (T'.pl.P 1).N ^ NC *
        ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) :=
      (abs_nonneg _).trans ha
    rw [hNm, hGL]
    have e1 : (T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N ^ (-2 : ℝ) =
        (T'.pl.P 1).N ^ (-2 + (T'.pl.P 1).β / 2) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have hN0 : 0 ≤ (T'.pl.P 1).N ^ (-2 : ℝ) := Real.rpow_nonneg hNpos.le _
    calc NC * Real.log (T'.pl.P 1).N ^ NC *
          ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) *
          (T'.pl.P 1).N ^ (-2 : ℝ)
        ≤ 6 * (NC * Real.log (T'.pl.P 1).N ^ NC *
          ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0))) *
          (T'.pl.P 1).N ^ (-2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hN0; linarith
      _ = NC * Real.log (T'.pl.P 1).N ^ NC * 6 *
          ((T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) *
          ((T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N ^ (-2 : ℝ)) := by rw [hsplit]; ring
      _ = _ := by rw [e1]
  · refine ⟨fun u ↦
        -(R.Omega (T'.pl.P 1).N (Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N (1 - 1)))
          (T'.pl.P 1).thetaSeed u), ?_, ?_⟩
    · intro u hu
      have hu' : u ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ := hu
      obtain ⟨ha, -, -, -⟩ := h u hu'
      rw [abs_neg]
      refine ha.trans ?_
      have hx0 : 0 ≤ NC * Real.log (T'.pl.P 1).N ^ NC *
          ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) :=
        (abs_nonneg _).trans ha
      rw [hNm, hGL]
      calc NC * Real.log (T'.pl.P 1).N ^ NC * ((T'.pl.P 1).N ^ (T'.pl.P 1).β *
          (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0))
          ≤ 6 * (NC * Real.log (T'.pl.P 1).N ^ NC *
            ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0))) := by
            linarith
        _ = 6 * ((T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) *
            (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) * (T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) *
              (NC * Real.log (T'.pl.P 1).N ^ NC) := by rw [hsplit]; ring
    · intro u hu δ hδ
      have hu' : u ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ := hu
      obtain ⟨-, -, -, hb⟩ := h u hu'
      rw [hNm] at hδ
      have hb' := hb δ hδ
      have hxiN : T'.pl.xiN 1 u = R.xiN u := hKin.xiN_eq u hu
      have hxi : T'.pl.xi 1 u = R.xi (T'.pl.P 1).N u := by
        change T'.pl.N 1 • T'.pl.xiN 1 u = (T'.pl.P 1).N • R.xiN u
        rw [hNm, hxiN]
      have hT : ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi 1 u)))
          (Layer.perp (Tower.unitVec (T'.pl.xi 1 u))) =
          Layer.shearCLM (R.xi (T'.pl.P 1).N u) := by
        rw [← hxi]; unfold Tower.unitVec; exact (Layer.shearCLM_eq_smulRight_ring _).symm
      have hv : ∀ x, Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N (1 - 1)) χ₀ u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R' (T'.pl.N (1 - 1)) χ₀ u x :=
        fun x ↦ (hcong u hu x).2.2.1
      rw [← hv δ, ← hv 0, hT, neg_smul, sub_neg_eq_add]
      refine hb'.trans ?_
      rw [hNm, hGL]
      have e1 : (T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N ^ (-(2 * (T'.pl.P 1).β)) =
          (T'.pl.P 1).N ^ (-(3 / 2 * (T'.pl.P 1).β)) := by
        rw [← Real.rpow_add hNpos]; ring_nf
      have e2 : (T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N =
          (T'.pl.P 1).N ^ (1 + (T'.pl.P 1).β / 2) := by
        conv_lhs => rw [show (T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N =
            (T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N ^ (1 : ℝ) by
          rw [Real.rpow_one]]
        rw [← Real.rpow_add hNpos]; ring_nf
      have hy0 : 0 ≤ NC * Real.log (T'.pl.P 1).N ^ NC *
          ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) *
          ((T'.pl.P 1).N ^ (-(2 * (T'.pl.P 1).β)) * ‖δ‖ + (T'.pl.P 1).N * ‖δ‖ ^ 2) :=
            (norm_nonneg _).trans hb'
      calc NC * Real.log (T'.pl.P 1).N ^ NC *
            ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) *
            ((T'.pl.P 1).N ^ (-(2 * (T'.pl.P 1).β)) * ‖δ‖ + (T'.pl.P 1).N * ‖δ‖ ^ 2)
          ≤ 6 * (NC * Real.log (T'.pl.P 1).N ^ NC *
            ((T'.pl.P 1).N ^ (T'.pl.P 1).β * (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) *
            ((T'.pl.P 1).N ^ (-(2 * (T'.pl.P 1).β)) * ‖δ‖ + (T'.pl.P 1).N * ‖δ‖ ^ 2)) := by linarith
        _ = 6 * ((T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) *
            (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) * (NC * Real.log (T'.pl.P 1).N ^ NC) *
            (((T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N ^ (-(2 * (T'.pl.P 1).β))) * ‖δ‖ +
              ((T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) * (T'.pl.P 1).N) * ‖δ‖ ^
                2) := by rw [hsplit]; ring
        _ = 6 * ((T'.pl.P 1).N ^ ((T'.pl.P 1).β / 2) *
            (T'.pl.P 1).gauge (max (Cr (T'.pl.P 1).β) 0)) * (NC * Real.log (T'.pl.P 1).N ^ NC) *
            ((T'.pl.P 1).N ^ (-(3 / 2 * (T'.pl.P 1).β)) * ‖δ‖ +
              (T'.pl.P 1).N ^ (1 + (T'.pl.P 1).β / 2) * ‖δ‖ ^ 2) := by rw [e1, e2]

end EulerBlowup.Ring.Tower
