/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.StageStep.WindowKit
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.Window.Kinematics
public import BoussinesqBlowup.Fan.GapPerturbed
public import BoussinesqBlowup.TowerEstimates.Reduced

/-!
# The free window and the gain of the child

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `window_gain_lower_of_bands_aux1`: The comparison step of `window_gain_lower_of_bands`: along a
  sweep of `Z` from `-1` to `1` with the rate band, the amplitude pair `(G, W)` grows at least as
  fast as the solution with the lowest coefficients.
* `window_gain_lower_of_bands`: An abstract growth bound.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The comparison step of `window_gain_lower_of_bands`: along a sweep of `Z` from `-1` to `1` with
the rate band, the amplitude pair `(G, W)` grows at least as fast as the solution with the lowest
coefficients. -/
theorem window_gain_lower_of_bands_aux1 (G W Z P Q ζ : ℝ → ℝ) (t0 tD σk ωm ωp μm μp νm νp : ℝ)
    (hσ : 0 < σk) (ht : t0 < tD)
    (hcG : ContinuousOn G (Icc t0 tD)) (hcW : ContinuousOn W (Icc t0 tD))
    (hcZ : ContinuousOn Z (Icc t0 tD))
    (hdZ : ∀ t ∈ Ioo t0 tD, HasDerivAt Z (ζ t) t)
    (hdG : ∀ t ∈ Ioo t0 tD, HasDerivAt G (P t * W t) t)
    (hdW : ∀ t ∈ Ioo t0 tD, HasDerivAt W (Q t * G t) t)
    (hband : ∀ t ∈ Ioo t0 tD, ωm * σk ≤ ζ t ∧ ζ t ≤ ωp * σk)
    (hfeed : ∀ t ∈ Ioo t0 tD, (1 - μm) * σk ≤ P t * (1 + Z t ^ 2) ∧
      P t * (1 + Z t ^ 2) ≤ (1 + μp) * σk)
    (htorque : ∀ t ∈ Ioo t0 tD, (1 - νm) * σk ≤ Q t ∧ Q t ≤ (1 + νp) * σk)
    (hωm : 0 < ωm) (hμm : 0 ≤ μm ∧ μm < 1) (hμp : 0 ≤ μp) (hνm : 0 ≤ νm) (hνp : 0 ≤ νp)
    (hZ0 : Z t0 = -1) (hZ1 : Z tD = 1) :
    Fan.GapWindowPert (fun τ ↦ ζ (t0 + τ / σk) / σk) (fun τ ↦ P (t0 + τ / σk) / σk)
      (fun τ ↦ Q (t0 + τ / σk) / σk) (fun τ ↦ Z (t0 + τ / σk)) (fun τ ↦ G (t0 + τ / σk))
      (fun τ ↦ W (t0 + τ / σk)) 1 ωm ωp μm μp νm νp (σk * (tD - t0)) := by
  set φ : ℝ → ℝ := fun τ ↦ t0 + τ / σk with hφ
  have hφd : ∀ τ, HasDerivAt φ (1 / σk) τ := fun τ ↦ by cas
  have hφc : Continuous φ := by rw [hφ]; fun_prop
  have hφIcc : MapsTo φ (Icc 0 (σk * (tD - t0))) (Icc t0 tD) := by
    intro τ hτ
    simp only [hφ, mem_Icc] at hτ ⊢
    constructor
    · have : 0 ≤ τ / σk := div_nonneg hτ.1 hσ.le; linarith
    · have : τ / σk ≤ tD - t0 := by rw [div_le_iff₀ hσ]; linarith
      linarith
  have hφIoo : ∀ τ ∈ Ioo 0 (σk * (tD - t0)), φ τ ∈ Ioo t0 tD := by
    intro τ hτ
    simp only [hφ, mem_Ioo] at hτ ⊢
    constructor
    · have : 0 < τ / σk := div_pos hτ.1 hσ; linarith
    · have : τ / σk < tD - t0 := by rw [div_lt_iff₀ hσ]; linarith
      linarith
  refine
    { X_pos := one_pos
      T_pos := mul_pos hσ (by linarith)
      solves :=
        { cont_z := hcZ.comp hφc.continuousOn hφIcc
          cont_Θ := hcG.comp hφc.continuousOn hφIcc
          cont_W := hcW.comp hφc.continuousOn hφIcc
          dz := fun τ hτ ↦ by
            have h := (hdZ (φ τ) (hφIoo τ hτ)).comp τ (hφd τ)
            exact h.congr_deriv (by rw [hφ]; field_simp)
          dΘ := fun τ hτ ↦ by
            have h := (hdG (φ τ) (hφIoo τ hτ)).comp τ (hφd τ)
            exact h.congr_deriv (by rw [hφ]; field_simp)
          dW := fun τ hτ ↦ by
            have h := (hdW (φ τ) (hφIoo τ hτ)).comp τ (hφd τ)
            exact h.congr_deriv (by rw [hφ]; field_simp) }
      Ωm_pos := hωm
      band := fun τ hτ ↦ by
        obtain ⟨h1, h2⟩ := hband (φ τ) (hφIoo τ hτ)
        exact ⟨by rw [le_div_iff₀ hσ]; exact h1, by rw [div_le_iff₀ hσ]; exact h2⟩
      feed := fun τ hτ ↦ by
        obtain ⟨h1, h2⟩ := hfeed (φ τ) (hφIoo τ hτ)
        refine ⟨?_, ?_⟩
        · rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; exact h1
        · rw [div_mul_eq_mul_div, div_le_iff₀ hσ]; exact h2
      torque := fun τ hτ ↦ by
        obtain ⟨h1, h2⟩ := htorque (φ τ) (hφIoo τ hτ)
        exact ⟨by rw [le_div_iff₀ hσ]; exact h1, by rw [div_le_iff₀ hσ]; exact h2⟩
      μm_nonneg := hμm.1
      μm_lt_one := hμm.2
      μp_nonneg := hμp
      νm_nonneg := hνm
      νp_nonneg := hνp
      entry := by show Z (t0 + 0 / σk) = -1; rw [zero_div, add_zero, hZ0]
      exit := by grind }

/-- An abstract growth bound. If `Z` sweeps from `-1` to `1` at a rate in `[ωm, ωp] σ` with
`ωp sqrt ρ ≤ 2.68`, and `(G, W)` solves `G' = P W`, `W' = Q G` from `(1, 0)` with `P (1 + Z^2)` and
`Q` within the given fractions of `σ`, then `log G ≥ 0.634 ρ^(1/2)` at the end and `W / G` ends in
`[0.9, 1.5]`. -/
theorem window_gain_lower_of_bands (G W Z P Q ζ : ℝ → ℝ) (t0 tD σk ρ ωm ωp μm μp νm νp : ℝ)
    (hσ : 0 < σk) (ht : t0 < tD) (hρ : (1e10 : ℝ) ≤ ρ)
    (hcG : ContinuousOn G (Icc t0 tD)) (hcW : ContinuousOn W (Icc t0 tD))
    (hcZ : ContinuousOn Z (Icc t0 tD))
    (hdZ : ∀ t ∈ Ioo t0 tD, HasDerivAt Z (ζ t) t)
    (hdG : ∀ t ∈ Ioo t0 tD, HasDerivAt G (P t * W t) t)
    (hdW : ∀ t ∈ Ioo t0 tD, HasDerivAt W (Q t * G t) t)
    (hband : ∀ t ∈ Ioo t0 tD, ωm * σk ≤ ζ t ∧ ζ t ≤ ωp * σk)
    (hfeed : ∀ t ∈ Ioo t0 tD, (1 - μm) * σk ≤ P t * (1 + Z t ^ 2) ∧
      P t * (1 + Z t ^ 2) ≤ (1 + μp) * σk)
    (htorque : ∀ t ∈ Ioo t0 tD, (1 - νm) * σk ≤ Q t ∧ Q t ≤ (1 + νp) * σk)
    (hωm : 0 < ωm) (hωp : ωp * Real.sqrt ρ ≤ 2.68)
    (hμm : 0 ≤ μm ∧ μm ≤ 1 / 1000) (hμp : 0 ≤ μp ∧ μp ≤ 3 / 200)
    (hνm : 0 ≤ νm ∧ νm ≤ 1 / 125) (hνp : 0 ≤ νp ∧ νp ≤ 1 / 1000)
    (hZ0 : Z t0 = -1) (hZ1 : Z tD = 1) (hG0 : G t0 = 1) (hW0 : W t0 = 0) :
    0.634 * ρ ^ (1 / 2 : ℝ) ≤ Real.log (G tD) ∧ 0 < G tD ∧
    0.9 ≤ W tD / G tD ∧ W tD / G tD ≤ 1.5 := by
  have hw := window_gain_lower_of_bands_aux1 G W Z P Q ζ t0 tD σk ωm ωp μm μp νm νp hσ ht
      hcG hcW hcZ hdZ
    hdG hdW hband hfeed htorque hωm ⟨hμm.1, by linarith [hμm.2]⟩ hμp.1 hνm.1 hνp.1 hZ0 hZ1
  set Tw := σk * (tD - t0) with hTw
  have hs : (1e5 : ℝ) ≤ Real.sqrt ρ := by
    rw [show (1e5 : ℝ) = Real.sqrt
        1e10 by rw [show (1e10 : ℝ) = 1e5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hρ
  have hs0 : 0 < Real.sqrt ρ := lt_of_lt_of_le (by norm_num) hs
  have hmid : Tw / 2 ∈ Ioo 0 Tw := ⟨by linarith [hw.T_pos], by linarith [hw.T_pos]⟩
  have hωmp : ωm ≤ ωp := le_trans (hw.band _ hmid).1 (hw.band _ hmid).2
  have hωp0 : 0 < ωp := lt_of_lt_of_le hωm hωmp
  have hωp1 : ωp ≤ 2.68 / Real.sqrt ρ := by rw [le_div_iff₀ hs0]; exact hωp
  have hωp2 : ωp ≤ 1 / 1000 := hωp1.trans (by rw [div_le_iff₀ hs0]; linarith)
  obtain ⟨htrap, hclimb⟩ := Fan.pert_constants ωp μm μp νm νp hωp2 hμm.1 hμm.2 hμp.2
    hνm.2 hνp.2
  have hclimb0 : 0 < Fan.pertClimb 1 μp νm (1 / 50) := lt_of_lt_of_le (by norm_num) hclimb
  have hρ1 : Fan.eigenSlope 1 = Real.sqrt 2 := by unfold Fan.eigenSlope; norm_num
  have hs2 : Real.sqrt 2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2' : 1.414 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have htstar : Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50) ≤ 354 := by
    rw [div_le_iff₀ hclimb0, hρ1]; nlinarith
  obtain ⟨-, -, -, -, hT1, -⟩ := Fan.pert_sweep _ _ _ _ _ _ 1 ωm ωp μm μp νm νp Tw hw
  have hTlong : Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50) < Tw := by
    have h1 : 2 * 1 / (2.68 / Real.sqrt ρ) ≤ 2 * 1 / ωp :=
      div_le_div_of_nonneg_left (by norm_num) hωp0 hωp1
    have h2 : 2 * 1 / (2.68 / Real.sqrt ρ) = 2 * Real.sqrt ρ / 2.68 := by field_simp
    have h3 : (354 : ℝ) < 2 * Real.sqrt ρ / 2.68 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2.68)]
      linarith only [hs]
    calc Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50) ≤ 354 := htstar
      _ < 2 * Real.sqrt ρ / 2.68 := h3
      _ = 2 * 1 / (2.68 / Real.sqrt ρ) := h2.symm
      _ ≤ 2 * 1 / ωp := h1
      _ ≤ Tw := hT1
  have hΘ0 : 0 < G (t0 + 0 / σk) := by rw [zero_div, add_zero, hG0]; norm_num
  have hW0' : 0 ≤ W (t0 + 0 / σk) := by rw [zero_div, add_zero, hW0]
  have hbelow : W (t0 + 0 / σk) / G (t0 + 0 / σk) ≤ Fan.eigenSlope (Z (t0 + 0 / σk)) + 1 / 50 := by
    rw [zero_div, add_zero, hW0, zero_div]; unfold Fan.eigenSlope; positivity
  obtain ⟨hpos, -, -, hexit, hgain, hΛlo, -, -, -⟩ :=
    Fan.gapWindowPert_capture_growth _ _ _ _ _ _ 1 ωm ωp μm μp νm νp Tw hw
    (1 / 50) (by norm_num) (by norm_num) htrap hclimb0 hTlong hΘ0 hW0' hbelow
  have hTD : t0 + Tw / σk = tD := by rw [hTw, mul_div_cancel_left₀ _ hσ.ne']; ring
  have h00 : t0 + 0 / σk = t0 := by rw [zero_div, add_zero]
  simp only [hTD, h00, hG0, div_one] at hpos hexit hgain
  have hTmem : Tw ∈ Icc 0 Tw := right_mem_Icc.2 hw.T_pos.le
  have hGpos : 0 < G tD := by have := (hpos Tw hTmem).1; rwa [hTD] at this
  refine ⟨?_, hGpos, ?_, ?_⟩
  · set I := ∫ t in (0 : ℝ)..Tw, Fan.gapRate (Z (t0 + t / σk))
    set ts := Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50)
    have hΛ : 1.7627 * Real.sqrt ρ / 2.68 ≤ I := by
      have h1 : 1.7627 / ωp ≤ 2 * arsinh 1 / ωp :=
        div_le_div_of_nonneg_right Fan.two_arsinh_one.1 hωp0.le
      have h2 : 1.7627 / (2.68 / Real.sqrt ρ) ≤ 1.7627 / ωp :=
        div_le_div_of_nonneg_left (by norm_num) hωp0 hωp1
      have h3 : 1.7627 / (2.68 / Real.sqrt ρ) = 1.7627 * Real.sqrt ρ / 2.68 := by field_simp
      calc 1.7627 * Real.sqrt ρ / 2.68 = 1.7627 / (2.68 / Real.sqrt ρ) := h3.symm
        _ ≤ 1.7627 / ωp := h2
        _ ≤ 2 * arsinh 1 / ωp := h1
        _ ≤ I := hΛlo
    have hΛnum : (65000 : ℝ) ≤ 1.7627 * Real.sqrt ρ / 2.68 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2.68)]
      linarith only [hs]
    have hfac : 0.97902 ≤ (1 - μm) * (1 - 1 / 50) := by linarith [hμm.2]
    have hbr : 0 ≤ I - ts := by linarith
    have hkey : 0.97902 * (1.7627 * Real.sqrt ρ / 2.68 - 354) ≤ Real.log (G tD) := by
      calc 0.97902 * (1.7627 * Real.sqrt ρ / 2.68 - 354)
          ≤ 0.97902 * (I - ts) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        _ ≤ (1 - μm) * (1 - 1 / 50) * (I - ts) := mul_le_mul_of_nonneg_right hfac hbr
        _ ≤ Real.log (G tD) := hgain
    have hfin : 0.634 * Real.sqrt ρ ≤ 0.97902 * (1.7627 * Real.sqrt ρ / 2.68 - 354) := by
      norm_num at hs ⊢
      linarith only [hs]
    rw [← Real.sqrt_eq_rpow ρ]
    exact hfin.trans hkey
  · rw [hρ1] at hexit
    have := (abs_le.1 hexit).1
    norm_num at this ⊢; linarith
  · rw [hρ1] at hexit
    have := (abs_le.1 hexit).2
    norm_num at this ⊢; linarith

end Tower
end BoussinesqBlowup
