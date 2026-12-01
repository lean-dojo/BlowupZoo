/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.StageStep.WindowKit
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import BoussinesqBlowup.StageStep.NextStage.StageHyps

/-!
# The window of the drive

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `chain_drive_window_aux_exit_abstract`: An abstract exit bound: along a sweep from `-1` to `1`
  with the given bands, the amplitude pair ends with positive `G` and `|W / G - sqrt 2| ≤ 1/50`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- An abstract exit bound: along a sweep from `-1` to `1` with the given bands, the amplitude pair
ends with positive `G` and `|W / G - sqrt 2| ≤ 1/50`. -/
theorem chain_drive_window_aux_exit_abstract (G W Z P Q ζ : ℝ → ℝ)
    (t0 tD σk ρ ωm ωp μm μp νm νp : ℝ)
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
    0 < G tD ∧ 0 ≤ W tD ∧ |W tD / G tD - Real.sqrt 2| ≤ 1 / 50 := by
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
  obtain ⟨hpos, -, -, hexit, -, -, -, -, -⟩ :=
    Fan.gapWindowPert_capture_growth _ _ _ _ _ _ 1 ωm ωp μm μp νm νp Tw hw
    (1 / 50) (by norm_num) (by norm_num) htrap hclimb0 hTlong hΘ0 hW0' hbelow
  have hTD : t0 + Tw / σk = tD := by rw [hTw, mul_div_cancel_left₀ _ hσ.ne']; ring
  simp only [hTD] at hpos hexit
  have hTmem : Tw ∈ Icc 0 Tw := right_mem_Icc.2 hw.T_pos.le
  obtain ⟨hGpos, hWnn⟩ := hpos Tw hTmem
  rw [hTD] at hGpos hWnn
  rw [hρ1] at hexit
  exact ⟨hGpos, hWnn, hexit⟩

end Tower
end BoussinesqBlowup
