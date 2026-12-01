/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureSourceTransfer
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Values
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourceBounds
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValues

/-!
# Canonical curvature source enclosures on whole comparison cells

The checked convolution products enclose midpoint source integrals. The
logarithmic translation bounds and canonical slope transfer then enclose the
same source integrals throughout each closed coarse comparison panel.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open PDE.Analysis CAS.Splines Profiles Certificates.Residual
open CAS.Continuum RationalInterval Set
open Nonlocal.Canonical.Convolution
open Certificates.Residual.Convolution

/-- The odd second-source enclosure, including canonical transfer and half-cell variation. -/
def curvatureSecondSourceRange (j : Fin 8000) : RationalInterval :=
  ((sourceSumInterval 2 false j).sub (sourceSumInterval 2 true j)).inflate
    (1 / 30) (by norm_num)

/-- The even third-source enclosure, including canonical transfer and half-cell variation. -/
def curvatureThirdSourceRange (j : Fin 8000) : RationalInterval :=
  ((ThirdSource.sourceSumInterval false j).add (ThirdSource.sourceSumInterval true j)).inflate
    (1 / 25) (by norm_num)

noncomputable section

/-- A coarse comparison panel and its midpoint stay within the unclamped K interval. -/
theorem comparison_panel_mem (i : Fin 8000) (hi : 400 ≤ i.val) (hi' : i.val < 7600)
    {x : ℝ} (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    x ∈ Icc (1 / 2 : ℝ) (19 / 2) ∧
      (referenceMidpointQ i : ℝ) ∈ Icc (1 / 2 : ℝ) (19 / 2) := by
  have hl : (400 : ℝ) ≤ i.val := by exact_mod_cast hi
  have hr : (i.val : ℝ) + 1 ≤ 7600 := by exact_mod_cast (show i.val + 1 ≤ 7600 by omega)
  change (i.val : ℝ) / 800 ≤ x ∧ x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 at hx
  simp only [referenceMidpointQ]
  push_cast at hx ⊢
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
    ⟨by linarith, by linarith⟩⟩

/-- The second-source enclosure covers every point of a closed comparison panel. -/
theorem curvatureSecondSourceRange_sound (j : Fin 8000)
    (hj : 400 ≤ j.val) (hj' : j.val < 7600) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft j) (referenceMesh.panelRight j)) :
    (curvatureSecondSourceRange j).MemReal
      (reflectedPolynomialLogSum
        (fun i ↦ (profilePanel exactSlopes i).derivative.derivative) (-1) x) := by
  obtain ⟨hxc, hmc⟩ := comparison_panel_mem j hj hj' hx
  have hx0 : x ∈ Icc (0 : ℝ) 10 := ⟨by linarith [hxc.1], by linarith [hxc.2]⟩
  have hm0 : (referenceMidpointQ j : ℝ) ∈ Icc (0 : ℝ) 10 :=
    ⟨by linarith [hmc.1], by linarith [hmc.2]⟩
  have hv := abs_reflectedPolynomialLogSum_sub_le_half_cell
    (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative)
    (s := -1) (M := 421 / 200) (by norm_num) (by norm_num)
    (fun i _ hy ↦ abs_candidate_second_jet_le i hy) hx0 hm0
    (abs_sub_referenceMidpoint_le j hx)
  have he := abs_second_source_error_le
    (show x ∈ Icc (-10 : ℝ) 10 from ⟨by linarith [hx0.1], hx0.2⟩)
  have hd : |reflectedPolynomialLogSum
      (fun i ↦ (profilePanel exactSlopes i).derivative.derivative) (-1) x -
        reflectedPolynomialLogSum
          (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative)
          (-1) (referenceMidpointQ j)| ≤ (1 / 30 : ℚ) := by
    have ht := abs_sub_le
      (reflectedPolynomialLogSum
        (fun i ↦ (profilePanel exactSlopes i).derivative.derivative) (-1) x)
      (reflectedPolynomialLogSum
        (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative) (-1) x)
      (reflectedPolynomialLogSum
        (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative)
        (-1) (referenceMidpointQ j))
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linarith
  apply inflate_sound _ ?_ hd
  have h := sub_sound (sourceSumInterval_sound 2 false j) (sourceSumInterval_sound 2 true j)
  simpa only [show (2 : Fin 3).val = 2 by rfl, Function.iterate_succ_apply',
    Function.iterate_zero_apply, Bool.false_eq_true, ↓reduceIte,
    reflectedPolynomialLogSum, neg_one_mul, ← sub_eq_add_neg,
    Finset.sum_sub_distrib] using h

/-- The third-source enclosure covers every point of a closed comparison panel. -/
theorem curvatureThirdSourceRange_sound
    (hcheck : ∀ i : Fin 8000, i.val < 7800 → thirdJetBoundCheck i.val = true)
    (j : Fin 8000) (hj : 400 ≤ j.val) (hj' : j.val < 7600) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft j) (referenceMesh.panelRight j)) :
    (curvatureThirdSourceRange j).MemReal
      (reflectedPolynomialLogSum
        (fun i ↦ (profilePanel exactSlopes i).derivative.derivative.derivative) 1 x) := by
  obtain ⟨hxc, hmc⟩ := comparison_panel_mem j hj hj' hx
  have hv := abs_thirdSource_sub_le hcheck hxc hmc (abs_sub_referenceMidpoint_le j hx)
  have he := abs_third_source_error_le
    (show x ∈ Icc (-10 : ℝ) 10 from ⟨by linarith [hxc.1], by linarith [hxc.2]⟩)
  have hd : |reflectedPolynomialLogSum
      (fun i ↦ (profilePanel exactSlopes i).derivative.derivative.derivative) 1 x -
        thirdSource (referenceMidpointQ j)| ≤ (1 / 25 : ℚ) := by
    have ht := abs_sub_le
      (reflectedPolynomialLogSum
        (fun i ↦ (profilePanel exactSlopes i).derivative.derivative.derivative) 1 x)
      (thirdSource x) (thirdSource (referenceMidpointQ j))
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linarith
  apply inflate_sound _ ?_ hd
  have h := add_sound
    (ThirdSource.sourceSumInterval_sound false j) (ThirdSource.sourceSumInterval_sound true j)
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    Bool.false_eq_true, ↓reduceIte, thirdSource, reflectedPolynomialLogSum, one_mul,
    Finset.sum_add_distrib] using h

end

end DeGregorio.Stability.Refined.Canonical
