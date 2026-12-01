/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureDerivative
public import DeGregorio.Stability.Refined.Canonical.JetRanges
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.CurvatureDerivative
public meta import DeGregorio.Stability.Refined.Canonical.JetRanges

/-!
# Certified support terms for the curvature derivative

Both endpoint coefficients retain the canonical slope uncertainty. In
particular, the final second jet is enclosed by a strictly negative interval;
the prescribed endpoint row does not set it to zero.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open PDE.Analysis CAS.Splines Profiles Profiles.GlobalReplay
open Profiles.NonlinearWeightBounds CAS.Continuum RationalInterval

/-- The final canonical slope, enclosed using the stored residual budget. -/
def curvatureSupportSlopeRange : RationalInterval :=
  (const (1 / denominator)).mul
    (integerHull (slopeInteger 8000 - residualBudget) (slopeInteger 8000 + residualBudget))

/-- The incoming second jet at ten, enclosed by its endpoint Hermite control. -/
def curvatureSupportSecondRange : RationalInterval :=
  let a := -14400 * (valueInteger 8000 - valueInteger 7999) +
    6 * slopeInteger 7999 + 12 * slopeInteger 8000
  (const (800 / (3 * denominator))).mul
    (integerHull (a - 18 * residualBudget) (a + 18 * residualBudget))

noncomputable section

/-- The checked support-slope enclosure contains the canonical slope. -/
theorem curvatureSupportSlopeRange_sound :
    curvatureSupportSlopeRange.MemReal (exactSlopes (Fin.last 8000)) := by
  have hs := abs_le.mp (abs_scaled_exactSlope_sub_le (Fin.last 8000))
  norm_num [Fin.last] at hs
  have hm :
      (integerHull (slopeInteger 8000 - residualBudget)
        (slopeInteger 8000 + residualBudget)).MemReal
        ((denominator : ℝ) * exactSlopes (Fin.last 8000)) := by
    simp only [integerHull, MemReal, hull_lo, hull_hi, const_lo, const_hi, Rat.cast_min,
      Rat.cast_max, Rat.cast_intCast]
    constructor
    · apply (min_le_left _ _).trans
      push_cast
      linarith [hs.1]
    · apply le_trans _ (le_max_right _ _)
      push_cast
      linarith [hs.2]
  have h := mul_sound (memReal_const (1 / denominator)) hm
  convert h using 1
  · rfl
  · norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    unfold denominator
    cas

private theorem support_second_identity :
    secondJet (Fin.last 8000) =
      (800 / (3 * denominator) : ℝ) *
        (-14400 * ((valueInteger 8000 : ℝ) - valueInteger 7999) +
          6 * denominator * exactSlopes ⟨7999, by norm_num⟩ +
          12 * denominator * exactSlopes (Fin.last 8000)) := by
  have hright := secondJet_right (Fin.last 7999)
  change _ = secondJet (Fin.last 8000) at hright
  rw [← hright]
  have hjet := hermitePolynomial_second_affine
    (referenceMesh.panelLeft (Fin.last 7999)) (1 / 800)
    ((referenceInput exactSlopes).value (Fin.last 7999).castSucc)
    ((referenceInput exactSlopes).value (Fin.last 7999).succ)
    ((referenceInput exactSlopes).slope (Fin.last 7999).castSucc)
    ((referenceInput exactSlopes).slope (Fin.last 7999).succ)
    1 (by norm_num)
  have he : referenceMesh.panelLeft (Fin.last 7999) + (1 / 800 : ℝ) * 1 =
      referenceMesh.panelRight (Fin.last 7999) := by
    linarith [referenceMesh_panel_width (Fin.last 7999)]
  rw [he] at hjet
  simp only [polynomialJet_succ, polynomialJet_zero, mul_one, sub_self,
    mul_zero, zero_add] at hjet
  change (CAS.Splines.hermitePolynomial _ (referenceMesh.panelRight _ - referenceMesh.panelLeft _)
    _ _ _ _).derivative.derivative.eval _ = _
  rw [referenceMesh_panel_width, hjet]
  simp only [referenceInput, all_values_eq]
  change -6 * ((valueInteger 8000 : ℝ) / denominator -
      (valueInteger 7999 : ℝ) / denominator) / (1 / 800) ^ 2 +
      (2 * exactSlopes ⟨7999, by norm_num⟩ + 4 * exactSlopes (Fin.last 8000)) / (1 / 800) = _
  unfold denominator
  cas

/-- The endpoint second-jet enclosure contains its incoming canonical value. -/
theorem curvatureSupportSecondRange_sound :
    curvatureSupportSecondRange.MemReal (secondJet (Fin.last 8000)) := by
  have hs₀ := abs_le.mp (abs_scaled_exactSlope_sub_le ⟨7999, by norm_num⟩)
  have hs₁ := abs_le.mp (abs_scaled_exactSlope_sub_le (Fin.last 8000))
  norm_num [Fin.last] at hs₀ hs₁
  let a : ℤ := -14400 * (valueInteger 8000 - valueInteger 7999) +
    6 * slopeInteger 7999 + 12 * slopeInteger 8000
  have hm : (integerHull (a - 18 * residualBudget) (a + 18 * residualBudget)).MemReal
      (-14400 * ((valueInteger 8000 : ℝ) - valueInteger 7999) +
        6 * denominator * exactSlopes ⟨7999, by norm_num⟩ +
        12 * denominator * exactSlopes (Fin.last 8000)) := by
    simp only [integerHull, MemReal, hull_lo, hull_hi, const_lo, const_hi, Rat.cast_min,
      Rat.cast_max, Rat.cast_intCast]
    constructor
    · apply (min_le_left _ _).trans
      dsimp only [a]
      push_cast
      linarith [hs₀.1, hs₁.1]
    · apply le_trans _ (le_max_right _ _)
      dsimp only [a]
      push_cast
      linarith [hs₀.2, hs₁.2]
  have h := mul_sound (memReal_const (800 / (3 * denominator))) hm
  rw [support_second_identity]
  convert h using 1
  · rfl
  · norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_natCast]

end

end DeGregorio.Stability.Refined.Canonical
