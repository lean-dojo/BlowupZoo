/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Error
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product.Mass

/-!
# The L¹ mass of the piecewise third spline jet

The signed source table already contains the cubic coefficients. Its checked
absolute mass gives a sharp integrated bound, without replacing every
coefficient by the large value attained near the support endpoint.
-/

@[expose] public section

open CAS.Numerics

noncomputable section

open MeasureTheory DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
open scoped BigOperators

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource

private theorem signedMass_eq_sum_lookup {depth : ℕ} (a : CoefficientTree depth) :
    signedMass a =
      ∑ i ∈ Finset.range (2 ^ depth), |signedCoefficient (a.lookup i)| := by
  induction a with
  | leaf value => simp [signedMass, CoefficientTree.lookup]
  | @branch depth left right ihl ihr =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
    simp only [signedMass, ihl, ihr]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [CoefficientTree.lookup, Finset.mem_range.mp hi, ↓reduceIte]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [CoefficientTree.lookup, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte,
        Nat.add_sub_cancel_left]

private theorem source_numerator_mass_le :
    (∑ i : Fin 8000, |sourceNumerator 3 i.val|) ≤ 102454132637621329920000000 := by
  have hrow (i : Fin 8000) :
      sourceNumerator 3 i.val = signedCoefficient ((Source.data 3).lookup i.val) := by
    have h := sourceEntryCheck_sound 3 (Source.data 3) (Source.data_checked 3)
      i.val (show i.val < 2 ^ 13 by omega)
    simpa only [ite_eq_left i.isLt] using h.symm
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ |signedCoefficient ((Source.data 3).lookup i)|)]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by norm_num : 8000 ≤ 2 ^ 13))
    (f := fun i ↦ |signedCoefficient ((Source.data 3).lookup i)|)
    (by intros; exact abs_nonneg _)
  rwa [← signedMass_eq_sum_lookup, Product.source_mass] at h

/-- The piecewise constant third jet has total mass at most `1.63` on the positive support. -/
theorem third_jet_mass_le :
    (1 / 800 : ℝ) * (∑ i : Fin 8000, |(candidateCenteredCoefficients 3 i 0 : ℝ)|) ≤
      163 / 100 := by
  have hd : (0 : ℚ) < sourceDenominator := by exact_mod_cast sourceDenominator_pos
  have hq : (∑ i : Fin 8000, |(sourceNumerator 3 i.val : ℚ)|) ≤
      102454132637621329920000000 := by exact_mod_cast source_numerator_mass_le
  have h : (1 / 800 : ℚ) * (∑ i : Fin 8000, |candidateCenteredCoefficients 3 i 0|) ≤
      163 / 100 := by
    simp only [candidateCenteredCoefficients_three, Matrix.cons_val_zero,
      sourceNumerator_eq, abs_mul, abs_div, abs_of_pos hd, abs_of_pos (by norm_num : (0 : ℚ) < 6),
      ← Finset.mul_sum, ← Finset.sum_div]
    have hb := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hq hd.le) (by norm_num : (0 : ℚ) ≤ (1 / 800) * 6)
    norm_num [sourceDenominator, GlobalReplay.denominator] at hb ⊢
    linarith
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_abs, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat] using hr

/-- The classical third derivative of a cubic is its constant third centered coefficient. -/
theorem third_jet_eval (i : Fin 8000) (x : ℝ) :
    (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative.eval x =
      (candidateCenteredCoefficients 3 i 0 : ℝ) := by
  have h := candidateCenteredCoefficients_sound 3 i (x - (referenceMidpointQ i : ℝ))
  simpa [Function.iterate_succ_apply', candidateCenteredCoefficients_three,
    Fin.sum_univ_four] using h

/-- Summing all 8000 panel integrals gives the same checked third-jet L¹ bound. -/
theorem sum_integral_abs_third_jet_le :
    (∑ i : Fin 8000, ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      |(profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative.eval x|) ≤
        (163 / 100 : ℝ) := by
  simp_rw [third_jet_eval, intervalIntegral.integral_const, smul_eq_mul, referenceMesh_panel_width]
  rw [← Finset.mul_sum]
  exact third_jet_mass_le

end DeGregorio.Certificates.Residual.Convolution.ThirdSource
