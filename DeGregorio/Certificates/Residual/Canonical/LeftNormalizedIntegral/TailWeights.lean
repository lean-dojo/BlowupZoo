/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Midpoints
public import DeGregorio.Certificates.Residual.Convolution.DerivativeCheck
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Midpoints
public meta import DeGregorio.Certificates.Residual.Convolution.DerivativeCheck

/-!
# Exact weights for the part of IF1 between one and five

On each cell the reciprocal fourth power is bounded by its value at the left
endpoint. Reweighting the existing square table certifies the sample contribution.
A second balanced rational sum bounds the integrated derivative remainder.
Neither check evaluates a new residual sample.
-/

@[expose] public section

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The 3200 paper panels covering `[1,5]`. -/
def tailPanel (i : Fin 3200) : Fin 8000 :=
  (Fin.natAdd 800 i).castAdd 4000

/-- The reciprocal fourth power of the left endpoint, restricted to `[1,5]`. -/
def tailWeight (i : ℕ) : ℚ :=
  if 800 ≤ i ∧ i < 4000 then (800 / (i : ℚ)) ^ 4 else 0

/-- Every weight used for the tail enclosure is nonnegative. -/
private theorem tailWeight_nonneg (i : ℕ) : 0 ≤ tailWeight i := by
  unfold tailWeight
  split_ifs <;> positivity

/-- The full address sum restricts exactly to the tail panels. -/
private theorem sum_tailWeight (f : Fin 8000 → ℝ) :
    (∑ i : Fin 8000, (tailWeight i.val : ℝ) * f i) =
      ∑ i : Fin 3200, (tailWeight (tailPanel i).val : ℝ) * f (tailPanel i) := by
  rw [Fin.sum_univ_add (a := 4000) (b := 4000)]
  have hz (i : Fin 4000) :
      (tailWeight (Fin.natAdd 4000 i).val : ℝ) * f (Fin.natAdd 4000 i) = 0 := by
    simp [tailWeight]
  simp only [hz, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_add (a := 800) (b := 3200)]
  have hz' (i : Fin 800) :
      (tailWeight ((i.castAdd 3200).castAdd 4000).val : ℝ) *
        f ((i.castAdd 3200).castAdd 4000) = 0 := by
    simp [tailWeight, Nat.not_le.mpr i.isLt]
  simp only [hz', Finset.sum_const_zero, zero_add, tailPanel]

/-- Reweighting the checked integer squares at left endpoints stays below this integer. -/
private theorem tail_weighted_integer_sum_le :
    MidpointSquares.data.sumMap (weightedSquare tailWeight) 0 ≤
      200000000000000000000 := by
  cega [fast]

/-- Upward rounding to thousandths bounds the sum of all reciprocal fourth powers. -/
private theorem tail_weight_integer_sum_le :
    MidpointSquares.data.sumMap (fun i _ ↦ ⌈1000 * tailWeight i⌉₊) 0 ≤ 270000 := by
  cega [fast]

/-- The candidate samples on `[1,5]`, with whole-cell weights, cost at most `2e-13`. -/
theorem tail_midpoint_square_sum_le :
    (1 / 800 : ℝ) * (∑ i : Fin 3200, (tailWeight (tailPanel i).val : ℝ) *
      candidatePanelResidual (tailPanel i) (referenceMidpointQ (tailPanel i)) ^ 2) ≤
        2 / 10 ^ 13 := by
  have h := candidate_midpoint_weighted_sum_le_of_checked MidpointSquares.data
    MidpointSquares.data_checked tailWeight (fun i _ ↦ tailWeight_nonneg i)
  rw [sum_tailWeight] at h
  have hn : (MidpointSquares.data.sumMap (weightedSquare tailWeight) 0 : ℝ) ≤
      200000000000000000000 := by exact_mod_cast tail_weighted_integer_sum_le
  norm_num [squareDenominator] at h
  linarith

/-- The finite sum of left-endpoint weights is bounded without a quadrature assumption. -/
theorem sum_tailWeight_le :
    (∑ i : Fin 3200, (tailWeight (tailPanel i).val : ℝ)) ≤ 270 := by
  have h := MidpointSquares.data.sum_le_sumMap (n := 8000) (by norm_num)
    (fun i ↦ (tailWeight i.val : ℝ)) (fun i _ ↦ ⌈1000 * tailWeight i⌉₊)
    1000 (by norm_num) (fun i ↦ ?_)
  · have he := sum_tailWeight (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at he
    rw [he] at h
    have hn : (MidpointSquares.data.sumMap (fun i _ ↦ ⌈1000 * tailWeight i⌉₊) 0 : ℝ) ≤
        270000 := by exact_mod_cast tail_weight_integer_sum_le
    linarith
  · have hc : 1000 * (tailWeight i.val : ℝ) ≤ (⌈1000 * tailWeight i.val⌉₊ : ℝ) := by
      exact_mod_cast Nat.le_ceil (1000 * tailWeight i.val)
    linarith

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
