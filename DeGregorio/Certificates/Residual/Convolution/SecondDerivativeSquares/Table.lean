/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Rows0
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Rows1
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Rows2
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Rows3
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeCheck
public meta import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeCheck
public meta import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares.Rows
public import CAS.Numerics.Tactic

/-!
# Complete midpoint square sums for the derivative remainders

We bound two more midpoint sums of squares, now for the second derivatives of the candidate residual
`F` without their small jump logarithms. `ordinary_midpoint_square_sum_le` bounds the sum for the
regular part of `F''` over the 8000 panels by `1/500`, and `normalized_midpoint_square_sum_le`
bounds the sum for the regular part of `(F'/x)'` over the left 4000 panels by `1/7500`. Each stored
row packs both square bounds: the shards `Rows0` to `Rows3` check the rows, and `cega [fast]` sums
them in exact integer arithmetic. `DeGregorio.Certificates.Residual.Convolution.DerivativeIntegral`
and `DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.Energy` use the two sums.
-/

@[expose] public section

open CAS.Numerics
open DeGregorio.Stability.Nonlocal.Canonical.Convolution (natAll_blocks_spec)

namespace DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares

/-- Balanced representation of the proposed coefficients. -/
def data : CoefficientTree 13 :=
  .ofFnBlock (blockSlot 232 128 dataBlocks) 13 0

private theorem data_lookup {i : ℕ} (hi : i < 8192) :
    data.lookup i = blockSlot 232 128 dataBlocks i := by
  unfold data
  rw [CoefficientTree.lookup_ofFnBlock _ _ _ (show i < 2 ^ 13 from hi), Nat.zero_add]

/-- Every row, including the zero padding, passes its ball test. -/
private theorem rowCheck_all {i : ℕ} (hi : i < 8192) : rowCheck i = true := by
  have hf : fastRowCheck (i / 128) (i % 128) = true := by
    rcases (by omega : (0 ≤ i ∧ i < 512) ∨
        (512 ≤ i ∧ i < 1024) ∨
        (1024 ≤ i ∧ i < 1536) ∨
        (1536 ≤ i ∧ i < 2048) ∨
        (2048 ≤ i ∧ i < 2560) ∨
        (2560 ≤ i ∧ i < 3072) ∨
        (3072 ≤ i ∧ i < 3584) ∨
        (3584 ≤ i ∧ i < 4096) ∨
        (4096 ≤ i ∧ i < 4608) ∨
        (4608 ≤ i ∧ i < 5120) ∨
        (5120 ≤ i ∧ i < 5632) ∨
        (5632 ≤ i ∧ i < 6144) ∨
        (6144 ≤ i ∧ i < 6656) ∨
        (6656 ≤ i ∧ i < 7168) ∨
        (7168 ≤ i ∧ i < 7680) ∨
        (7680 ≤ i ∧ i < 8192)) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact natAll_blocks_spec blocks_checked_0 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_1 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_2 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_3 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_4 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_5 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_6 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_7 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_8 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_9 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_10 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_11 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_12 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_13 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_14 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_15 h.1 h.2
  have h := rowCheck_of_fast (Nat.mod_lt i (by norm_num)) (by omega) hf
  rwa [Nat.div_add_mod] at h

/-- The finite checks cover both regular second-residual square components. -/
private theorem data_checked : data.check secondResidualSquareCheck 0 = true := by
  apply CoefficientTree.check_of_forall secondResidualSquareCheck data 0
  intro i
  rw [Nat.zero_add, data_lookup i.isLt]
  exact secondResidualSquareCheck_of_ball (rowCheck_all i.isLt)

/-- The packed component is summed exactly with natural-number arithmetic. -/
private theorem ordinary_integer_sum :
    data.sumMap (fun _ v ↦ v % secondSquareRadix) 0 = 1926498372833020229869831688980 := by
  cega [fast]

/-- The packed component is summed exactly with natural-number arithmetic. -/
private theorem normalized_integer_sum :
    data.sumMap (fun _ v ↦ v / secondSquareRadix) 0 = 127675852044387103016558209077 := by
  cega [fast]

/-- The regular F'' midpoint square sum on the full support is at most `0.002`. -/
theorem ordinary_midpoint_square_sum_le :
    (1 / 800 : ℝ) *
      (∑ i : Fin 8000, regularResidualSecond i (referenceMidpointQ i) ^ 2) ≤
        1 / 500 := by
  have h := regular_second_midpoint_sum_le_of_checked data data_checked
  rw [ordinary_integer_sum] at h
  norm_num [squareDenominator] at h ⊢
  linarith

/-- The regular (F'/x)' midpoint square sum on the left half is at most `1/7500`. -/
theorem normalized_midpoint_square_sum_le :
    (1 / 800 : ℝ) * (∑ i : Fin 4000,
      normalizedRegularResidualSecond (i.castLE (by norm_num))
        (referenceMidpointQ (i.castLE (by norm_num))) ^ 2) ≤ 1 / 7500 := by
  have h := normalized_regular_second_midpoint_sum_le_of_checked data data_checked
  rw [normalized_integer_sum] at h
  norm_num [squareDenominator] at h ⊢
  linarith

end DeGregorio.Certificates.Residual.Convolution.SecondDerivativeSquares
