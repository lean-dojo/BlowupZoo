/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.DerivativeSquares.Rows0
public import DeGregorio.Certificates.Residual.Convolution.DerivativeSquares.Rows1
public import DeGregorio.Certificates.Residual.Convolution.DerivativeCheck
public meta import DeGregorio.Certificates.Residual.Convolution.DerivativeCheck
public meta import DeGregorio.Certificates.Residual.Convolution.DerivativeSquares.Rows
public import CAS.Numerics.Tactic

/-!
# The two candidate residual derivative midpoint square sums

We bound two midpoint sums of the squared derivative of the candidate residual `F` over the 8000
panels of the mesh on `[0, 10]`. `ordinary_midpoint_square_sum_le` gives
`(1/800) ∑ F'(xᵢ)² ≤ 1/10^8`, and `left_midpoint_square_sum_le` gives the bound `22/10^10` for the
same sum with the weight `xᵢ⁻²` on the left half `xᵢ < 5`. The stored row bounds pass their ball
tests in the shards `Rows0` and `Rows1`, and `cega [fast]` sums them in exact integer arithmetic.
`DeGregorio.Certificates.Residual.Convolution.DerivativeIntegral` and
`DeGregorio.Certificates.Residual.Convolution.LeftDerivativeQuadrature` pass from these sums to
integrals.
-/

@[expose] public section

open CAS.Numerics
open DeGregorio.Stability.Nonlocal.Canonical.Convolution (natAll_blocks_spec)

namespace DeGregorio.Certificates.Residual.Convolution.DerivativeSquares

/-- Balanced representation of the proposed coefficients. -/
def data : CoefficientTree 13 :=
  .ofFnBlock (blockSlot 88 128 dataBlocks) 13 0

private theorem data_lookup {i : ℕ} (hi : i < 8192) :
    data.lookup i = blockSlot 88 128 dataBlocks i := by
  unfold data
  rw [CoefficientTree.lookup_ofFnBlock _ _ _ (show i < 2 ^ 13 from hi), Nat.zero_add]

/-- Every row, including the zero padding, passes its ball test. -/
private theorem rowCheck_all {i : ℕ} (hi : i < 8192) : rowCheck i = true := by
  have hf : fastRowCheck (i / 128) (i % 128) = true := by
    rcases (by omega : (0 ≤ i ∧ i < 1024) ∨
        (1024 ≤ i ∧ i < 2048) ∨
        (2048 ≤ i ∧ i < 3072) ∨
        (3072 ≤ i ∧ i < 4096) ∨
        (4096 ≤ i ∧ i < 5120) ∨
        (5120 ≤ i ∧ i < 6144) ∨
        (6144 ≤ i ∧ i < 7168) ∨
        (7168 ≤ i ∧ i < 8192)) with h | h | h | h | h | h | h | h
    · exact natAll_blocks_spec blocks_checked_0 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_1 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_2 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_3 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_4 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_5 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_6 h.1 h.2
    · exact natAll_blocks_spec blocks_checked_7 h.1 h.2
  have h := rowCheck_of_fast (Nat.mod_lt i (by norm_num)) (by omega) hf
  rwa [Nat.div_add_mod] at h

/-- Every candidate derivative midpoint square is checked. -/
private theorem data_checked : data.check derivativeSquareCheck 0 = true := by
  apply CoefficientTree.check_of_forall derivativeSquareCheck data 0
  intro i
  rw [Nat.zero_add, data_lookup i.isLt]
  exact derivativeSquareCheck_of_ball (rowCheck_all i.isLt)

/-- Reweighting and summation use exact integer arithmetic. -/
private theorem ordinary_integer_sum :
    data.sumMap (weightedSquare (fun _ ↦ 1)) 0 = 9958817722246809612719681 := by
  cega [fast]

/-- The checked candidate derivative midpoint sum; a continuum remainder is separate. -/
theorem ordinary_midpoint_square_sum_le :
    (1 / 800 : ℝ) *
      (∑ i : Fin 8000, ((fun _ ↦ 1) i.val : ℝ) *
        deriv (candidatePanelResidual i) (referenceMidpointQ i) ^ 2) ≤
          1 / 10 ^ 8 := by
  have h := derivative_midpoint_weighted_sum_le_of_checked data data_checked
    (fun _ ↦ 1) (by
      intros; norm_num)
  rw [ordinary_integer_sum] at h
  norm_num [squareDenominator] at h ⊢
  linarith

/-- Reweighting and summation use exact integer arithmetic. -/
private theorem left_integer_sum :
    data.sumMap (weightedSquare (leftDerivativeMidpointWeight)) 0 = 2210609989347510613455807 := by
  cega [fast]

/-- The checked candidate derivative midpoint sum; a continuum remainder is separate. -/
theorem left_midpoint_square_sum_le :
    (1 / 800 : ℝ) *
      (∑ i : Fin 8000, ((leftDerivativeMidpointWeight) i.val : ℝ) *
        deriv (candidatePanelResidual i) (referenceMidpointQ i) ^ 2) ≤
          22 / 10 ^ 10 := by
  have h := derivative_midpoint_weighted_sum_le_of_checked data data_checked
    (leftDerivativeMidpointWeight) (by
      intro i _; exact leftDerivativeMidpointWeight_nonneg i)
  rw [left_integer_sum] at h
  norm_num [squareDenominator] at h ⊢
  linarith

end DeGregorio.Certificates.Residual.Convolution.DerivativeSquares
