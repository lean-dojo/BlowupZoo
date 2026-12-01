/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.MidpointSquares.Rows0
public import DeGregorio.Certificates.Residual.Convolution.MidpointSquares.Rows1
public import DeGregorio.Certificates.Residual.Convolution.MidpointCheck
public meta import DeGregorio.Certificates.Residual.Convolution.MidpointCheck
public meta import DeGregorio.Certificates.Residual.Convolution.MidpointSquares.Rows
public import CAS.Numerics.Tactic

/-!
# The complete canonical residual midpoint square sum

Here the midpoint sum of the squared residual `F` of the canonical profile is bounded over the 8000
panels of the mesh on `[0, 10]`. `midpoint_square_sum_le` gives `(1/800) ∑ F(xᵢ)² ≤ 845/10^12`, from
the table `data` of upper bounds for the squares in units of `2⁻¹⁰⁰`. `data_checked` states that
every row passes its check, from the ball tests of the shards `Rows0` and `Rows1`, and `cega [fast]`
sums the table in exact integer arithmetic.
`DeGregorio.Certificates.Residual.Quadrature.MidpointIntegral` uses the sum, and
`DeGregorio.Certificates.Residual.Convolution.MidpointSquares.Weighted` sums the same table with
weights.
-/

@[expose] public section

open CAS.Numerics
open DeGregorio.Stability.Nonlocal.Canonical.Convolution (natAll_blocks_spec)

namespace DeGregorio.Certificates.Residual.Convolution.MidpointSquares

/-- Balanced representation of the proposed coefficients. -/
def data : CoefficientTree 13 :=
  .ofFnBlock (blockSlot 72 128 dataBlocks) 13 0

private theorem data_lookup {i : ℕ} (hi : i < 8192) :
    data.lookup i = blockSlot 72 128 dataBlocks i := by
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

/-- The interval replay covers the full midpoint grid. -/
theorem data_checked : data.check squareCheck 0 = true := by
  apply CoefficientTree.check_of_forall squareCheck data 0
  intro i
  rw [Nat.zero_add, data_lookup i.isLt]
  exact squareCheck_of_ball (rowCheck_all i.isLt)

/-- Exact integer sum; no rounding enters the final assembly. -/
private theorem data_sum : data.pack 1 = 856375357907404644234909 := by
  cega [fast]

/-- The canonical midpoint square sum, including approximation errors. -/
theorem midpoint_square_sum_le :
    (1 / 800 : ℝ) *
      (∑ i : Fin 8000, canonicalResidual (referenceMidpointQ i) ^ 2) ≤
        845 / 10 ^ 12 := by
  have h := midpoint_sum_le_of_checked data data_checked
  rw [data_sum] at h
  norm_num [squareDenominator] at h ⊢
  linarith

end DeGregorio.Certificates.Residual.Convolution.MidpointSquares
