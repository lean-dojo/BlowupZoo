/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.MidpointSlopes.Balls
public import CAS.Numerics.Tactic
public meta import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.MidpointSlopes.Balls

/-!
# Bounds for the midpoint slope contributions

The origin block receives most of the slope budget, accounting for the inverse
cubic factor in the differentiated quotient enclosure. This is an exact check
of the existing interval data, including their accumulated errors, through
their balls at precision `192` (`slopeBlockBound`).
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

private theorem block_zero_checked : slopeBlockBound 192 0 ≤ 15850000000000000000 := by
  cega [fast]

private theorem blocks_succ_checked_0 :
    natAll 5 (fun k ↦ slopeBlockCheck 192 (1 + k) 10000000000000000) = true := by
  cega [fast]

private theorem blocks_succ_checked_1 :
    natAll 5 (fun k ↦ slopeBlockCheck 192 (6 + k) 10000000000000000) = true := by
  cega [fast]

private theorem blocks_succ_checked_2 :
    natAll 5 (fun k ↦ slopeBlockCheck 192 (11 + k) 10000000000000000) = true := by
  cega [fast]

/-- The first fifty midpoint contributions fit their integer share of the slope budget. -/
theorem midpointSlopeBlock_zero_le :
    midpointSlopeBlock 0 ≤ 15850000000000000000 :=
  midpointSlopeBlock_le (P := 192) 0 block_zero_checked (by norm_num [unitsSentinel])

/-- Each remaining group fits the common integer budget, in units of `10⁻²⁴`. -/
theorem midpointSlopeBlock_succ_le (b : Fin 15) :
    midpointSlopeBlock b.succ ≤ 10000000000000000 := by
  have h : slopeBlockCheck 192 (b.val + 1) 10000000000000000 = true := by
    rcases (by omega : b.val < 5 ∨ (5 ≤ b.val ∧ b.val < 10) ∨ 10 ≤ b.val) with h | h | h
    · exact natAll_range_spec (p := fun c ↦ slopeBlockCheck 192 c 10000000000000000)
        blocks_succ_checked_0 (by omega) (by omega)
    · exact natAll_range_spec (p := fun c ↦ slopeBlockCheck 192 c 10000000000000000)
        blocks_succ_checked_1 (by omega) (by omega)
    · exact natAll_range_spec (p := fun c ↦ slopeBlockCheck 192 c 10000000000000000)
        blocks_succ_checked_2 (by omega) (by omega)
  exact midpointSlopeBlock_le (P := 192) b.succ (Nat.ble_eq.mp h) (by norm_num [unitsSentinel])

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
