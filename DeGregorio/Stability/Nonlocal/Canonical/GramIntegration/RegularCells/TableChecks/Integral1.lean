/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.IntegralBlocks
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.IntegralBlocks

/-!
# Exact checks of the integral blocks 33 to 65

The integral matrices of the ordinary blocks `33` to `65` pass `integralBlockPairCheck`, in ranges
of 5 blocks.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The blocks `33` to `37` pass the pair check. -/
private theorem integral_blocks_checked_33 :
    natAll 5 (fun k ↦ integralBlockPairCheck (33 + k)) = true := by
  cega [fast]

/-- The blocks `38` to `42` pass the pair check. -/
private theorem integral_blocks_checked_38 :
    natAll 5 (fun k ↦ integralBlockPairCheck (38 + k)) = true := by
  cega [fast]

/-- The blocks `43` to `47` pass the pair check. -/
private theorem integral_blocks_checked_43 :
    natAll 5 (fun k ↦ integralBlockPairCheck (43 + k)) = true := by
  cega [fast]

/-- The blocks `48` to `52` pass the pair check. -/
private theorem integral_blocks_checked_48 :
    natAll 5 (fun k ↦ integralBlockPairCheck (48 + k)) = true := by
  cega [fast]

/-- The blocks `53` to `57` pass the pair check. -/
private theorem integral_blocks_checked_53 :
    natAll 5 (fun k ↦ integralBlockPairCheck (53 + k)) = true := by
  cega [fast]

/-- The blocks `58` to `62` pass the pair check. -/
private theorem integral_blocks_checked_58 :
    natAll 5 (fun k ↦ integralBlockPairCheck (58 + k)) = true := by
  cega [fast]

/-- The blocks `63` to `65` pass the pair check. -/
private theorem integral_blocks_checked_63 :
    natAll 3 (fun k ↦ integralBlockPairCheck (63 + k)) = true := by
  cega [fast]

/-- The blocks `33` to `65` pass the pair check. -/
theorem integralBlockPairCheck_of_range_1 {b : ℕ} (h₁ : 33 ≤ b) (h₂ : b < 66) :
    integralBlockPairCheck b = true := by
  rcases Nat.lt_or_ge b 38 with h | h
  · exact natAll_range_spec integral_blocks_checked_33 (by omega) (by omega)
  rcases Nat.lt_or_ge b 43 with h | h
  · exact natAll_range_spec integral_blocks_checked_38 (by omega) (by omega)
  rcases Nat.lt_or_ge b 48 with h | h
  · exact natAll_range_spec integral_blocks_checked_43 (by omega) (by omega)
  rcases Nat.lt_or_ge b 53 with h | h
  · exact natAll_range_spec integral_blocks_checked_48 (by omega) (by omega)
  rcases Nat.lt_or_ge b 58 with h | h
  · exact natAll_range_spec integral_blocks_checked_53 (by omega) (by omega)
  rcases Nat.lt_or_ge b 63 with h | h
  · exact natAll_range_spec integral_blocks_checked_58 (by omega) (by omega)
  exact natAll_range_spec integral_blocks_checked_63 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
