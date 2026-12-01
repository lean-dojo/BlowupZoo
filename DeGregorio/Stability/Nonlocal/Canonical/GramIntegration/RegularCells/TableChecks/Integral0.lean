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
# Exact checks of the integral blocks 0 to 32

The integral matrices of the ordinary blocks `0` to `32` pass `integralBlockPairCheck`, in ranges
of 5 blocks.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The blocks `0` to `4` pass the pair check. -/
private theorem integral_blocks_checked_0 :
    natAll 5 (fun k ↦ integralBlockPairCheck (0 + k)) = true := by
  cega [fast]

/-- The blocks `5` to `9` pass the pair check. -/
private theorem integral_blocks_checked_5 :
    natAll 5 (fun k ↦ integralBlockPairCheck (5 + k)) = true := by
  cega [fast]

/-- The blocks `10` to `14` pass the pair check. -/
private theorem integral_blocks_checked_10 :
    natAll 5 (fun k ↦ integralBlockPairCheck (10 + k)) = true := by
  cega [fast]

/-- The blocks `15` to `19` pass the pair check. -/
private theorem integral_blocks_checked_15 :
    natAll 5 (fun k ↦ integralBlockPairCheck (15 + k)) = true := by
  cega [fast]

/-- The blocks `20` to `24` pass the pair check. -/
private theorem integral_blocks_checked_20 :
    natAll 5 (fun k ↦ integralBlockPairCheck (20 + k)) = true := by
  cega [fast]

/-- The blocks `25` to `29` pass the pair check. -/
private theorem integral_blocks_checked_25 :
    natAll 5 (fun k ↦ integralBlockPairCheck (25 + k)) = true := by
  cega [fast]

/-- The blocks `30` to `32` pass the pair check. -/
private theorem integral_blocks_checked_30 :
    natAll 3 (fun k ↦ integralBlockPairCheck (30 + k)) = true := by
  cega [fast]

/-- The blocks `0` to `32` pass the pair check. -/
theorem integralBlockPairCheck_of_range_0 {b : ℕ} (h₁ : 0 ≤ b) (h₂ : b < 33) :
    integralBlockPairCheck b = true := by
  rcases Nat.lt_or_ge b 5 with h | h
  · exact natAll_range_spec integral_blocks_checked_0 (by omega) (by omega)
  rcases Nat.lt_or_ge b 10 with h | h
  · exact natAll_range_spec integral_blocks_checked_5 (by omega) (by omega)
  rcases Nat.lt_or_ge b 15 with h | h
  · exact natAll_range_spec integral_blocks_checked_10 (by omega) (by omega)
  rcases Nat.lt_or_ge b 20 with h | h
  · exact natAll_range_spec integral_blocks_checked_15 (by omega) (by omega)
  rcases Nat.lt_or_ge b 25 with h | h
  · exact natAll_range_spec integral_blocks_checked_20 (by omega) (by omega)
  rcases Nat.lt_or_ge b 30 with h | h
  · exact natAll_range_spec integral_blocks_checked_25 (by omega) (by omega)
  exact natAll_range_spec integral_blocks_checked_30 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
