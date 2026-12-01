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
# Exact checks of the integral blocks 66 to 98

The integral matrices of the ordinary blocks `66` to `98` pass `integralBlockPairCheck`, in ranges
of 5 blocks.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The blocks `66` to `70` pass the pair check. -/
private theorem integral_blocks_checked_66 :
    natAll 5 (fun k ↦ integralBlockPairCheck (66 + k)) = true := by
  cega [fast]

/-- The blocks `71` to `75` pass the pair check. -/
private theorem integral_blocks_checked_71 :
    natAll 5 (fun k ↦ integralBlockPairCheck (71 + k)) = true := by
  cega [fast]

/-- The blocks `76` to `80` pass the pair check. -/
private theorem integral_blocks_checked_76 :
    natAll 5 (fun k ↦ integralBlockPairCheck (76 + k)) = true := by
  cega [fast]

/-- The blocks `81` to `85` pass the pair check. -/
private theorem integral_blocks_checked_81 :
    natAll 5 (fun k ↦ integralBlockPairCheck (81 + k)) = true := by
  cega [fast]

/-- The blocks `86` to `90` pass the pair check. -/
private theorem integral_blocks_checked_86 :
    natAll 5 (fun k ↦ integralBlockPairCheck (86 + k)) = true := by
  cega [fast]

/-- The blocks `91` to `95` pass the pair check. -/
private theorem integral_blocks_checked_91 :
    natAll 5 (fun k ↦ integralBlockPairCheck (91 + k)) = true := by
  cega [fast]

/-- The blocks `96` to `98` pass the pair check. -/
private theorem integral_blocks_checked_96 :
    natAll 3 (fun k ↦ integralBlockPairCheck (96 + k)) = true := by
  cega [fast]

/-- The blocks `66` to `98` pass the pair check. -/
theorem integralBlockPairCheck_of_range_2 {b : ℕ} (h₁ : 66 ≤ b) (h₂ : b < 99) :
    integralBlockPairCheck b = true := by
  rcases Nat.lt_or_ge b 71 with h | h
  · exact natAll_range_spec integral_blocks_checked_66 (by omega) (by omega)
  rcases Nat.lt_or_ge b 76 with h | h
  · exact natAll_range_spec integral_blocks_checked_71 (by omega) (by omega)
  rcases Nat.lt_or_ge b 81 with h | h
  · exact natAll_range_spec integral_blocks_checked_76 (by omega) (by omega)
  rcases Nat.lt_or_ge b 86 with h | h
  · exact natAll_range_spec integral_blocks_checked_81 (by omega) (by omega)
  rcases Nat.lt_or_ge b 91 with h | h
  · exact natAll_range_spec integral_blocks_checked_86 (by omega) (by omega)
  rcases Nat.lt_or_ge b 96 with h | h
  · exact natAll_range_spec integral_blocks_checked_91 (by omega) (by omega)
  exact natAll_range_spec integral_blocks_checked_96 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
