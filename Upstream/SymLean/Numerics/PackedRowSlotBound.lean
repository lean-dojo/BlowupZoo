/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.TwoStageRowBounds

/-!
# The size of a slot of a packed combination of rows

## Motivation

`packedRowCombination w q n α s rows` holds in its slots the combinations
`∑ⱼ (sⱼ - α) rowsⱼₖ` of `n` packed rows. How large is one slot, when each coefficient has its
own bound?

## The idea

When the combination fits its slots, slot `k` is the sum `∑ⱼ (sⱼ - α) rowsⱼₖ`
(`signedSlot_packedRowCombination`), and the triangle inequality bounds it by `∑ⱼ ρⱼ |rowsⱼₖ|`
for bounds `ρⱼ` of the coefficients. The fit follows from the same bounds and one bound `d` of
the slots of the rows (`fitsSlot_sum_mul_le`).

## Main results

* `natAbs_signedSlot_packedRowCombination_le` (scope: all widths, all numbers of rows and of
  slots, all bounds `ρ` with `2 (∑ⱼ ρⱼ) d < 2 ^ w`): a slot of the combination is at most
  `∑ⱼ ρⱼ |rowsⱼₖ|` in absolute value.

## Relations

Uses `signedSlot_packedRowCombination` (`CAS/Numerics/PackedLinearAlgebra.lean`) and
`fitsSlot_sum_mul_le` (`CAS/Numerics/TwoStageRowBounds.lean`). `signedSlot_twoStageRow_le` of
the same file bounds a slot of a two-stage row by a product of two sums; here the entries of
the rows are kept, for one stage. Used by `natAbs_signedSlot_gradientFirstStage_le`
(`NavierStokes/Nonuniqueness/Exact/Trial/GradRows.lean`).

## What stays open

Nothing.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- **A slot of a packed combination with bounds per coefficient.** If the coefficients
`s j - α` are at most `ρ j` in absolute value, the slots of the rows at most `d`, and
`2 (∑ⱼ ρⱼ) d < 2^w`, then slot `k` of the combination is at most `∑ⱼ ρⱼ |rowsⱼₖ|` in absolute
value. For all widths and all numbers of rows and slots. -/
theorem natAbs_signedSlot_packedRowCombination_le {w q n α d : ℕ} {s rows : ℕ → ℕ} (ρ : ℕ → ℕ)
    (hrows : ∀ j < n, rows j < 2 ^ (w * q)) (hs : ∀ j < n, ((s j : ℤ) - α).natAbs ≤ ρ j)
    (hb : ∀ j < n, ∀ k < q, (signedSlot w k (rows j)).natAbs ≤ d)
    (h₁ : 2 * (∑ j ∈ range n, ρ j) * d < 2 ^ w) {k : ℕ} (hk : k < q) :
    (signedSlot w k (packedRowCombination w q n α s rows)).natAbs ≤
      ∑ j ∈ range n, ρ j * (signedSlot w k (rows j)).natAbs := by
  have hone : signedSlot w k (packedRowCombination w q n α s rows) =
      ∑ j ∈ range n, ((s j : ℤ) - α) * signedSlot w k (rows j) :=
    signedSlot_packedRowCombination hrows (fun k' hk' ↦ fitsSlot_sum_mul_le ρ
      (fun j hj ↦ hs j hj) (fun j hj ↦ hb j hj k' hk') h₁) hk
  rw [hone]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ (hs j (mem_range.mp hj))

end CAS.Numerics
