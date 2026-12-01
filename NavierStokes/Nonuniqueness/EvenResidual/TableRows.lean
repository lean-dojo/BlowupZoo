/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.NodeSums
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateTable

/-!
# The rows of a negated intermediate table

The table `-∑_{m,l} c_{k m l} cos (2mβ) Θ_{k,l}(θ)` with `Θ_{0,l} = cos (2lθ)`,
`Θ_{1,l} = sin (2lθ)` and `Θ_{2,l} = sin ((2l+1)θ)` is at every `β` the series of the rows
`tabRow c k β` on the window `2L` (`tableRows_neg_intermediateTable`): the subtracted table of the
even residual pairings.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.Nonuniqueness.FiniteRank (rowCombination laurentCos_rowCombination
  laurentSin_rowCombination intermediateTable eval_intermediateTable thetaMode thetaKind
  thetaFreq LaurentShape)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval laurentEval_rowCombination)

variable {Kt L : ℕ} (c : Fin 3 → Fin (Kt + 1) → Fin L → ℝ)

/-- The angular rows `cos (2lθ)`, `sin (2lθ)`, `sin ((2l+1)θ)` of the table components. -/
def tabTheta (L : ℕ) (k : Fin 3) (l : Fin L) : ℕ → ℝ :=
  match k with
  | 0 => cosLaurent (2 * L) (2 * l) 1
  | 1 => sinLaurent (2 * L) (2 * l) 1
  | 2 => sinLaurent (2 * L) (2 * l + 1) 1

/-- The rows of the negated table at `β`. -/
def tabRow (k : Fin 3) (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ -∑ m : Fin (Kt + 1), c k m l * Real.cos (2 * m * β)) (tabTheta L k)

/-- The three table angular rows synthesize their prescribed modes: `cos (2*l*θ)`, `sin (2*l*θ)` and
`sin ((2*l+1)*θ)` for radial, polar and swirl components. -/
theorem laurentEval_tabTheta (k : Fin 3) (l : Fin L) (θ : ℝ) :
    laurentEval (evIsCos k) (2 * L) (tabTheta L k l) θ = thetaMode k l θ := by
  fin_cases k
  · simp [evIsCos, laurentEval, tabTheta, thetaMode, thetaKind, thetaFreq,
      laurentCos_cosLaurent (show 2 * (l : ℕ) ≤ 2 * L by omega)]
  · simp [evIsCos, laurentEval, tabTheta, thetaMode, thetaKind, thetaFreq,
      laurentSin_sinLaurent (show 2 * (l : ℕ) ≤ 2 * L by omega)]
  · simp [evIsCos, laurentEval, tabTheta, thetaMode, thetaKind, thetaFreq,
      laurentSin_sinLaurent (show 2 * (l : ℕ) + 1 ≤ 2 * L by omega)]

/-- If the ambient radial table contains degree `2*Kt`, the negated intermediate table has the
stated Laurent rows, component symmetry and parity needed for subtraction from an even residual. -/
theorem tableRows_neg_intermediateTable {N M K : ℕ} (hβ : 2 * Kt ≤ 2 * N + 2 * M + 6)
    :
    TableRows (N := N) (M := M) (K := K) (L := L) (fun k ↦ -(intermediateTable c k).resize)
      (fun k β ↦ tabRow c k β) where
  eval_eq k β θ := by
    have hθ : 2 * L ≤ 2 * K + 2 * L + 1 := by omega
    rw [eval_neg, eval_resize hβ hθ, eval_intermediateTable, tabRow,
      laurentEval_rowCombination, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [laurentEval_tabTheta, neg_mul, sum_mul]
  shape k β := by
    fin_cases k
    · exact FiniteRank.IsLaurentSymm.rowCombination (fun _ ↦ isLaurentSymm_cosLaurent _ _ _) _
    · exact FiniteRank.IsLaurentAnti.rowCombination (fun _ ↦ isLaurentAnti_sinLaurent _ _ _) _
    · exact FiniteRank.IsLaurentAnti.rowCombination (fun _ ↦ isLaurentAnti_sinLaurent _ _ _) _
  parity k β := by
    fin_cases k
    · exact FiniteRank.HasLaurentParity.rowCombination
        (fun _ ↦ hasLaurentParity_cosLaurent_of (by simp [tabParity]) _) _
    · exact FiniteRank.HasLaurentParity.rowCombination
        (fun _ ↦ hasLaurentParity_sinLaurent_of (by simp [tabParity]) _) _
    · exact FiniteRank.HasLaurentParity.rowCombination
        (fun _ ↦ hasLaurentParity_sinLaurent_of (by simp [tabParity]) _) _

end NavierStokes.Nonuniqueness.EvenResidual
