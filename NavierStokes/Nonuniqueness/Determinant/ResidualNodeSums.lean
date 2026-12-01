/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualPressure
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.EnergyRows

/-!
# The velocity residual rows of an odd field

At every `β` with `sin β ≠ 0` the component `k` of the velocity residual of an odd field `B` at a
profile `A` is, in `θ`, the Laurent series of its residual row `resRow` (a cosine series for the
radial component, `resIsCos`; `eval_velocityResidualTrig_eq`), which has the shape of a Laurent
series on the window `2L + 2K + 1` and the parity `resParity k` (`resRow_shape`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile FiniteRank
  FiniteRank.OddCoefficients

variable {M L N K : ℕ} (B B' : OddCoefficients M L) (A : CandidateCoefficients N K)

/-- The residual row of component `k`. -/
def resRow (k : Fin 3) (β : ℝ) : ℕ → ℝ :=
  match k with
  | 0 => residualRow0 B A β
  | 1 => residualRow1 B A β
  | 2 => residualRow2 B A β

/-- The radial component is a cosine series, the others sine series. -/
def resIsCos (k : Fin 3) : Bool := (k : ℕ) == 0

/-- The parity of the frequencies of the residual row of component `k`. -/
def resParity (k : Fin 3) : ℕ := if (k : ℕ) = 2 then 1 else 0

/-- **The velocity residual as a Laurent series.** At `β` with `sin β ≠ 0` the component
`k` of the velocity residual is the Laurent series of its residual row in `θ`. -/
theorem eval_velocityResidualTrig_eq {β : ℝ} (hβ : Real.sin β ≠ 0) (k : Fin 3) (θ : ℝ) :
    (B.velocityResidualTrig A k : TrigPoly2 (2 * N + 1 + (2 * M + 3) + 3) (2 * K + 2 * L + 1)
      ℝ).eval β θ = laurentEval (resIsCos k) (2 * L + 2 * K + 1) (resRow B A k β) θ := by
  fin_cases k
  · exact eval_velocityResidualTrig_zero B A hβ θ
  · exact eval_velocityResidualTrig_one B A hβ θ
  · exact eval_velocityResidualTrig_two B A hβ θ

/-- The residual row of the component `k` has the shape of a Laurent series on the window
`2L + 2K + 1` and the parity `resParity k`. -/
theorem resRow_shape (k : Fin 3) (β : ℝ) :
    LaurentShape (resIsCos k) (2 * L + 2 * K + 1) (resRow B A k β) ∧
      HasLaurentParity (resParity k) (resRow B A k β) := by
  fin_cases k
  · exact residualRow0_shape B A β
  · exact residualRow1_shape B A β
  · exact residualRow2_shape B A β

end NavierStokes.Nonuniqueness.Determinant
