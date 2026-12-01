/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionPolynomial
public import CAS.Numerics.PackedSlots

/-!
# The interaction components at one node

Each interaction component is bilinear:
`pairPolyValue (interactionPoly c) (interactionVars t a u) = ∑_v a_v W_{cv}(t, u)` with the
coefficients `interactionCoeff` (`pairPolyValue_interactionPoly`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset
open scoped BigOperators

/-- The coefficient of the transporting value `a_v` in the interaction component `c`, from the
trigonometric values `t` (`sin β`, `cos β`, `cos θ`) and the ten transported values `u`. -/
def interactionCoeff {R : Type} [CommRing R] (t : Fin 3 → R) (u : Fin 10 → R) (c : Fin 3)
    (v : Fin 4) : R :=
  ![![t 0 * t 1 * (t 1 * u 3 - t 0 * u 0), t 1 * (u 6 - u 1), -(t 1 * u 2), 0],
    ![t 0 * t 1 * (t 1 * u 4 - t 0 * u 1), t 1 * (u 7 + u 0), -(t 1 * t 2 * u 9), 0],
    ![t 0 * t 1 * (t 1 * u 5 - t 0 * u 2), t 1 * u 8, t 1 * u 0, t 1 * t 2 * u 1]] c v

/-- Each interaction component is bilinear in the transporting values. -/
theorem pairPolyValue_interactionPoly (t : Fin 3 → ℝ) (a : Fin 4 → ℝ) (u : Fin 10 → ℝ)
    (c : Fin 3) : pairPolyValue (interactionPoly c) (interactionVars t a u) =
      ∑ v, a v * interactionCoeff t u c v := by
  fin_cases c <;>
    simp [pairPolyValue, interactionPoly, interactionVars, interactionCoeff, PairMonomial.sign,
      Fin.sum_univ_four] <;>
    ring

/-! ### The scaled integer form -/

end NavierStokes.Nonuniqueness.FiniteRank
