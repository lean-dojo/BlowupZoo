/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedTrig
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Moments

/-!
# Derivative bounds of the velocity gradient in compactified coordinates

For a candidate `B`, the frame matrix of the velocity derivative is given by the tables
`B.gradientTrig i j` in the compactified radius `β` and the polar angle `θ`. Each mixed partial
derivative `∂_β^a ∂_θ^b` of an entry is bounded at every point by the coefficient moment
`B.gradientMoment i j a b = ∑ |c_{klmn}| m ^ a n ^ b` of its table
(`CandidateCoefficients.abs_mixedDeriv_gradientTrig_le`). For the frozen candidate the
moments are finite sums of exact rationals: the moments of the rational tables
`CompactifiedTrig.gradient 22` of the refined arrays (`gradientMoment_eq_rational`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {M L : ℕ}

namespace CandidateCoefficients

variable (B : CandidateCoefficients M L)

/-- The coefficient moment `∑ |c| k ^ a l ^ b` of the gradient table `(i, j)`. -/
def gradientMoment (i j : Fin 3) (a b : ℕ) : ℝ := (B.gradientTrig i j).moment a b

/-- Every mixed partial derivative of a gradient table is bounded by its coefficient moment. -/
theorem abs_mixedDeriv_gradientTrig_le (i j : Fin 3) (a b : ℕ) (β θ : ℝ) :
    |iteratedDeriv a (fun t ↦ iteratedDeriv b (fun u ↦ (B.gradientTrig i j).eval t u) θ) β| ≤
      B.gradientMoment i j a b :=
  abs_iteratedDeriv_iteratedDeriv_eval_le_moment _ a b β θ

end CandidateCoefficients

open Nonuniqueness

/-- The coefficient moments of the gradient tables of the frozen candidate. -/
def gradientMoment (i j : Fin 3) (a b : ℕ) : ℝ := frozenCandidate.gradientMoment i j a b

/-- Every mixed partial derivative `∂_β^a ∂_θ^b` of a gradient table of the frozen candidate is
bounded by its coefficient moment at every point. The compensation certificate uses the orders
up to two, but the coefficient-moment estimate holds at every order. -/
theorem abs_mixedDeriv_gradientTrig_le (i j : Fin 3) (a b : ℕ) (β θ : ℝ) :
    |iteratedDeriv a (fun t ↦ iteratedDeriv b
        (fun u ↦ (frozenCandidate.gradientTrig i j).eval t u) θ) β| ≤
      gradientMoment i j a b :=
  frozenCandidate.abs_mixedDeriv_gradientTrig_le i j a b β θ

/-- The moments of the frozen candidate are those of the rational gradient tables of the
refined arrays. -/
theorem gradientMoment_eq_rational (i j : Fin 3) (a b : ℕ) :
    gradientMoment i j a b =
      (CompactifiedTrig.gradient (22 : ℚ) refinedVelocityTable i j :
        TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).moment a b := by
  rw [gradientMoment, CandidateCoefficients.gradientMoment, frozenCandidate_gradientTrig,
    moment_map _ (fun c ↦ by simp)]

end NavierStokes.SpectralProfile
