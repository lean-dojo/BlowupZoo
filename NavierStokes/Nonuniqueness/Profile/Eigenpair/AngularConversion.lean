/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.AngularConversion

/-!
# Odd angular conversion for the approximate eigenfunction

The source's boundary descriptors `10` and `01` use odd cosine and sine
frequencies. Their spherical-to-trigonometric conversion is the odd branch of
`che2len` in the pinned `My_Fourier.jl`, with the coefficients
`PDE.Analysis.oddCosineCoefficient` of the odd Legendre polynomials `P_{2N+1}`.
The polar evaluator is the negative derivative of the scalar evaluator.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open scoped BigOperators

/-- Finite source odd conversion matrix, with no constant cosine column. -/
def angularConversion (L : ℕ) (l j : Fin L) : ℚ :=
  PDE.Analysis.oddCosineCoefficient l.val j.val

/-- Scalar angular evaluator for the source odd spherical coefficient. -/
def scalarAngularBasis (L : ℕ) (l : Fin L) (θ : ℝ) : ℝ :=
  ∑ j : Fin L, (angularConversion L l j : ℝ) * Real.cos ((2 * (j : ℝ) + 1) * θ)

/-- Polar sine evaluator, retaining the source's negative derivative convention. -/
def polarAngularBasis (L : ℕ) (l : Fin L) (θ : ℝ) : ℝ :=
  ∑ j : Fin L, (2 * (j : ℝ) + 1) * (angularConversion L l j : ℝ) *
    Real.sin ((2 * (j : ℝ) + 1) * θ)

/-- Odd scalar and polar conversion satisfy the required exact derivative identity. -/
theorem hasDerivAt_scalarAngularBasis (L : ℕ) (l : Fin L) (θ : ℝ) :
    HasDerivAt (scalarAngularBasis L l) (-polarAngularBasis L l θ) θ := by
  convert HasDerivAt.sum (u := Finset.univ) (fun (j : Fin L) _ ↦
    (((hasDerivAt_id θ).const_mul (2 * (j : ℝ) + 1)).cos.const_mul
      (angularConversion L l j : ℝ))) using 1
  · ext t
    simp only [scalarAngularBasis, Finset.sum_apply, id_eq]
  · simp only [polarAngularBasis, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [id_eq]
    ring

end NavierStokes.SpectralProfile.Eigenpair
