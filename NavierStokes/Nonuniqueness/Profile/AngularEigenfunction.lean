/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.AngularConversion
public import NavierStokes.Nonuniqueness.Profile.SpectralReconstruction

/-!
# The angular spectral equation of the exact conversion matrix

Each row of the exact conversion matrix is the even Legendre cosine series of degree
`2(l + 1)`, which solves the weighted spherical angular equation. The scalar and polar
evaluators therefore satisfy the flux identity `(sin θ · polar)' = μ_l sin θ · scalar`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- The polar angular evaluator has the finite differentiated cosine expansion. -/
theorem hasDerivAt_polarAngularBasis (L : ℕ) (l : Fin L) (θ : ℝ) :
    HasDerivAt (polarAngularBasis L l)
      (∑ j : Fin (L + 1), (2 * (j : ℝ)) ^ 2 * (evenAngularConversion L l j : ℝ) *
        Real.cos (2 * (j : ℝ) * θ)) θ := by
  convert HasDerivAt.sum (u := Finset.univ) (fun (j : Fin (L + 1)) _ ↦
    (((hasDerivAt_id θ).const_mul (2 * (j : ℝ))).sin.const_mul
      (2 * (j : ℝ) * (evenAngularConversion L l j : ℝ)))) using 1
  · ext t
    simp only [polarAngularBasis, Finset.sum_apply, id_eq]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [id_eq]
    ring

/-- The exact source conversion satisfies the spherical angular eigenfunction equation
in its nonsingular weighted form. -/
theorem hasDerivAt_angularFlux (L : ℕ) (l : Fin L) (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.sin t * polarAngularBasis L l t)
      (evenAngularEigenvalue l * Real.sin θ * scalarAngularBasis L l θ) θ := by
  have hμ : (2 * ((l.val + 1 : ℕ) : ℝ)) * (2 * ((l.val + 1 : ℕ) : ℝ) + 1) =
      evenAngularEigenvalue l := by
    simp only [Nat.cast_add, Nat.cast_one, evenAngularEigenvalue]
    ring
  have hzero := PDE.Analysis.sum_cosineModeResidual_evenCosineCoefficient (l.val + 1) L
    (by omega) θ
  rw [← Fin.sum_univ_eq_sum_range, hμ] at hzero
  change (∑ j : Fin (L + 1), PDE.Analysis.cosineModeResidual (evenAngularEigenvalue l)
    (evenAngularConversion L l j) (2 * (j : ℝ)) θ) = 0 at hzero
  have heq : evenAngularEigenvalue l * Real.sin θ * scalarAngularBasis L l θ -
      (Real.cos θ * polarAngularBasis L l θ + Real.sin θ *
        (∑ j : Fin (L + 1), (2 * (j : ℝ)) ^ 2 * (evenAngularConversion L l j : ℝ) *
          Real.cos (2 * (j : ℝ) * θ))) =
      ∑ j : Fin (L + 1), PDE.Analysis.cosineModeResidual (evenAngularEigenvalue l)
        (evenAngularConversion L l j) (2 * (j : ℝ)) θ := by
    simp only [scalarAngularBasis, polarAngularBasis, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold PDE.Analysis.cosineModeResidual
    ring
  have hd := (Real.hasDerivAt_sin θ).mul (hasDerivAt_polarAngularBasis L l θ)
  convert hd using 1
  linarith only [heq, hzero]

end NavierStokes.SpectralProfile
