/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Legendre.CosineSeries

/-!
# Exact angular evaluation matrices of the even fluid candidate

The source routine `che2len` writes the even Legendre polynomials `P_{2N}` in even
cosine modes, with the coefficients `PDE.Analysis.evenCosineCoefficient`. The `11`,
direction `1` conversion removes its constant harmonic row. The `00`, direction `1`
conversion multiplies the nonconstant cosine columns by their frequencies and evaluates
them in the sine basis, so its angular function is the negative derivative of the scalar
angular function.

These definitions reproduce the exact rational formulas in `My_Fourier.jl`,
commit `615ee6f3eca3abad7b5814fe9334bcd80bea0328` of
`HouGroup2026/3d-navier-stokes-nonuniqueness`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- One row of the even spherical-to-trigonometric angular evaluation matrix.
The constant harmonic is omitted, while the constant cosine column is retained. -/
def evenAngularConversion (L : ℕ) (l : Fin L) (j : Fin (L + 1)) : ℚ :=
  PDE.Analysis.evenCosineCoefficient (l.val + 1) j

/-- Scalar angular evaluation for a stored even spherical-harmonic coefficient. -/
def scalarAngularBasis (L : ℕ) (l : Fin L) (θ : ℝ) : ℝ :=
  ∑ j : Fin (L + 1), (evenAngularConversion L l j : ℝ) * Real.cos (2 * (j : ℝ) * θ)

/-- Polar angular evaluation in the source's sine basis.
Its sign is opposite to the derivative convention for vector spherical harmonics. -/
def polarAngularBasis (L : ℕ) (l : Fin L) (θ : ℝ) : ℝ :=
  ∑ j : Fin (L + 1), 2 * (j : ℝ) * (evenAngularConversion L l j : ℝ) *
    Real.sin (2 * (j : ℝ) * θ)

/-- The sine angular conversion used for the polar coefficients is precisely
the negative angular derivative of the scalar cosine conversion. -/
theorem hasDerivAt_scalarAngularBasis (L : ℕ) (l : Fin L) (θ : ℝ) :
    HasDerivAt (scalarAngularBasis L l) (-polarAngularBasis L l θ) θ := by
  convert HasDerivAt.sum (u := Finset.univ) (fun (j : Fin (L + 1)) _ ↦
    (((hasDerivAt_id θ).const_mul (2 * (j : ℝ))).cos.const_mul
      (evenAngularConversion L l j : ℝ))) using 1
  · ext t
    simp only [scalarAngularBasis, Finset.sum_apply, id_eq]
  · simp only [polarAngularBasis, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [id_eq]
    ring

end NavierStokes.SpectralProfile
