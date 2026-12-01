/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.AngularConversion

/-!
# Spherical equation for the odd angular basis

Each row of the odd source conversion is the odd Legendre cosine series of degree
`2l + 1`, which solves the weighted spherical angular equation with eigenvalue
`(2l+1)(2l+2)`.
This is unrelated to the temporal unstable eigenvalue of the Navier–Stokes
linearized operator.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open scoped BigOperators

/-- Spherical angular eigenvalue of the source odd degree `2l + 1`. -/
def angularEigenvalue {L : ℕ} (l : Fin L) : ℝ :=
  (2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)

/-- The polar evaluator has the exact differentiated finite sine expansion. -/
theorem hasDerivAt_polarAngularBasis (L : ℕ) (l : Fin L) (θ : ℝ) :
    HasDerivAt (polarAngularBasis L l)
      (∑ j : Fin L, (2 * (j : ℝ) + 1) ^ 2 * (angularConversion L l j : ℝ) *
        Real.cos ((2 * (j : ℝ) + 1) * θ)) θ := by
  convert HasDerivAt.sum (u := Finset.univ) (fun (j : Fin L) _ ↦
    (((hasDerivAt_id θ).const_mul (2 * (j : ℝ) + 1)).sin.const_mul
      ((2 * (j : ℝ) + 1) * (angularConversion L l j : ℝ)))) using 1
  · ext t
    simp only [polarAngularBasis, Finset.sum_apply, id_eq]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [id_eq]
    ring

/-- The exact odd source conversion solves the weighted spherical angular equation. -/
theorem hasDerivAt_angularFlux (L : ℕ) (l : Fin L) (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.sin t * polarAngularBasis L l t)
      (angularEigenvalue l * Real.sin θ * scalarAngularBasis L l θ) θ := by
  have hl : l.val < L := l.isLt
  have hzero := PDE.Analysis.sum_cosineModeResidual_oddCosineCoefficient l.val (L - 1)
    (by omega) θ
  rw [show L - 1 + 1 = L by omega, ← Fin.sum_univ_eq_sum_range] at hzero
  change (∑ j : Fin L, PDE.Analysis.cosineModeResidual (angularEigenvalue l)
    (angularConversion L l j) (2 * (j : ℝ) + 1) θ) = 0 at hzero
  have heq : angularEigenvalue l * Real.sin θ * scalarAngularBasis L l θ -
      (Real.cos θ * polarAngularBasis L l θ + Real.sin θ *
        (∑ j : Fin L, (2 * (j : ℝ) + 1) ^ 2 * (angularConversion L l j : ℝ) *
          Real.cos ((2 * (j : ℝ) + 1) * θ))) =
      ∑ j : Fin L, PDE.Analysis.cosineModeResidual (angularEigenvalue l)
        (angularConversion L l j) (2 * (j : ℝ) + 1) θ := by
    simp only [scalarAngularBasis, polarAngularBasis, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold PDE.Analysis.cosineModeResidual
    ring
  have hd := (Real.hasDerivAt_sin θ).mul (hasDerivAt_polarAngularBasis L l θ)
  convert hd using 1
  linarith only [heq, hzero]

end NavierStokes.SpectralProfile.Eigenpair
