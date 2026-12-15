module

public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.NumericalStream
public import BoussinesqBlowup.Boundary.Stability.CombinedVelocity

/-!
# The two receipts for the full strain-free velocity

## Motivation
How do the frozen and evolving Poisson errors enter the same finite-rank transport velocity?

## The idea
Separate the approximation of each corrected vorticity from its remainder. The evolving
quartic has zero origin strain, so its counterterm uses the ordinary velocity. Keep the
same coefficients, component and point when combining the two estimates.

## Main results
* `abs_combinedVelocity_le_of_numerical_stream` (family): the two observed prices bound the
  full strain-free velocity without assuming that either Poisson error vanishes.

## Relations
Uses `strainFreeVelocity_combined_eq` and `strainFreeVelocity_numerical_modeStream`.

## What stays open
Identification of the numerical interval enclosures for each price and its transport product.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE PDE.Common

/-- Subtracting a multiple of a zero-strain stream subtracts the same multiple of its ordinary
velocity in every strain-free component. This keeps the jet correction signed. -/
theorem strainFreeVelocity_sub_smul_of_zero_strain {first carrier : ℝ^2 → ℝ}
    (hf : ContDiffOn ℝ 2 first {y | 0 ≤ y 1}) (hc : ContDiffOn ℝ 2 carrier {y | 0 ≤ y 1})
    (zero : streamStrain carrier = 0) (jet : ℝ) (f : VelocityComponent) (x : ℝ^2) :
    strainFreeVelocity (first - jet • carrier) f x =
      strainFreeVelocity first f x - jet * streamVelocity carrier f x := by
  have linear := strainFreeVelocity_sum_smul Finset.univ ![(1 : ℝ), -jet] ![first, carrier]
    (by intro index _; fin_cases index <;> assumption) f x
  have eqn : strainFreeVelocity carrier f x = streamVelocity carrier f x := by
    cases f <;> simp [strainFreeVelocity_u_eq, strainFreeVelocity_v_eq, strainFreeVelocity_ux_eq,
      strainFreeVelocity_uy_eq, strainFreeVelocity_vx_eq, zero]
  simpa [Fin.sum_univ_two, eqn, sub_eq_add_neg] using linear

namespace FiniteRankData.SeparatedSolution

variable {D : FiniteRankData} (R : D.SeparatedSolution) {a : D.Mode → ℝ → ℝ} {t : ℝ}

/-- At one component and site, add the prices of the combined remainders and the corrected
numerical velocity. The latter contains both (signed) jet counterterms, not the ODE strain. -/
theorem abs_combinedVelocity_le_of_numerical_stream {P : FrozenProfile} (hP : P.Spec)
    (A : VelocityApproximation) (ω₁ ψ₁ : ℝ^2 → ℝ) (h₁ : ContDiffOn ℝ 2 ψ₁ {y | 0 ≤ y 1})
    (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (f : VelocityComponent) (x : ℝ^2)
    {remainderPrice numericalPrice : ℝ}
    (hr : |P.modifiedRemainder A ω₁ ψ₁ f x +
      A.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t) f x| ≤ remainderPrice)
    (hn : |A.approx (fun y ↦ ω₁ y + P.poissonErrorRemainder y) f x +
      A.approx (D.modeErrorSum a t) f x +
      strainFreeVelocity (∑ m, streamDuhamel (a m) (D.numericalStream m) t) f x -
      (∑ m, ∑ k, R.remainderCoeff a m k t * mixedDerivAtOrigin (R.fieldError m k)) *
        streamVelocity modeErrorCorrector f x -
      mixedDerivAtOrigin P.poissonError * streamVelocity poissonCorrector f x| ≤ numericalPrice) :
    |strainFreeVelocity (fun y ↦ ψ₁ y +
      (∑ m, streamDuhamel (a m) (D.solutionStream m) t) y + P.poissonErrorStream y) f x| ≤
        remainderPrice + numericalPrice := by
  have exactReg := R.contDiff_sum_streamDuhamel_of_repr _ _ R.solutionStream_eq R.contDiff_stream
    ht hc
  have numReg := R.contDiff_sum_streamDuhamel_of_repr _ _ R.numericalStream_eq h4 ht hc
  rw [hP.strainFreeVelocity_combined_eq (ω₁ := ω₁) A h₁ exactReg.contDiffOn,
    FrozenProfile.finiteModeVelocity,
    R.strainFreeVelocity_numerical_modeStream A h3 h4 ht hc]
  rw [strainFreeVelocity_sub_smul_of_zero_strain (numReg.of_le (by norm_num)).contDiffOn
    (contDiff_modeErrorCorrector.of_le (by simp)).contDiffOn streamStrain_modeErrorCorrector]
  convert (abs_add_le _ _).trans (add_le_add hr hn) using 2; ring

end FiniteRankData.SeparatedSolution

end Boussinesq.BoundaryBlowup
