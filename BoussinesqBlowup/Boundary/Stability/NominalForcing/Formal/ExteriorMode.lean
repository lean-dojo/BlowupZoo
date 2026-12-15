module

public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.ExteriorTransport
public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.OuterSources
public import BoussinesqBlowup.Boundary.Interfaces.NominalFiniteRankPrice
public import BoussinesqBlowup.Boundary.Interfaces.FarFieldCertificates
public import BoussinesqBlowup.Boundary.Interfaces.SeparatedModes

/-!
# The exterior price of the nonlinear finite-rank forcing

## Motivation
Why does Supplement I omit the entire nonlinear range term beyond the final mesh knot?

## The idea
The corrected range is a sum of supported states. Beyond their common box both the
range and its derivatives vanish. The strain and the origin jets can be nonzero, but
each jet multiplies a localized direction that vanishes there independently.

## Main results
* `FiniteRankData.SeparatedSolution.solution_zero_of_basis_zero` (family): support of a mode.
* `FiniteRankData.jetCorrectedVelocityTerm_zero_outside` (family): the entire exterior forcing.
* `FrozenProfile.nominalFiniteRankPrice_zero_extension_iff` (family): only test the support box.

## Relations
Uses `FiniteRankData.duhamelSum_component_eq_zero`, the corresponding within-derivative
vanishing, and `nonlinearRange_eq_zero_of_outerCoord`.

## What stays open
Identification of the corrected numerical basis on the common mesh and the other exterior costs.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE Set

/-- At a point where every spatial basis value vanishes, the corrected response does too,
regardless of its temporal coefficients. This is the construction behind (8.8). -/
theorem FiniteRankData.SeparatedSolution.solution_zero_of_basis_zero {D : FiniteRankData}
    (repr : D.SeparatedSolution) (m : D.Mode) (time : ℝ) (j : Fin 3) (x : ℝ^2)
    (basis : ∀ k, (repr.field m k).component j x = 0) : (D.solution m time).component j x = 0 := by
  simp [repr.solution_eq, PerturbationState.sum_component, PerturbationState.smul_component, basis]

/-- Outside both supports the jet-corrected forcing of the Duhamel range is exactly zero
for every velocity and strain, even on the wall. No support is required of the stream. -/
theorem FiniteRankData.jetCorrectedVelocityTerm_zero_outside {D : FiniteRankData}
    {a : D.Mode → ℝ → ℝ} {time radius : ℝ} (ht : 0 ≤ time)
    (hjet : (nonlinearCutoffScale 1 : ℝ) ≤ radius)
    (modes : ∀ m s j (y : ℝ^2), 0 ≤ s → 0 ≤ y 1 → (radius < |y 0| ∨ radius < y 1) →
      (D.solution m s).component j y = 0) (velocity : VelocityComponent → ℝ^2 → ℝ)
    (strain : ℝ) (j : Fin 3) {x : ℝ^2} (hx : 0 ≤ x 1) (out : radius < |x 0| ∨ radius < x 1) :
    (jetCorrectedVelocityTerm velocity strain (D.duhamelSum a time)).component j x = 0 := by
  have val := fun k ↦ D.duhamelSum_component_eq_zero (a := a) modes ht k hx out
  have slope := fun d ↦
    D.partialDerivWithin_duhamelSum_eq_zero_of_outside (a := a) ht modes d j hx out
  have cut : (nonlinearRange j).component j x = 0 := by
    obtain hor | ver := out
    · exact nonlinearRange_eq_zero_of_outerCoord (i := 0) (hjet.trans_lt hor) j j
    · have high : (nonlinearCutoffScale 1 : ℝ) < |x 1| := by
        rw [abs_of_nonneg hx]; exact hjet.trans_lt ver
      exact nonlinearRange_eq_zero_of_outerCoord high j j
  simp only [jetCorrectedVelocityTerm, PerturbationState.sub_component, Pi.sub_apply,
    velocityTerm_component, sum_smul_nonlinearRange_component, transportTerm, slope, cut,
    mul_zero, add_zero, neg_zero, zero_add, sub_zero]
  have omega : (D.duhamelSum a time).omega x = 0 := val 0
  have eta : (D.duhamelSum a time).eta x = 0 := val 1
  have xi : (D.duhamelSum a time).xi x = 0 := val 2
  fin_cases j <;> simp [stretchTerm, omega, eta, xi]

/-- Testing the zero extension of a price throughout the quadrant is exactly testing its
values on the support square. In particular no exterior velocity-price certificate is needed. -/
theorem FrozenProfile.nominalFiniteRankPrice_zero_extension_iff
    {P : FrozenProfile} {D : FiniteRankData}
    (caps : D.Mode → ℝ) (price : Fin 3 → ℝ^2 → ℝ)
    {radius : ℝ} (hjet : (nonlinearCutoffScale 1 : ℝ) ≤ radius)
    (modes : ∀ m s j (y : ℝ^2), 0 ≤ s → 0 ≤ y 1 → (radius < |y 0| ∨ radius < y 1) →
      (D.solution m s).component j y = 0) :
    P.HasNominalFiniteRankPrice D caps (fun j ↦ (boxRegion radius).indicator (price j)) ↔
      P.HasNominalFiniteRankPriceOn D caps price (boxRegion radius) := by
  constructor
  · intro paid time ht coeff rem whole first both hc hb energy odd stream split strain j x hx
    simpa [hx] using
      paid time ht coeff rem whole first both hc hb energy odd stream split strain j x hx.1
  · intro paid time ht coeff rem whole first both hc hb energy odd stream split strain j x hx
    by_cases inside : x ∈ boxRegion radius
    · simpa [inside] using
        paid time ht coeff rem whole first both hc hb energy odd stream split strain j x inside
    · have out : radius < |x 0| ∨ radius < x 1 := by
        by_contra! h
        exact inside ⟨hx, (le_abs_self _).trans h.1, h.2⟩
      have zero := D.jetCorrectedVelocityTerm_zero_outside (a := coeff) ht hjet modes
        (P.modifiedVelocity both) (P.modifiedStrain both) j hx.2.le out
      change |(jetCorrectedVelocityTerm _ _ _).component j x| * _ ≤ _
      simp [inside, zero]

end Boussinesq.BoundaryBlowup
