import BoussinesqBlowup.Boundary.Stability.ModeErrors
import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.Frozen
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ControlPairing

/-!
# The mode integrals at the two Poisson errors

## Motivation
Which identifications of the stored velocity functionals do the actual error sources need?

## The idea
The frozen error has finite energy. The evolved error is a finite sum of corrected spatial
fields, so linear agreement on these generators suffices for any continuous history.

## Main results
* `FrozenProfile.Spec.approx_poissonErrorRemainder_eq` (construction): the frozen approximation.
* `FiniteRankData.SeparatedSolution.functional_modeErrorSum_eq_integral` (family): a finite
  list of scalar comparisons suffices on the evolved error.

* `FiniteRankData.SeparatedSolution.approx_modeErrorSum_eq_of_energy` (family): agreement at the
  actual convolution on its finite-energy domain.

## Relations
Uses `VelocityApproximation.HasModes.approx_eq_of_energy` and `SeparatedSolution.modeErrorSum_eq`.

## What stays open
The canonical row is a linear extension off its integration domain. Agreement on the
generators is not proved, and is an equality of integrals only on integrable generators.
-/

open MeasureTheory PDE Set
open scoped ENNReal
namespace Boussinesq.BoundaryBlowup

/-- The supplied and kernel-defined approximations agree at the corrected frozen Poisson
error, the actual source of both localized velocity rows. -/
theorem FrozenProfile.Spec.approx_poissonErrorRemainder_eq {P : FrozenProfile} (hP : P.Spec)
    {A : VelocityApproximation} {p : VelocityModeParameters} (hm : A.HasModes p)
    {v : VelocityBudget A} (hV : VelocityCertificates A v) {b : ResidualBudget}
    (hR : ResidualCertificates P A b) {e : PoissonErrorBudget v}
    (hE : PoissonErrorCertificates P A v e)
    (f : VelocityComponent) (x : ℝ^2) : A.approx P.poissonErrorRemainder f x =
      p.integralApproximation.approx P.poissonErrorRemainder f x := by
  have h := hP.energy₃_poissonErrorRemainder_lt_top hR hE
  exact hm.approx_eq_of_energy h
    (fun i ↦ hV.functional_eq i _ hP.isTangentiallyOdd_poissonErrorRemainder h) hV.kernel_le f x

/-- Equality of a stored functional with its prescribed kernel functional on the corrected
spatial generators propagates to the assembled mode error. Only that last pairing has to
be integrable; its convergence follows from (5.66) on the elliptic control class. -/
theorem FiniteRankData.SeparatedSolution.functional_modeErrorSum_eq_integral
    {D : FiniteRankData} (R : D.SeparatedSolution) (p : VelocityModeParameters)
    (i : Fin p.rank) (L : (ℝ^2 → ℝ) →ₗ[ℝ] ℝ)
    (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (hrow : ∀ m k, L (R.fieldErrorRemainder m k) =
      p.integralApproximation.functional i (R.fieldErrorRemainder m k))
    (hi : IntegrableOn (fun y ↦ D.modeErrorSum a t y * p.kernel i y) quadrant) :
    L (D.modeErrorSum a t) = ∫ y in quadrant, D.modeErrorSum a t y * p.kernel i y := by
  rw [← p.integralApproximation_functional i hi, R.modeErrorSum_eq h3 h4 ht hc]
  simp only [map_sum, map_smul, hrow]

/-- A supplied approximation agrees with the kernel construction at the physical evolved
Poisson error as soon as its pure-vorticity energy is finite. Only the identification of
functionals and their kernel budgets enter; no velocity-remainder inequality is used. -/
theorem FiniteRankData.SeparatedSolution.approx_modeErrorSum_eq_of_energy
    {P : FrozenProfile} {D : FiniteRankData} (R : D.SeparatedSolution)
    {bs : SpaceTimeBudget D} (hS : SpaceTimeSpec P D bs)
    (hq : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : energy₃ ⟨D.modeErrorSum a t, 0, 0⟩ < ⊤)
    {A : VelocityApproximation} {p : VelocityModeParameters} (hm : A.HasModes p)
    (hid : ∀ (i : Fin A.rank) (ω : ℝ^2 → ℝ), IsTangentiallyOdd ω → energy₃ ⟨ω, 0, 0⟩ < ⊤ →
      A.functional i ω = ∫ y in quadrant, ω y * A.kernel i y)
    {c : Fin A.rank → ℝ} (hb : ∀ i, ∫⁻ y in quadrant,
      ENNReal.ofReal (|A.kernel i y| / functionalWeight y) ≤ ENNReal.ofReal (c i))
    (f : VelocityComponent) (x : ℝ^2) : A.approx (D.modeErrorSum a t) f x =
      p.integralApproximation.approx (D.modeErrorSum a t) f x :=
  hm.approx_eq_of_energy hf (fun i ↦ hid i _ (isTangentiallyOdd_modeErrorSum hS R hq hN a ht) hf)
    hb f x

end Boussinesq.BoundaryBlowup
