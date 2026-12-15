import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.ObservedVelocity
import BoussinesqBlowup.Boundary.Stability.AxisMean.Formal.Stream
import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.OriginModes
import PDE.Fluid.Incompressible.HalfPlane.FarHessian
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.OriginPlateau

/-!
# The physical remainder quotients on the first rectangle

## Motivation
Can one mixed-derivative height bound both velocity quotients after the finite-rank subtraction?

## The idea
Twice the quartic harmonic has exactly the Taylor velocity and zero origin strain. Subtract it
from the stream with the common mode coefficient. Only the two spatial prefixes need agree
with the physical remainder; the polynomial continuation therefrom need not be a Poisson stream.

## Main results
* `VelocityApproximation.abs_remainder_ratio_on_origin_ray` (all): the local identification test.
* `VelocityApproximation.HasModes.abs_remainder_ratio_on_first_rectangle` (family):
  on the first rectangle the prescribed modes supply this identification for finite-energy sources.

## Relations
Uses `partialDeriv_partialDeriv_quarticHarmonic`, `abs_strainFreeRatio_le_rayAverage`
and `VelocityApproximation.HasModes.approx_on_origin_plateau`.

## What stays open
The mixed height must enclose the correct physical sources at the same history. It is not a
signed damping margin.
-/

open Set PDE PDE.Common PDE.Analysis.Approximation IncompressibleFlow GreenFunction

namespace Boussinesq.BoundaryBlowup

private theorem quartic_regular : ContDiff ℝ 2 quarticHarmonic := by
  have proj (i : Fin 2) := (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).contDiff (n := 2)
  exact ((((proj 0).pow 3).mul (proj 1)).sub ((proj 0).mul ((proj 1).pow 3))).div_const 6

/-- Twice the quartic harmonic generates all five Taylor coefficients on the closed half-plane.
This fixes the factor and sign before the mode is subtracted from any stream. -/
theorem taylorCoefficient_eq_twice_streamVelocity (f : VelocityComponent) {z : ℝ^2}
    (hz : 0 ≤ z 1) : taylorCoefficient f z = 2 * streamVelocity quarticHarmonic f z := by
  have hu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have proj (i : Fin 2) := (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).hasFDerivAt (x := z)
  have grad := ((((proj 0).pow 3).mul (proj 1)).sub ((proj 0).mul ((proj 1).pow 3))).mul_const
    (6⁻¹ : ℝ)
  have first (i : Fin 2) := grad.hasFDerivWithinAt.partialDerivWithin_eq i (hu z hz)
  have second (i j : Fin 2) := (partialDerivWithin_partialDerivWithin_of_contDiff i j
    quartic_regular hu hz).trans (partialDeriv_partialDeriv_quarticHarmonic i j z)
  have same : quarticHarmonic = fun q : ℝ^2 ↦ (q 0 ^ 3 * q 1 - q 0 * q 1 ^ 3) * 6⁻¹ := by
    funext q; simp [quarticHarmonic, div_eq_mul_inv]
  cases f
  · change _ = 2 * -partialDerivWithin 1 _ _ z
    rw [same]; erw [first 1]
    simp [taylorCoefficient]; ring
  · change _ = 2 * partialDerivWithin 0 _ _ z
    rw [same]; erw [first 0]
    simp [taylorCoefficient]; ring
  all_goals simp [taylorCoefficient, streamVelocity, second, quarticHessian]; ring

private theorem quartic_strain_zero : streamStrain quarticHarmonic = 0 := by
  rw [streamStrain_eq_neg_partialDerivWithin quartic_regular.contDiffOn,
    partialDerivWithin_partialDerivWithin_of_contDiff 1 0 quartic_regular
      (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1) (by simp),
    partialDeriv_partialDeriv_quarticHarmonic]
  simp [quarticHessian]

/-- A single physical mixed height bounds the corresponding velocity quotient on a ray. Only
the endpoint planar mode and the interior mixed modes need share the Taylor coefficient. -/
theorem VelocityApproximation.abs_remainder_ratio_on_origin_ray (A : VelocityApproximation)
    {source stream : ℝ^2 → ℝ} (axis : Fin 2) {z : ℝ^2} (hz : z ∈ quadrant)
    (reg : ContDiffOn ℝ 2 stream {y | 0 ≤ y 1})
    (wall : ∀ q : ℝ^2, q axis = 0 → 0 < q axis.rev → stream q = 0) {coef price : ℝ}
    (site : A.approx source (planarComponent axis) z =
      coef * taylorCoefficient (planarComponent axis) z)
    (along : ∀ t ∈ Ioo 0 (z axis), A.approx source .ux (coordinateLine axis z t) =
      coef * taylorCoefficient .ux (coordinateLine axis z t))
    (mixed : ∀ t ∈ Ioo 0 (z axis),
      |A.remainder source stream .ux (coordinateLine axis z t)| ≤ price) :
    |A.remainder source stream (planarComponent axis) z / z axis| ≤ price := by
  let eff := stream - (2 * coef) • quarticHarmonic
  have smooth : ContDiffOn ℝ 2 eff {y | 0 ≤ y 1} :=
    reg.sub (contDiffOn_const.smul quartic_regular.contDiffOn)
  have zero (q : ℝ^2) (hq : q axis = 0) (other : 0 < q axis.rev) : eff q = 0 := by
    simp only [eff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wall q hq other]
    fin_cases axis
    · change q 0 = 0 at hq
      simp [quarticHarmonic, hq]
    · change q 1 = 0 at hq
      simp [quarticHarmonic, hq]
  have agree (f : VelocityComponent) {q : ℝ^2} (hq : 0 ≤ q 1)
      (mode : A.approx source f q = coef * taylorCoefficient f q) :
      A.remainder source stream f q = strainFreeVelocity eff f q := by
    rw [VelocityApproximation.remainder, mode, taylorCoefficient_eq_twice_streamVelocity f hq,
      strainFreeVelocity_sub_smul_of_zero_strain reg quartic_regular.contDiffOn
        quartic_strain_zero (2 * coef) f q]
    ring
  have axispos : 0 < z axis := by
    fin_cases axis
    · exact hz.1
    · exact hz.2
  let cost := fun t ↦ |strainFreeVelocity eff .ux (coordinateLine axis z t)|
  have test : RayAverageBound cost (z axis) price := by
    apply RayAverageBound.of_uniform axispos
    intro t ht
    have hq : 0 ≤ coordinateLine axis z t 1 := by
      fin_cases axis <;> simp [coordinateLine, hz.2.le, ht.1.le]
    change |strainFreeVelocity eff .ux _| ≤ price
    rw [← agree .ux hq (along t ht)]
    exact mixed t ht
  have result := abs_strainFreeRatio_le_rayAverage axis hz smooth zero
    (strain := streamStrain eff) test (fun _ _ ↦ le_rfl)
  rw [agree _ hz.2.le site]
  fin_cases axis <;> exact result

/-- For an identified odd finite-energy source on the first rectangle, its mixed remainder
alone controls either normal quotient. The prefixes inherit the same cutoffs as the site. -/
theorem VelocityApproximation.HasModes.abs_remainder_ratio_on_first_rectangle
    {A : VelocityApproximation} {p : VelocityModeParameters} (modes : A.HasModes p)
    {b : VelocityBudget A} (cert : VelocityCertificates A b) {source stream : ℝ^2 → ℝ}
    (odd : IsTangentiallyOdd source) (energy : energy₃ ⟨source, 0, 0⟩ < ⊤)
    (axis : Fin 2) {z : ℝ^2} (hz : z ∈ quadrant) (reg : ContDiffOn ℝ 2 stream {y | 0 ≤ y 1})
    (wall : ∀ q : ℝ^2, q axis = 0 → 0 < q axis.rev → stream q = 0)
    (oo : StrictMono p.originPoint) (ou : StrictMono p.uPoint) (ox : StrictMono p.uxPoint)
    (height : 0 < p.height) (vert : z 1 ≤ p.height) (ho : z 0 ≤ p.originPoint 0)
    (hu : z 0 ≤ p.uPoint 0) (hx : z 0 ≤ p.uxPoint 0) {price : ℝ}
    (mixed : ∀ t ∈ Ioo 0 (z axis),
      |A.remainder source stream .ux (coordinateLine axis z t)| ≤ price) :
    |A.remainder source stream (planarComponent axis) z / z axis| ≤ price := by
  have value (f : VelocityComponent) (q : ℝ^2) (left : 0 ≤ q 0) (right : q 0 ≤ z 0)
      (upper : q 1 ≤ z 1) := modes.approx_on_origin_plateau cert odd energy f q
    (boundaryPartialSum_eq_one_of_first oo height ((abs_of_nonneg left).le.trans (right.trans ho))
      (upper.trans vert) 0)
    (boundaryPartialSum_eq_one_of_first ox height ((abs_of_nonneg left).le.trans (right.trans hx))
      (upper.trans vert))
    (boundaryPartialSum_eq_one_of_first ou height ((abs_of_nonneg left).le.trans (right.trans hu))
      (upper.trans vert))
  refine A.abs_remainder_ratio_on_origin_ray axis hz reg wall
    (value _ z hz.1.le le_rfl le_rfl) ?_ mixed
  intro t ht
  apply value
  all_goals fin_cases axis <;> simp_all [coordinateLine, hz.1.le]; linarith [ht.1, ht.2]

end Boussinesq.BoundaryBlowup
