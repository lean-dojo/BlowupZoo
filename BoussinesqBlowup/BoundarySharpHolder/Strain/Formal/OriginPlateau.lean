import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.OriginModes
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.KernelFunctional
import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.Frozen

/-!
# The common origin velocity coefficient of a finite-energy source

## Motivation
Does cancellation of the boundary kernels survive their pairing with the actual source?

## The idea
The weighted kernel budgets imply absolute convergence of each mode on the energy domain.
The finite sum can therefore be taken inside the integral before telescoping. The surviving
polynomial depends only on the observation point, not on the integration variable.

## Main results
* `VelocityApproximation.HasModes.approx_on_origin_plateau` (all): one scalar for all channels.
* `FrozenProfile.Spec.approx_poissonError_on_first_rectangle` (construction): the fixed correction.

## Relations
Uses `VelocityModeParameters.integrableOn_mul_kernel_of_energy`,
`VelocityModeParameters.kernel_mode_sum_on_plateau` and `energy₃_poissonErrorRemainder_lt_top`.

## What stays open
No numerical value of the scalar, derivative enclosure or signed damping reserve follows here.
-/

open MeasureTheory

namespace Boussinesq.BoundaryBlowup

/-- The approximation has one origin coefficient on the common plateau for every odd,
finite-energy vorticity. Integrability follows from the existing kernel budgets. -/
theorem VelocityApproximation.HasModes.approx_on_origin_plateau {approx : VelocityApproximation}
    {params : VelocityModeParameters} (modes : approx.HasModes params)
    {budget : VelocityBudget approx} (cert : VelocityCertificates approx budget)
    {source : ℝ^2 → ℝ} (odd : IsTangentiallyOdd source) (energy : energy₃ ⟨source, 0, 0⟩ < ⊤)
    (comp : VelocityComponent) (site : ℝ^2) (origin : params.originCutoff site = 1)
    (ux : ∀ idx, boundaryPartialSum params.uxPoint params.height idx site = 1)
    (hor : ∀ idx, boundaryPartialSum params.uPoint params.height idx site = 1) :
    approx.approx source comp site = (∫ y in quadrant, source y * originKernel y) *
      taylorCoefficient comp site := by
  have point (y : ℝ^2) : ∑ idx, approx.kernel idx y * approx.mode idx comp site =
      originKernel y * taylorCoefficient comp site := by
    simp only [modes.kernel_eq, modes.mode_eq]
    exact (Fin.sum_congr' (fun i ↦ params.kernel i y * params.mode i comp site)
      modes.rank_eq).trans (params.kernel_mode_sum_on_plateau comp site y origin ux hor)
  have int (idx) : IntegrableOn (fun y ↦ source y * approx.kernel idx y) quadrant := by
    have cap := cert.kernel_le idx
    rw [modes.kernel_eq] at cap ⊢
    exact params.integrableOn_mul_kernel_of_energy _ cap energy
  rw [approx.approx_eq_integral_kernel (fun idx ↦ cert.functional_eq idx source odd energy) int,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [point, mul_assoc]

/-- The first knots and common height suffice for the stored frozen Poisson correction.
Its finite energy and oddness are consequences of the existing certificates. -/
theorem FrozenProfile.Spec.approx_poissonError_on_first_rectangle {P : FrozenProfile} (hp : P.Spec)
    {A : VelocityApproximation} {p : VelocityModeParameters} (modes : A.HasModes p)
    {b : VelocityBudget A} (cert : VelocityCertificates A b) {rb : ResidualBudget}
    (res : ResidualCertificates P A rb) {e : PoissonErrorBudget b}
    (err : PoissonErrorCertificates P A b e)
    (oo : StrictMono p.originPoint) (ou : StrictMono p.uPoint) (ox : StrictMono p.uxPoint)
    (height : 0 < p.height) (comp : VelocityComponent) (z : ℝ^2)
    (v : z 1 ≤ p.height) (ho : |z 0| ≤ p.originPoint 0) (hu : |z 0| ≤ p.uPoint 0)
    (hx : |z 0| ≤ p.uxPoint 0) : A.approx P.poissonErrorRemainder comp z =
      (∫ y in quadrant, P.poissonErrorRemainder y * originKernel y) * taylorCoefficient comp z :=
  modes.approx_on_origin_plateau cert hp.isTangentiallyOdd_poissonErrorRemainder
    (hp.energy₃_poissonErrorRemainder_lt_top res err) comp z
    (boundaryPartialSum_eq_one_of_first oo height ho v 0)
    (boundaryPartialSum_eq_one_of_first ox height hx v)
    (boundaryPartialSum_eq_one_of_first ou height hu v)

end Boussinesq.BoundaryBlowup
