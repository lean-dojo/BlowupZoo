/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Energy
public import DeGregorio.LinearStability.Estimates.HigherOrder

/-!
# Domain of the derivative-energy transport identity

The transport identity needs two integrable terms and vanishing endpoint fluxes.
These hypotheses depend on the weight and the solution, without choosing a
reference profile. The damping coefficient supplies the first integrability
condition through its defining identity.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DeGregorio.LinearStability

/-- Classical spatial data for the derivative-energy transport integration by parts.
The traces are interior limits rather than the totalized endpoint values. -/
structure DerivativeTransportDomain (L c : ℝ) (u q psi : ℝ → ℝ) : Prop where
  /-- The first derivative of q is differentiable at every interior point of (0, L). -/
  derivative : ∀ x ∈ Ioo 0 L, HasDerivAt (deriv q) (deriv (deriv q) x) x
  /-- The transport weight factor ψ is differentiable at every interior point of (0, L). -/
  weight_derivative : ∀ x ∈ Ioo 0 L, HasDerivAt psi (deriv psi x) x
  /-- The derivative of the transport weight times (q′)² is integrable on (0, L). -/
  derivative_term : IntegrableOn
    (fun x ↦ transportWeightDerivative c u (deriv u) psi (deriv psi) x * deriv q x ^ 2)
    (Ioo 0 L)
  /-- The transport weight times 2q′q″ is integrable on (0, L). -/
  transport_term : IntegrableOn
    (fun x ↦ transportWeight c u psi x * (2 * deriv q x * deriv (deriv q) x)) (Ioo 0 L)
  /-- The weighted derivative-energy flux tends to zero as x approaches zero from the right. -/
  left_flux : Tendsto (fun x ↦ transportWeight c u psi x * deriv q x ^ 2) (𝓝[>] 0) (𝓝 0)
  /-- The weighted derivative-energy flux tends to zero as x approaches L from the left. -/
  right_flux : Tendsto (fun x ↦ transportWeight c u psi x * deriv q x ^ 2) (𝓝[<] L) (𝓝 0)

/-- The first transport integrability condition follows from the damping field
when the derivative damping coefficient is used. -/
theorem integrable_transportWeightDerivative_of_damping
    {L c : ℝ} {u uX psi psiX qX : ℝ → ℝ}
    (hpsi : ∀ x ∈ Ioo 0 L, psi x ≠ 0)
    (hd : IntegrableOn
      (fun x ↦ derivativeDampingCoefficient c u uX psi psiX x * psi x * qX x ^ 2)
      (Ioo 0 L)) :
    IntegrableOn (fun x ↦ transportWeightDerivative c u uX psi psiX x * qX x ^ 2)
      (Ioo 0 L) := by
  apply (hd.const_mul 2).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [derivativeDampingCoefficient_mul_weight (hpsi x hx)]
  ring

end DeGregorio.LinearStability
