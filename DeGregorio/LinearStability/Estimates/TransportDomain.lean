/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Energy

/-!
# Singular transport domains

These are the three integrable products and two vanishing interior fluxes used
by the vorticity transport identity. Regularity and positivity are separate
hypotheses, so the domain does not require a globally differentiable weight or
vorticity. The weight derivative is an explicit witness, including for singular weights.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DeGregorio.LinearStability

/-- Product integrability and endpoint fluxes for weighted vorticity transport. -/
structure TransportIBPDomain (L c : ℝ) (u q φ φX : ℝ → ℝ) : Prop where
  /-- The derivative of the transport weight times q² is integrable on (0, L). -/
  weight_term : IntegrableOn
    (fun x ↦ transportWeightDerivative c u (deriv u) φ φX x * q x ^ 2) (Ioo 0 L)
  /-- The transport weight times 2qq′ is integrable on (0, L). -/
  transport_term : IntegrableOn
    (fun x ↦ transportWeight c u φ x * (2 * q x * deriv q x)) (Ioo 0 L)
  /-- The damping-growth integrand is integrable on (0, L). -/
  growth_term : IntegrableOn (dampingGrowthIntegrand c (deriv u) q φ) (Ioo 0 L)
  /-- The weighted transport flux q² tends to zero at the right-hand limit at zero. -/
  left_flux : Tendsto (fun x ↦ transportWeight c u φ x * q x ^ 2) (𝓝[>] 0) (𝓝 0)
  /-- The weighted transport flux q² tends to zero at the left-hand limit at L. -/
  right_flux : Tendsto (fun x ↦ transportWeight c u φ x * q x ^ 2) (𝓝[<] L) (𝓝 0)

end DeGregorio.LinearStability
