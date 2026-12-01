/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Evolution.TimeEnergy
public import DeGregorio.LinearStability.Estimates.TimeInteraction
public import DeGregorio.LinearStability.Estimates.TransportDomain
public import DeGregorio.LinearStability.Coercivity
import CAS.ExactTactic
public import PDE.Analysis.Evolution.Time.ExponentialConvergence

/-!
# Energy production of the differentiated rescaled equation

Singular-endpoint integration by parts converts the differentiated
transport into the damping coefficient and an explicit nonlocal interaction.
After the fixed profile is split off, a supplied bound on that interaction
leaves only the perturbation damping density, as in the treatment of `NT₁` in supplementary
Section 12 of Chen, Hou and Huang. The interaction bound is a hypothesis.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 12, equations (12.2) to (12.4).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis.Evolution
open scoped Topology

namespace DeGregorio.LinearStability

section Spatial

variable {L c d : ℝ} {ω u q v φ φX : ℝ → ℝ}
variable (hL : 0 < L)
variable (hu : ∀ x ∈ Ioo 0 L, HasDerivAt u (deriv u x) x)
variable (hq : ∀ x ∈ Ioo 0 L, HasDerivAt q (deriv q x) x)
variable (hφ : ∀ x ∈ Ioo 0 L, HasDerivAt φ (φX x) x)
variable (hφpos : ∀ x ∈ Ioo 0 L, 0 < φ x)
variable (hdomain : TransportIBPDomain L c u q φ φX)
variable (hinteraction : IntegrableOn
  (fun x ↦ interactionCoefficient d d v (deriv v) ω (deriv ω) x * (q x * φ x))
  (Ioo 0 L))

include hL hu hq hφ hφpos hdomain hinteraction

/-- Exact energy production of the linearization about the current state.
Endpoint products vanish through one-sided limits; the weight itself may
diverge at either endpoint. -/
theorem integral_linearizedTransport_mul_eq :
    (∫ x in Ioo 0 L, linearizedTransport 1 c c d d ω u q v x * (q x * φ x)) =
      (∫ x in Ioo 0 L, dampingCoefficient c c u (deriv u) φ φX x *
        q x ^ 2 * φ x) + interactionTerm L d d v (deriv v) ω (deriv ω) q φ := by
  have hT : IntegrableOn (dampingTransportIntegrand c u q (deriv q) φ) (Ioo 0 L) := by
    refine (hdomain.transport_term.const_mul (-1 / 2 : ℝ)).congr ?_
    filter_upwards with x
    simp only [dampingTransportIntegrand, transportWeight]
    ring
  rw [← dampingTerm_eq_integral_dampingCoefficient hL hu hq hφ
    (fun x hx ↦ (hφpos x hx).ne') hdomain.weight_term hdomain.transport_term hdomain.growth_term
      hdomain.left_flux hdomain.right_flux]
  unfold dampingTerm interactionTerm
  have hadd := integral_add (hT.add hdomain.growth_term) hinteraction
  simp only [Pi.add_apply] at hadd
  rw [← hadd]
  apply integral_congr_ae
  filter_upwards with x
  simp only [linearizedTransport, dampingTransportIntegrand,
    dampingGrowthIntegrand, interactionCoefficient, transportProfile]
  ring

end Spatial

/-- Splitting off the fixed profile and integrating the perturbation transport
leaves only its damping density and the supplied interaction bound. The weights
may be singular at either endpoint; the transport domain supplies their flux limits. -/
theorem integral_linearizedTransport_add_base_le
    {L cBar c d β : ℝ} {ωBar uBar ω u q v φ φX : ℝ → ℝ}
    (hL : 0 < L)
    (hωBar : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ ωBar x)
    (huBar : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ uBar x)
    (hω : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ ω x)
    (hu : ∀ x ∈ Ioo 0 L, HasDerivAt u (deriv u x) x)
    (hq : ∀ x ∈ Ioo 0 L, HasDerivAt q (deriv q x) x)
    (hφ : ∀ x ∈ Ioo 0 L, HasDerivAt φ (φX x) x)
    (hφpos : ∀ x ∈ Ioo 0 L, 0 < φ x)
    (hdomain : TransportIBPDomain L c u q φ φX)
    (hactual : IntegrableOn (fun x ↦ q x * linearizedTransport 1 (cBar + c) (cBar + c)
      d d (fun y ↦ ωBar y + ω y) (fun y ↦ uBar y + u y) q v x * φ x) (Ioo 0 L))
    (hinteraction : IntegrableOn
      (fun x ↦ interactionCoefficient d d v (deriv v) ω (deriv ω) x * q x * φ x)
      (Ioo 0 L))
    (hbound : (∫ x in Ioo 0 L,
      interactionCoefficient d d v (deriv v) ω (deriv ω) x * q x * φ x) ≤
        β * ∫ x in Ioo 0 L, q x ^ 2 * φ x) :
    (∫ x in Ioo 0 L, q x * linearizedTransport 1 (cBar + c) (cBar + c)
      d d (fun y ↦ ωBar y + ω y) (fun y ↦ uBar y + u y) q v x * φ x) ≤
      (∫ x in Ioo 0 L, linearizedTransport 1 cBar cBar d d ωBar uBar q v x * q x * φ x) +
        (∫ x in Ioo 0 L, dampingCoefficient c c u (deriv u) φ φX x * q x ^ 2 * φ x) +
        β * ∫ x in Ioo 0 L, q x ^ 2 * φ x := by
  have hT : IntegrableOn (dampingTransportIntegrand c u q (deriv q) φ) (Ioo 0 L) := by
    refine (hdomain.transport_term.const_mul (-1 / 2 : ℝ)).congr ?_
    filter_upwards with x
    simp only [dampingTransportIntegrand, transportWeight]
    cas
  rw [integral_linearizedTransport_add_base hωBar huBar hω
    (fun x hx ↦ (hu x hx).differentiableAt) hactual hT hdomain.growth_term hinteraction,
    dampingTerm_eq_integral_dampingCoefficient hL hu hq hφ
      (fun x hx ↦ (hφpos x hx).ne') hdomain.weight_term hdomain.transport_term
      hdomain.growth_term hdomain.left_flux hdomain.right_flux]
  exact add_le_add le_rfl hbound

end DeGregorio.LinearStability
