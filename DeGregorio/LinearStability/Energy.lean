/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import PDE.Analysis.Integration.SingularEndpoints

/-!
# Weighted energy identities for the Chen–Hou–Huang stability estimate

The damping term `D` of equation (4.7) in the stability analysis of Chen, Hou and Huang pairs the
transport and stretching parts of the linearized operator with the perturbation `ω`
against the singular weight `φ` on `(0, L)`. Integration by parts with singular endpoints
turns `D` into the quadratic form of an explicit damping density, equation (4.8).
Derivatives are explicit witnesses, and all integrals are taken over the open interval,
so the weight need not be defined at its singular endpoints.

## Main definitions

* `transportProfile`, `transportWeight`, `transportWeightDerivative`: the transport
  velocity `c_ℓ x + ū`, its product with the weight, and the derivative of that product.
* `dampingTerm`: the term `D` of (4.7).
* `dampingDensity`, `dampingCoefficient`: the integrand after integration by parts,
  with and without the weight factored out.

## Main results

* `integral_dampingTransportIntegrand_eq`: the transport part of `D` as an integral of
  the differentiated weight.
* `dampingTerm_eq_integral_dampingDensity`, `dampingTerm_eq_integral_dampingCoefficient`:
  equation (4.8).

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, equations (4.7) and (4.8).
-/

@[expose] public section

namespace DeGregorio.LinearStability

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- Transport velocity of the approximate self-similar profile. -/
def transportProfile (cEll : ℝ) (ubar : ℝ → ℝ) (x : ℝ) : ℝ :=
  cEll * x + ubar x

/-- Product of the transport velocity and the singular energy weight. -/
def transportWeight (cEll : ℝ) (ubar phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  transportProfile cEll ubar x * phi x

/-- Interior derivative of `transportWeight`, expressed using derivative witnesses. -/
def transportWeightDerivative
    (cEll : ℝ) (ubar ubarX phi phiX : ℝ → ℝ) (x : ℝ) : ℝ :=
  (cEll + ubarX x) * phi x + transportProfile cEll ubar x * phiX x

/-- Transport contribution to the weighted linear energy identity. -/
def dampingTransportIntegrand
    (cEll : ℝ) (ubar omega omegaX phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(transportProfile cEll ubar x) * omegaX x * (omega x * phi x)

/-- Vortex-stretching contribution to the weighted linear energy identity. -/
def dampingGrowthIntegrand
    (cOmega : ℝ) (ubarX omega phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  (cOmega + ubarX x) * omega x * (omega x * phi x)

/-- The `D` term in equation (4.7), integrated over the support interval `(0, L)`. -/
def dampingTerm (L cEll cOmega : ℝ)
    (ubar ubarX omega omegaX phi : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo 0 L,
    dampingTransportIntegrand cEll ubar omega omegaX phi x +
      dampingGrowthIntegrand cOmega ubarX omega phi x

/-- Weighted damping density obtained after integration by parts. -/
def dampingDensity (cEll cOmega : ℝ)
    (ubar ubarX phi phiX : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * transportWeightDerivative cEll ubar ubarX phi phiX x +
    (cOmega + ubarX x) * phi x

/-- Unweighted damping coefficient from equation (4.8). -/
def dampingCoefficient (cEll cOmega : ℝ)
    (ubar ubarX phi phiX : ℝ → ℝ) (x : ℝ) : ℝ :=
  transportWeightDerivative cEll ubar ubarX phi phiX x / (2 * phi x) +
    (cOmega + ubarX x)

/-- Multiplying the coefficient in (4.8) by the weight recovers the damping density. -/
theorem dampingCoefficient_mul_weight
    {cEll cOmega x : ℝ} {ubar ubarX phi phiX : ℝ → ℝ}
    (hphi : phi x ≠ 0) :
    dampingCoefficient cEll cOmega ubar ubarX phi phiX x * phi x =
      dampingDensity cEll cOmega ubar ubarX phi phiX x := by
  unfold dampingCoefficient dampingDensity
  field_simp [hphi]

/-- The transport part of the damping term equals the differentiated-weight contribution.

The endpoint hypotheses are precisely the vanishing boundary products used in the paper. They
allow `phi` itself to diverge at both endpoints. -/
theorem integral_dampingTransportIntegrand_eq
    {L cEll : ℝ} {ubar ubarX omega omegaX phi phiX : ℝ → ℝ}
    (hL : 0 < L)
    (hubar : ∀ x ∈ Ioo 0 L, HasDerivAt ubar (ubarX x) x)
    (homega : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x)
    (hphi : ∀ x ∈ Ioo 0 L, HasDerivAt phi (phiX x) x)
    (hderivativeTerm :
      IntegrableOn
        (fun x ↦
          transportWeightDerivative cEll ubar ubarX phi phiX x * omega x ^ 2)
        (Ioo 0 L))
    (htransportTerm :
      IntegrableOn
        (fun x ↦
          transportWeight cEll ubar phi x * (2 * omega x * omegaX x))
        (Ioo 0 L))
    (hleft :
      Tendsto
        (fun x ↦ transportWeight cEll ubar phi x * omega x ^ 2)
        (𝓝[>] 0) (𝓝 0))
    (hright :
      Tendsto
        (fun x ↦ transportWeight cEll ubar phi x * omega x ^ 2)
        (𝓝[<] L) (𝓝 0)) :
    (∫ x in Ioo 0 L, dampingTransportIntegrand cEll ubar omega omegaX phi x) =
      ∫ x in Ioo 0 L,
        (1 / 2 : ℝ) *
          transportWeightDerivative cEll ubar ubarX phi phiX x * omega x ^ 2 := by
  have htransportWeight : ∀ x ∈ Ioo 0 L, HasDerivAt (transportWeight cEll ubar phi)
      (transportWeightDerivative cEll ubar ubarX phi phiX x) x := fun x hx ↦
    ((hasDerivAt_const_mul (x := x) cEll).add (hubar x hx)).mul (hphi x hx)
  have homegaSq : ∀ x ∈ Ioo 0 L,
      HasDerivAt (fun y ↦ omega y ^ 2) (2 * omega x * omegaX x) x := fun x hx ↦
    (((homega x hx).mul (homega x hx)).congr_deriv (by ring)).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun y ↦ by simp only [Pi.mul_apply, pow_two]
  have hibp : (∫ x in Ioo 0 L, transportWeight cEll ubar phi x * (2 * omega x * omegaX x)) =
      -∫ x in Ioo 0 L, transportWeightDerivative cEll ubar ubarX phi phiX x * omega x ^ 2 := by
    simpa only [Pi.mul_apply] using
      PDE.Analysis.integral_Ioo_mul_deriv_eq_neg_deriv_mul
        hL htransportWeight homegaSq hderivativeTerm htransportTerm hleft hright
  calc
    (∫ x in Ioo 0 L, dampingTransportIntegrand cEll ubar omega omegaX phi x) = (-1 / 2 : ℝ) *
        ∫ x in Ioo 0 L, transportWeight cEll ubar phi x * (2 * omega x * omegaX x) := by
      rw [← integral_const_mul]
      congr 1 with x
      simp only [dampingTransportIntegrand, transportWeight, transportProfile]
      ring
    _ = _ := by
      rw [hibp, ← integral_neg, ← integral_const_mul]
      congr 1 with x
      ring

/-- Equation (4.8): the full damping term is the quadratic form of the damping density. -/
theorem dampingTerm_eq_integral_dampingDensity
    {L cEll cOmega : ℝ} {ubar ubarX omega omegaX phi phiX : ℝ → ℝ}
    (hL : 0 < L)
    (hubar : ∀ x ∈ Ioo 0 L, HasDerivAt ubar (ubarX x) x)
    (homega : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x)
    (hphi : ∀ x ∈ Ioo 0 L, HasDerivAt phi (phiX x) x)
    (hderivativeTerm :
      IntegrableOn
        (fun x ↦
          transportWeightDerivative cEll ubar ubarX phi phiX x * omega x ^ 2)
        (Ioo 0 L))
    (htransportTerm :
      IntegrableOn
        (fun x ↦
          transportWeight cEll ubar phi x * (2 * omega x * omegaX x))
        (Ioo 0 L))
    (hgrowthTerm :
      IntegrableOn (dampingGrowthIntegrand cOmega ubarX omega phi) (Ioo 0 L))
    (hleft :
      Tendsto
        (fun x ↦ transportWeight cEll ubar phi x * omega x ^ 2)
        (𝓝[>] 0) (𝓝 0))
    (hright :
      Tendsto
        (fun x ↦ transportWeight cEll ubar phi x * omega x ^ 2)
        (𝓝[<] L) (𝓝 0)) :
    dampingTerm L cEll cOmega ubar ubarX omega omegaX phi =
      ∫ x in Ioo 0 L,
        dampingDensity cEll cOmega ubar ubarX phi phiX x * omega x ^ 2 := by
  have htransportRaw :
      IntegrableOn (dampingTransportIntegrand cEll ubar omega omegaX phi) (Ioo 0 L) := by
    refine (htransportTerm.const_mul (-1 / 2 : ℝ)).congr ?_
    filter_upwards with x
    simp only [dampingTransportIntegrand, transportWeight, transportProfile]
    ring
  have hhalfDerivative : IntegrableOn (fun x ↦ (1 / 2 : ℝ) *
      transportWeightDerivative cEll ubar ubarX phi phiX x * omega x ^ 2) (Ioo 0 L) := by
    refine (hderivativeTerm.const_mul (1 / 2 : ℝ)).congr ?_
    filter_upwards with x
    ring
  unfold dampingTerm
  rw [integral_add htransportRaw hgrowthTerm, integral_dampingTransportIntegrand_eq hL hubar
    homega hphi hderivativeTerm htransportTerm hleft hright,
    ← integral_add hhalfDerivative hgrowthTerm]
  congr 1 with x
  simp only [dampingDensity, dampingGrowthIntegrand]
  ring

/-- Equation (4.8) in the paper's coefficient-times-weight form. -/
theorem dampingTerm_eq_integral_dampingCoefficient
    {L cEll cOmega : ℝ} {ubar ubarX omega omegaX phi phiX : ℝ → ℝ}
    (hL : 0 < L)
    (hubar : ∀ x ∈ Ioo 0 L, HasDerivAt ubar (ubarX x) x)
    (homega : ∀ x ∈ Ioo 0 L, HasDerivAt omega (omegaX x) x)
    (hphi : ∀ x ∈ Ioo 0 L, HasDerivAt phi (phiX x) x)
    (hphi_ne : ∀ x ∈ Ioo 0 L, phi x ≠ 0)
    (hderivativeTerm :
      IntegrableOn
        (fun x ↦
          transportWeightDerivative cEll ubar ubarX phi phiX x * omega x ^ 2)
        (Ioo 0 L))
    (htransportTerm :
      IntegrableOn
        (fun x ↦
          transportWeight cEll ubar phi x * (2 * omega x * omegaX x))
        (Ioo 0 L))
    (hgrowthTerm :
      IntegrableOn (dampingGrowthIntegrand cOmega ubarX omega phi) (Ioo 0 L))
    (hleft :
      Tendsto
        (fun x ↦ transportWeight cEll ubar phi x * omega x ^ 2)
        (𝓝[>] 0) (𝓝 0))
    (hright :
      Tendsto
        (fun x ↦ transportWeight cEll ubar phi x * omega x ^ 2)
        (𝓝[<] L) (𝓝 0)) :
    dampingTerm L cEll cOmega ubar ubarX omega omegaX phi =
      ∫ x in Ioo 0 L,
        dampingCoefficient cEll cOmega ubar ubarX phi phiX x *
          omega x ^ 2 * phi x := by
  rw [dampingTerm_eq_integral_dampingDensity
    hL hubar homega hphi hderivativeTerm htransportTerm hgrowthTerm hleft hright]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [← dampingCoefficient_mul_weight (hphi_ne x hx)]
  ring

end

end DeGregorio.LinearStability
