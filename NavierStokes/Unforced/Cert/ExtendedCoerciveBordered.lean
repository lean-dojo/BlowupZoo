/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveBordered
public import NavierStokes.Unforced.Cert.ExtendedNodes
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers

/-!
# The coercive clause of an extended certificate as an estimate for the bordered operator

The coercive clause of an extended certificate is about fields on `ℝ × ℝ³`, but the fixed point
argument needs it for the bordered operator on abstract spaces.
`Breakdown.Cert.extendedCoerciveBorderedHolds_of` proves this form, `ExtendedCoerciveBorderedHolds`,
from six propositions, among them `FreePerturbationHolds`, `ExtendedConvectionHolds` and
`ExtendedDataHolds`. For a normalized certificate and a symmetric `f` it bounds `sizeZ` of
`freeInv (d.period q) f` and `κ` by `d.coerciveL2 * periodNorm F + d.rows F` plus a constraint term,
when `F` pairs with test fields as the first component of `bordered (f, κ)`.
`NavierStokes.Unforced.Cert.ExtendedMain` uses it.

## Motivation

The coercive clause of a certificate speaks of perturbations and right sides as fields on
`ℝ × ℝ³`. The fixed point argument needs it for the bordered operator on the abstract
spaces. This module translates the clause. It serves the fixed point argument for the
extended certificate (question `unforced`), in the chains certificate and cell.

## The idea

Let `f` be a symmetric right side of the free problem, `u` its free solution and `κ`
coefficients of the forcing fields. The fields read off `u` form a perturbation, and a
periodic field `F` that pairs with test fields as `f + convection (u) + ∑ᵢ κᵢ bᵢ` is a right
side of the linearized equation for this perturbation. For a normalized certificate the model
is the profile and the weight of the coefficients is one, so the coercive clause applies and
bounds the size of `(u, κ)`. The energy of the fields equals the energy of `u` in the
abstract space, and the constraint values are those of the constraint map.

## Main results

* **all** `Breakdown.Cert.extendedCoerciveBorderedHolds_of`: from `ReadingExistsHolds`,
  `ReadingEnergyHolds`, `FreePerturbationHolds`, `ExtendedConvectionHolds`,
  `ExtendedDataHolds` and `TestPairingHolds`, the proposition
  `ExtendedCoerciveBorderedHolds`. For a normalized extended certificate, a parameter `q`, a
  symmetric `f`, coefficients `κ` and a periodic square integrable `F` that pairs with test
  fields as the first component of `bordered (f, κ)`:
  `sizeZ (freeInv f) κ ≤ d.coerciveL2 ‖F‖ + d.rows F + d.coercivePin |pinMap (freeInv f)|`.
* **general lemma** `Breakdown.Cert.Internal.ExtendedCoerciveBordered.isRightSide_of`: the field `F`
  above is a right side of the equation linearized at the profile, for the perturbation read
  off the free solution.
* **general lemma** `Breakdown.Cert.integrable_transport` (in
  `NavierStokes.Unforced.Cert.CoerciveBordered`), `Breakdown.integrable_actuator` (in
  `NavierStokes.Unforced.Cert.ExtendedStatementLemmas`): the convection term and the forcing term
  are integrable against a space-time test field.

And 2 further lemmas on the continuity of the profile.

## Relations

The module uses the lemmas of `NavierStokes.Unforced.Cert.CoerciveBordered`, its analogue
for the first form of a certificate, and the clause `coercive` of
`Breakdown.IsExtendedCertificate` through `Breakdown.IsNormalExtendedCertificate`. The
theorem is a node of `Breakdown.extended_certificate_orbit_proved` and a hypothesis of
`Breakdown.Cert.extendedBorderedInvertibleHolds_of` and of the nodes on the held map.

The module uses the shared lemmas `PDE.Analysis.sqrt_add_le_of_eq_one` of
`PDE.Analysis.Scalar.Powers`.

## What stays open

The estimate is the coercive clause of the certificate in another form. The module does not
prove the clause: it is a hypothesis that only a certificate can discharge.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.ExtendedCoerciveBordered

open Internal.CoerciveBordered

/-- A field `F` that pairs with test fields as `f + convection u + actuatorH κ` is a right side of
the equation linearized at the profile `d.profile p`. Here `d` is an extended certificate,
`(v, G, H)` is a reading of `u`, `(v, G, H, g)` is a perturbation, and the conclusion is
`IsRightSide (d.profile p) d.actuator κ v G g F`. It is assumed that `f`,
`convection d.toCertificateData p u` and `actuatorH d.toCertificateData κ` pair with a test field
`φ` as `∫ ⟨g, φ⟩ + matInner G ∇φ`, `∫ ⟨G (d.profile p) + ∇(d.profile p) v, φ⟩` and
`∫ ⟨∑ᵢ κ i • d.actuator i, φ⟩`. -/
theorem isRightSide_of {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (p : Fin k → ℝ) (f : HH) (κ : Fin k → ℝ) (F : ℝ → Space → Space) {u : XX} {v : VelField}
    {G : GradField} {H : SecondField} {g : ℝ → Space → Space} (hread : IsReadingOf u v G H)
    (hpert : IsPerturbation d.symmetries (d.period p) v G H g)
    (hpair : ∀ φ, IsSpaceTimeTestField φ → ∫ z : ℝ × Space, inner ℝ (F z.1 z.2) (φ z.1 z.2) =
      inner ℝ (f + convection d.toCertificateData p u + actuatorH d.toCertificateData κ)
        (testInHH φ))
    (hg : ∀ φ, IsSpaceTimeTestField φ →
      ∫ z : ℝ × Space, (inner ℝ (g z.1 z.2) (φ z.1 z.2)
        + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) = inner ℝ f (testInHH φ))
    (hconv : ∀ φ, IsSpaceTimeTestField φ →
      ∫ z : ℝ × Space, inner ℝ (G z.1 z.2 (d.profile p z.1 z.2)
        + fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2)) (φ z.1 z.2) =
        inner ℝ (convection d.toCertificateData p u) (testInHH φ))
    (hact : ∀ φ, IsSpaceTimeTestField φ → inner ℝ (actuatorH d.toCertificateData κ) (testInHH φ) =
      ∫ z : ℝ × Space, inner ℝ (∑ i, κ i • d.actuator i z.1 z.2) (φ z.1 z.2)) :
    IsRightSide (d.profile p) d.actuator κ v G g F := by
  intro φ hφ
  have hA : Integrable (fun z : ℝ × Space => inner ℝ (g z.1 z.2) (φ z.1 z.2)
      + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) volume :=
    (integrable_inner_of_periodic hpert.measurable_derivative hpert.periodic_derivative
      hpert.derivative_finite (continuous_test hφ) hφ.2.1).add
      (integrable_matNorm hpert.measurable_gradient hpert.periodic_gradient hpert.gradient_finite hφ)
  have hB := integrable_transport (continuous_profile hd p)
    (continuous_fderiv_profile hd p) hread hpert.gradient_finite hφ
  have hC := integrable_actuator hd κ hφ
  have hAB : Integrable (fun z : ℝ × Space => (inner ℝ (g z.1 z.2) (φ z.1 z.2)
      + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) + inner ℝ (G z.1 z.2 (d.profile p z.1 z.2)
      + fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2)) (φ z.1 z.2)) volume := hA.add hB
  have e3 : ∫ z : ℝ × Space, (inner ℝ (g z.1 z.2 + G z.1 z.2 (d.profile p z.1 z.2)
        + fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2) + ∑ i, κ i • d.actuator i z.1 z.2) (φ z.1 z.2)
        + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) =
      ∫ z : ℝ × Space, ((inner ℝ (g z.1 z.2) (φ z.1 z.2)
        + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) + inner ℝ (G z.1 z.2 (d.profile p z.1 z.2)
        + fderiv ℝ (d.profile p z.1) z.2 (v z.1 z.2)) (φ z.1 z.2)
        + inner ℝ (∑ i, κ i • d.actuator i z.1 z.2) (φ z.1 z.2)) :=
    integral_congr_ae (Eventually.of_forall fun z => (integrand_eq _ _ _ _ _ _).symm)
  have e4 := integral_add hAB hC
  have e5 := integral_add hA hB
  have e1 := hpair φ hφ
  simp only [inner_add_left] at e1
  have e6 := hg φ hφ
  have e7 := hconv φ hφ
  have e8 := hact φ hφ
  show _ = _
  linarith

end Internal.ExtendedCoerciveBordered

open Internal.CoerciveBordered Internal.ExtendedCoerciveBordered

/-- Six propositions on readings, perturbations and certificate data imply
`ExtendedCoerciveBorderedHolds`, the coercive clause for the bordered operator. They are
`ReadingExistsHolds`, `ReadingEnergyHolds`, `FreePerturbationHolds`, `ExtendedConvectionHolds`,
`ExtendedDataHolds` and `TestPairingHolds`. The conclusion: for a normalized extended certificate
`d`, a parameter `q`, a symmetric `f`, coefficients `κ` and a periodic square integrable `F` that
pairs with test fields as the first component of `bordered (f, κ)`, `sizeZ (freeInv f) κ ≤
d.coerciveL2 ‖F‖ + d.rows F + d.coercivePin |pinMap (freeInv f)|`. -/
theorem extendedCoerciveBorderedHolds_of (h1 : ReadingExistsHolds) (h2 : ReadingEnergyHolds)
    (h3 : FreePerturbationHolds) (h4 : ExtendedConvectionHolds) (h5 : ExtendedDataHolds)
    (_h6 : TestPairingHolds) : ExtendedCoerciveBorderedHolds := by
  intro k d hN p hp f hf κ F hF hpair
  have hd := hN.certificate
  have h1' := h1 (freeInv (d.period p) f)
  obtain ⟨v, hv⟩ := h1'
  obtain ⟨G, hG⟩ := hv
  obtain ⟨H, hH⟩ := hG
  have hread := hH.1
  have h3' := h3 d.symmetries (d.period p) (hd.period_pos p hp) f hf v G H hread
  obtain ⟨g, hg0⟩ := h3'
  have hpert := hg0.1
  have hg := hg0.2
  have hadm : IsAdmissibleWeight d.weightFn d.weight :=
    ⟨hd.weight_pos, hd.weightFn_measurable, hd.weightFn_lower, d.weightMax, hd.weightFn_upper⟩
  have hE := (h2 d.weightFn d.weight hadm _ v G H hread).1
  have hconv := (h4 d hd p hp).2.2
  have hact := (h5 d hd p hp).2.2.2.1
  have hpin := (h5 d hd p hp).2.2.2.2.2.2
  have hpair' : ∀ φ, IsSpaceTimeTestField φ → ∫ z : ℝ × Space, inner ℝ (F z.1 z.2) (φ z.1 z.2) =
      inner ℝ (f + convection d.toCertificateData p (freeInv (d.period p) f)
        + actuatorH d.toCertificateData κ) (testInHH φ) := by
    intro φ hφ
    exact (hpair φ hφ).trans
      (congrArg (fun x : HH => inner ℝ x (testInHH φ)) (bordered_fst d.toCertificateData p f κ))
  have hRS := isRightSide_of hd p f κ F hread hpert hpair' hg
    (fun φ hφ => hconv _ v G H hread φ hφ) (fun φ hφ => hact κ φ hφ)
  have hRS' : IsRightSide (d.model p) d.actuator κ v G g F := hN.model_eq ▸ hRS
  have hc := hd.coercive p hp v G H g hpert κ F hF.1 hF.2.1 hF.2.2 hRS'
  have hc' := sqrt_add_le_of_eq_one _ _ _ _ _ _ _ hN.unit_weight hc
  have hpv : (fun i => pinValue (d.pin i) G) = pinMap d.toCertificateData (freeInv (d.period p) f) :=
    funext fun i => (hpin _ v G H hread i).symm
  exact size_bound_of _ _ κ _ _ _ _ _ hE hpv hc'

end Breakdown.Cert
