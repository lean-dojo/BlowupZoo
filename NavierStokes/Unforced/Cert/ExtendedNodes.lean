/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedStatement
public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.ExtendedStatementLemmas
public import PDE.Analysis.Complex.Definitions

/-!
# The held problem and the propositions of the fixed point argument, extended certificate

The proof that an extended certificate gives a weak profile is cut into propositions, one per lemma,
stated here with the held problem at a fixed parameter.
`Breakdown.ExtendedCertificateData.IsHeldSolution` is that problem for a pair `(f, κ)`: symmetry of
`f`, the equation, the pin values held at `d.targetGap q`, and the two size bounds. A name that ends
in `Holds` is a statement about all extended certificates, not a proof.
`Breakdown.Cert.extended_normal_orbit_of_nodes` of `NavierStokes.Unforced.Cert.ExtendedAssembly`
composes the propositions.

## Motivation

The proof that an extended certificate gives a weak profile is cut into propositions, one per
lemma, so that each can be proved in its own module from the others. This module states them,
and it defines the nonlinear problem at a fixed parameter with the pin values held. It serves
the fixed point argument that leads from an extended certificate to a weak profile
(question `unforced`); the chains certificate and cell reach it.

## The idea

The spaces and operators of the fixed point argument were defined for the first form of a
certificate. The map `toCertificateData` copies the period, the profile, the forces (actuators)
and the constraint fields (pins) of extended data into data of the first form and sets the
fields that have no counterpart to zero, so that `convection`, `actuatorH`, `pinMap` and
`bordered` can be reused. The result is data only; it is not a certificate of the first form.
The held problem at `q` asks for a symmetric right side `f` and multipliers `κ` with
`f + convection u + Σ κᵢ actuatorᵢ + productH u u + defect = 0` for `u = freeInv f`, with the
pin values `d.targetGap q` and the two size bounds. A normalized certificate has multiplier
weight one, model equal to the profile, and zero gap and shift constants. Each proposition
named `...Holds` is a statement about all extended certificates, not a proof.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.IsNormalExtendedCertificate`: `IsExtendedCertificate d` together
  with `d.multiplierWeight = 1`, `d.model = d.profile`, `d.gapSize = 0`, `d.formShift = 0`.
* **definition** `Breakdown.ExtendedCertificateData.toCertificateData`: the data of the first
  form with the same symmetries, period, profile, multiplier, target, actuators, pins, weights
  and constants, and with centre, radius, pressure, slopes and ball constants equal to zero.
* **definition** `Breakdown.ExtendedCertificateData.IsHeldSolution`: the held problem at `q`
  for a pair `(f, κ)`: symmetry of `f`, the equation, the pin values, weighted size at most
  `2 * d.sizeBound` and gradient supremum at most `d.supBound`.
* **definition** `Breakdown.ExtendedCertificateData.defectH`,
  `Breakdown.ExtendedCertificateData.heldRight`, `Breakdown.ExtendedCertificateData.heldStep`:
  the defect as an element of `HH`; the right side `(-defect - productH u u, d.targetGap q)`;
  and the step `(u, κ) ↦ (freeInv f', κ')` with `(f', κ') = borderedInv (heldRight q u)`.
* **definition** `Breakdown.ExtendedCertificateData.multiplierOf`: `d.multiplier q` plus the
  multipliers of a held solution at `q`, chosen if one exists, and `0` otherwise.
* **definition** `Breakdown.Cert.ExtendedCoerciveBorderedHolds`,
  `Breakdown.Cert.ExtendedBorderedInvertibleHolds`: the coercive estimate for the bordered
  operator of a normalized certificate, with the row seminorm `d.rows F`, and its invertibility
  on symmetric right sides.
* **definition** `Breakdown.Cert.ExtendedHeldExistsUniqueHolds`,
  `Breakdown.Cert.ExtendedExistsZeroHeldHolds`: one held solution at each `q` in `d.params`;
  and a `q` in `d.params` with a held solution such that `d.multiplier q + κ = 0`.
* **definition** `Breakdown.Cert.ExtendedSigmaProfileOfHeldHolds`,
  `Breakdown.Cert.ExtendedNormalOrbitHolds`: a held solution with `d.multiplier q + κ = 0`
  gives a weak profile in the time variable of period one (`IsSigmaProfile`); and every
  normalized extended certificate gives `WeakPeriodicSimilarityProfileExists`.

The other 21 definitions are the remaining propositions: the two normalizations, the row
seminorm, three on the convection operator (existence and bound, continuity in the parameter,
compactness), invariance, two on the defect, the forces and the pins (their properties and
their continuity in the parameter), the frozen form, the supremum bound, three on the step of
the iteration (metric, invariance of the set, contraction), the limit of held solutions, the
continuity of the multiplier, the adjoint pairing, the two enclosures of the multiplier, the
weak equation and the nonvanishing.

* **general lemma** `Breakdown.Cert.actuator_periodicField`,
  `Breakdown.Cert.defect_isPeriodicField`, `Breakdown.transferLoss_eq_zero`, in the last section of
  the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Cert.ExtendedStatement` for the certificate and
`NavierStokes.Unforced.Cert.Nodes` for the propositions that do not depend on the form of the
certificate. Most propositions are proved in the module whose name is the name of the
proposition without the suffix `Holds`, for example
`Breakdown.Cert.extendedHeldMapsToHolds_of` in `NavierStokes.Unforced.Cert.ExtendedHeldMapsTo`;
`Breakdown.Cert.RowNormHolds` is proved in `NavierStokes.Unforced.Cert.ExtendedRowNorm`.
`Breakdown.Cert.extended_normal_orbit_of_nodes` of `NavierStokes.Unforced.Cert.ExtendedAssembly`
composes them and so proves `Breakdown.Cert.ExtendedNormalOrbitHolds`. In all, 26 modules
import this one.

## What stays open

Everything: apart from the basic lemmas of its last section, the module states propositions and
proves none. No theorem relates the data produced by `toCertificateData` to
`Breakdown.IsCertificate`; the map is used only to reuse the operators. -/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

/-- A normalized extended certificate: `IsExtendedCertificate d` with `d.multiplierWeight = 1`,
`d.model = d.profile`, `d.gapSize = 0` and `d.formShift = 0`. -/
structure IsNormalExtendedCertificate {k : ℕ} (d : ExtendedCertificateData k) : Prop where
  certificate : IsExtendedCertificate d
  unit_weight : d.multiplierWeight = 1
  model_eq : d.model = d.profile
  gap_zero : d.gapSize = 0
  shift_zero : d.formShift = 0

namespace ExtendedCertificateData

open Cert

open scoped Classical

variable {k : ℕ} (d : ExtendedCertificateData k)

/-- The `CertificateData` made from extended data `d`, with the same symmetries, period, profile,
multiplier, target, actuators, pins, weights and constants. Centre, radius, pressure, slopes and
ball constants are set to zero. The map serves to reuse the operators `convection`, `actuatorH`,
`pinMap` and `bordered`, and the result is data only: it is not claimed to be a certificate. -/
def toCertificateData : CertificateData k where
  symmetries := d.symmetries
  center := 0
  radius := 0
  period := d.period
  profile := d.profile
  pressure := 0
  multiplier := d.multiplier
  target := d.target
  actuator := d.actuator
  pin := d.pin
  slope := 0
  slopeInverse := 0
  slopeOffset := 0
  defectBound := d.defectBound
  defectBallBound := 0
  weight := d.weight
  weightFn := d.weightFn
  weightMax := d.weightMax
  coerciveL2 := d.coerciveL2
  coerciveBall := 0
  coercivePin := d.coercivePin
  coerciveTotal := d.coerciveTotal
  ballRadius := 0
  decay := d.decay
  periodMax := d.periodMax
  twist := d.twist
  actuatorBound := d.actuatorBound
  formBound := d.formBound
  defectMax := d.defectMax
  sizeBound := d.sizeBound
  supBound := d.supBound

def defectH (q : Fin k → ℝ) : HH := physToHH (d.defect q)

def heldRight (q : Fin k → ℝ) (u : XX) : HH × (Fin k → ℝ) :=
  (-(d.defectH q) - productH u u, d.targetGap q)

def heldStep (q : Fin k → ℝ) (x : XX × (Fin k → ℝ)) : XX × (Fin k → ℝ) :=
  (freeInv (d.period q) (borderedInv d.toCertificateData q (d.heldRight q x.1)).1,
    (borderedInv d.toCertificateData q (d.heldRight q x.1)).2)

/-- The held problem at the parameter `q` for a right side `f` and multipliers `κ`, with
`u = freeInv (d.period q) f`. It asks that `f` is invariant under the symmetries of `d`, that `f`,
`convection u`, `actuatorH κ`, `productH u u` and `d.defectH q` add up to zero, and that
`pinMap u = d.targetGap q`, with the operators of `d.toCertificateData` at `q`. The sizes are
bounded: `sizeZ d.weightFn u κ ≤ 2 * d.sizeBound` and `supGrad u ≤ d.supBound`. -/
structure IsHeldSolution (q : Fin k → ℝ) (f : HH) (κ : Fin k → ℝ) : Prop where
  invariant : f ∈ invariantHH d.symmetries
  equation : f + convection d.toCertificateData q (freeInv (d.period q) f)
    + actuatorH d.toCertificateData κ
    + productH (freeInv (d.period q) f) (freeInv (d.period q) f) + d.defectH q = 0
  pins : pinMap d.toCertificateData (freeInv (d.period q) f) = d.targetGap q
  size : sizeZ d.weightFn (freeInv (d.period q) f) κ ≤ 2 * d.sizeBound
  sup : supGrad (freeInv (d.period q) f) ≤ ENNReal.ofReal d.supBound

/-- The sum of `d.multiplier q` and the multipliers `κ` of a held solution at `q`, chosen if one
exists. If none exists the second summand is `0`. -/
def multiplierOf (q : Fin k → ℝ) : Fin k → ℝ :=
  d.multiplier q + (if h : ∃ κ, ∃ f, d.IsHeldSolution q f κ then h.choose else 0)

end ExtendedCertificateData

namespace Cert

def ExtendedUnitWeightHolds : Prop :=
  ∀ {k : ℕ} {d : ExtendedCertificateData k}, IsExtendedCertificate d →
    IsExtendedCertificate d.withUnitWeight

def ExtendedAtProfileHolds : Prop :=
  ∀ {k : ℕ} {d : ExtendedCertificateData k}, IsExtendedCertificate d →
    IsExtendedCertificate d.atProfile

def ExtendedNormalOrbitHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d →
    d.multiplierWeight = 1 → d.model = d.profile → d.gapSize = 0 → d.formShift = 0 →
    WeakPeriodicSimilarityProfileExists

def RowNormHolds : Prop :=
  ∀ {m : ℕ} (e : Fin m → ℝ → Space → Space) (τ : Fin m → ℝ) (B : ℝ),
    (∀ a, IsPeriodicField (e a)) → (∀ a b, periodPairing (e a) (e b) = if a = b then 1 else 0) →
    (∀ a, 0 ≤ τ a) → (∀ a, τ a ≤ B ^ 2) → 0 ≤ B →
    ∀ F F', IsPeriodicField F → IsPeriodicField F' →
      rowNorm e τ (fun σ y => F σ y + F' σ y) ≤ rowNorm e τ F + rowNorm e τ F' ∧
      rowNorm e τ (fun σ y => -F σ y) = rowNorm e τ F ∧
      rowNorm e τ F ≤ B * periodNorm F

def ExtendedConvectionHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d → ∀ q ∈ d.params,
    (∃ T, ConvectionSpec d.toCertificateData q T) ∧
    (∃ M, ∀ u, ‖convection d.toCertificateData q u‖ ≤ M * ‖gradCLM u‖) ∧
    ∀ u v G H, IsReadingOf u v G H → ∀ φ, IsSpaceTimeTestField φ →
      ∫ z : ℝ × Space, inner ℝ (G z.1 z.2 (d.profile q z.1 z.2)
        + fderiv ℝ (d.profile q z.1) z.2 (v z.1 z.2)) (φ z.1 z.2) =
        inner ℝ (convection d.toCertificateData q u) (testInHH φ)

def ExtendedInvarianceHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d → ∀ q ∈ d.params,
    (∀ u : XX, IsInvariantXX d.symmetries u →
      convection d.toCertificateData q u ∈ invariantHH d.symmetries ∧
      productH u u ∈ invariantHH d.symmetries) ∧
    (∀ κ, actuatorH d.toCertificateData κ ∈ invariantHH d.symmetries) ∧
    d.defectH q ∈ invariantHH d.symmetries

def ExtendedConvectionContinuityHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d →
    ContinuousOn (fun q => convection d.toCertificateData q) d.params

def ExtendedDataHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d → ∀ q ∈ d.params,
    IsPeriodicField (d.defect q) ∧
    (∀ φ, IsSpaceTimeTestField φ → inner ℝ (d.defectH q) (testInHH φ) =
      ∫ z : ℝ × Space, inner ℝ (d.defect q z.1 z.2) (φ z.1 z.2)) ∧
    ‖d.defectH q‖ ≤ d.defectBound q ∧
    (∀ κ φ, IsSpaceTimeTestField φ → inner ℝ (actuatorH d.toCertificateData κ) (testInHH φ) =
      ∫ z : ℝ × Space, inner ℝ (∑ i, κ i • d.actuator i z.1 z.2) (φ z.1 z.2)) ∧
    (∀ κ, ‖actuatorH d.toCertificateData κ‖ ≤ d.actuatorBound * vecNorm κ) ∧
    (∃ T, PinSpec d.toCertificateData T) ∧
    ∀ u v G H, IsReadingOf u v G H → ∀ i, pinMap d.toCertificateData u i = pinValue (d.pin i) G

def ExtendedDataContinuityHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d →
    ContinuousOn d.targetGap d.params ∧
    ∀ φ, IsSpaceTimeTestField φ → ContinuousOn (fun q => inner ℝ (d.defectH q) (testInHH φ)) d.params

def ExtendedCoerciveBorderedHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsNormalExtendedCertificate d → ∀ q ∈ d.params,
    ∀ f ∈ invariantHH d.symmetries, ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space), IsPeriodicField F →
    (∀ φ, IsSpaceTimeTestField φ → ∫ z : ℝ × Space, inner ℝ (F z.1 z.2) (φ z.1 z.2) =
      inner ℝ (bordered d.toCertificateData q (f, κ)).1 (testInHH φ)) →
    sizeZ d.weightFn (freeInv (d.period q) f) κ ≤
      d.coerciveL2 * periodNorm F + d.rows F
        + d.coercivePin * vecNorm (pinMap d.toCertificateData (freeInv (d.period q) f))

def ExtendedFrozenBridgeHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d → ∀ q ∈ d.params,
    ∀ f ∈ invariantHH d.symmetries, ∀ᵐ t : UnitAddCircle,
      -d.formBound * (‖secondPart (sliceOf (freeInv (d.period q) f) t)‖ ^ 2
        + sliceWeightedGrad d.weightFn (gradPart (sliceOf (freeInv (d.period q) f) t))) ≤
      ‖secondPart (sliceOf (freeInv (d.period q) f) t)‖ ^ 2
        + (1 / 4 : ℝ) * ‖gradPart (sliceOf (freeInv (d.period q) f) t)‖ ^ 2
        + inner ℝ (solField (sliceConvection (d.profile q (circleRep t))
            (gradPart (sliceOf (freeInv (d.period q) f) t))))
          (secondPart (sliceOf (freeInv (d.period q) f) t))

def ExtendedSupBoundHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d → ∀ q ∈ d.params,
    ∀ f ∈ invariantHH d.symmetries, ∀ κ : Fin k → ℝ,
    supGrad (freeInv (d.period q) f) < ⊤ ∧
    (supGrad (freeInv (d.period q) f)).toReal ^ 2 ≤
      (1 / d.weight + 2 * (d.period q / d.twist) * d.formBound)
          * energyW d.weightFn (freeInv (d.period q) f)
        + 2 * (d.period q / d.twist)
          * (‖(bordered d.toCertificateData q (f, κ)).1‖ + d.actuatorBound * vecNorm κ)
          * Real.sqrt (energyW d.weightFn (freeInv (d.period q) f))

def ExtendedConvectionCompactHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d → ∀ q ∈ d.params,
    IsCompactOperator ((convection d.toCertificateData q).comp (freeInv (d.period q)))

def ExtendedBorderedInvertibleHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsNormalExtendedCertificate d → ∀ q ∈ d.params,
    (∃ T, BorderedInvSpec d.toCertificateData q T) ∧
    ∀ x y : HH × (Fin k → ℝ), x.1 ∈ invariantHH d.symmetries → y.1 ∈ invariantHH d.symmetries →
      bordered d.toCertificateData q x = bordered d.toCertificateData q y → x = y

def ExtendedHeldMetricHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d →
    IsClosed (heldSet d.toCertificateData) ∧
    (∃ c, 0 < c ∧ ∀ x ∈ heldSet d.toCertificateData, ∀ y ∈ heldSet d.toCertificateData,
      c * ‖x - y‖ ≤ heldDist d.toCertificateData x y) ∧
    (∀ x ∈ heldSet d.toCertificateData, ∀ y ∈ heldSet d.toCertificateData,
      ∀ z ∈ heldSet d.toCertificateData,
      heldDist d.toCertificateData x z ≤ heldDist d.toCertificateData x y
        + heldDist d.toCertificateData y z) ∧
    ∀ x ∈ heldSet d.toCertificateData, ∀ y ∈ heldSet d.toCertificateData,
      ∀ u : ℕ → XX × (Fin k → ℝ), (∀ n, u n ∈ heldSet d.toCertificateData) →
      Tendsto u atTop (𝓝 y) → ∀ ε : ℝ, (∀ᶠ n in atTop, heldDist d.toCertificateData x (u n) ≤ ε) →
        heldDist d.toCertificateData x y ≤ ε

def ExtendedHeldMapsToHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsNormalExtendedCertificate d → ∀ q ∈ d.params,
    Set.MapsTo (d.heldStep q) (heldSet d.toCertificateData) (heldSet d.toCertificateData)

def ExtendedHeldContractsHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsNormalExtendedCertificate d → ∀ q ∈ d.params,
    ∃ θ < 1, ∀ x ∈ heldSet d.toCertificateData, ∀ y ∈ heldSet d.toCertificateData,
      heldDist d.toCertificateData (d.heldStep q x) (d.heldStep q y) ≤
        θ * heldDist d.toCertificateData x y

def ExtendedHeldExistsUniqueHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsNormalExtendedCertificate d → ∀ q ∈ d.params,
    ∃ f κ, d.IsHeldSolution q f κ ∧ ∀ f' κ', d.IsHeldSolution q f' κ' → f' = f ∧ κ' = κ

def ExtendedHeldLimitHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d →
    ∀ (p : ℕ → Fin k → ℝ) (q : Fin k → ℝ),
    (∀ n, p n ∈ d.params) → q ∈ d.params → Tendsto p atTop (𝓝 q) →
    ∀ (f : ℕ → HH) (κ : ℕ → Fin k → ℝ), (∀ n, d.IsHeldSolution (p n) (f n) (κ n)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f₀ κ₀, d.IsHeldSolution q f₀ κ₀ ∧
      Tendsto (fun n => κ (φ n)) atTop (𝓝 κ₀)

def ExtendedMultiplierContinuityHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsNormalExtendedCertificate d →
    ContinuousOn d.multiplierOf d.params

def ExtendedAdjointPairingHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d →
    ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, IsPeriodicField (d.adjoint j q) ∧
      ∀ F, IsPeriodicField F →
        periodPairing F (d.adjoint j q) = inner ℝ (physToHH F) (physToHH (d.adjoint j q))

def ExtendedAdjointEnclosureHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsNormalExtendedCertificate d → ∀ q ∈ d.params,
    ∀ f κ, d.IsHeldSolution q f κ → ∀ j ∈ d.adjointSet,
      |∑ l, d.frame l j * κ l + periodPairing (d.defect q) (d.adjoint j q)
        + ∑ l, d.coupling q j l * d.targetGap q l| ≤
        d.adjointQuad j * (2 * d.sizeBound) ^ 2 + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ 2
          + (vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight) ^ 2)

def ExtendedStiffEnclosureHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsNormalExtendedCertificate d → ∀ q ∈ d.params,
    ∀ f κ, d.IsHeldSolution q f κ →
      Real.sqrt (∑ j ∈ d.adjointSetᶜ, (∑ i, d.frame i j * κ i) ^ 2) ≤
        2 * d.sizeBound * d.stiffNorm / d.multiplierWeight

def ExtendedExistsZeroHeldHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsNormalExtendedCertificate d →
    ∃ q ∈ d.params, ∃ f κ, d.IsHeldSolution q f κ ∧ d.multiplier q + κ = 0

def ExtendedHeldWeakEquationHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d → ∀ q ∈ d.params, ∀ f κ,
    d.IsHeldSolution q f κ → d.multiplier q + κ = 0 →
    ∀ v G H, IsReadingOf (freeInv (d.period q) f) v G H → ∀ φ, IsSpaceTimeTestField φ →
      Integrable (sigmaSimilarityIntegrand (d.period q) (fun σ y => d.profile q σ y + v σ y)
        (fun σ y => fderiv ℝ (d.profile q σ) y + G σ y) φ) ∧
      ∫ z, sigmaSimilarityIntegrand (d.period q) (fun σ y => d.profile q σ y + v σ y)
        (fun σ y => fderiv ℝ (d.profile q σ) y + G σ y) φ z = 0

def ExtendedHeldNonzeroHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d → ∀ q ∈ d.params, ∀ f κ,
    d.IsHeldSolution q f κ → ∀ v G H, IsReadingOf (freeInv (d.period q) f) v G H →
      ¬ (∀ᵐ z : ℝ × Space, d.profile q z.1 z.2 + v z.1 z.2 = 0)

def ExtendedSigmaProfileOfHeldHolds : Prop :=
  ∀ {k : ℕ} (d : ExtendedCertificateData k), IsExtendedCertificate d → ∀ q ∈ d.params, ∀ f κ,
    d.IsHeldSolution q f κ → d.multiplier q + κ = 0 → ∃ P W G H C, IsSigmaProfile P W G H C

end Cert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Filter Set in
open scoped ENNReal Topology in
/-- For a normal extended certificate `d` (`IsNormalExtendedCertificate d`), the number
`d.transferLoss = (d.coerciveL2 + d.rowBound) * d.gapSize` is zero, because `d.gapSize = 0`. -/
theorem transferLoss_eq_zero {k : ℕ} (d : ExtendedCertificateData k) (hN : IsNormalExtendedCertificate d) : d.transferLoss = 0 := by
  unfold ExtendedCertificateData.transferLoss
  rw [hN.gap_zero, mul_zero]

end Breakdown

namespace Breakdown.Cert

open MeasureTheory Set Filter in
open scoped ContDiff ENNReal in
/-- If `IsExtendedCertificate d` holds and `q ∈ d.params`, then the residual `d.defect q` is a
periodic field (`IsPeriodicField`): almost everywhere strongly measurable in `(σ, y)`, of period
one in `σ`, and with `‖d.defect q σ y‖ ^ 2` of finite integral over one period and `ℝ³`. -/
theorem defect_isPeriodicField {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    {q : Fin k → ℝ} (hq : q ∈ d.params) : IsPeriodicField (d.defect q) := by
  have hV : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => d.profile q z.1 z.2) :=
    hd.profile_smooth.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨aestronglyMeasurable_weakDefect _ hV (hd.profileSecondDeriv_measurable q hq)
      (hd.pressureGrad_measurable q hq) hd.actuator_measurable,
    weakDefect_periodic _ (hd.profile_periodic q) (hd.profileSecondDeriv_periodic q hq)
      (hd.pressureGrad_periodic q hq) hd.actuator_periodic,
    lt_of_le_of_lt (hd.defect_l2 q hq) ENNReal.ofReal_lt_top⟩

open MeasureTheory Set Filter in
open scoped ContDiff ENNReal Topology in
/-- If `IsExtendedCertificate d` holds, then each forcing field `d.actuator i` is a periodic field
(`IsPeriodicField`): almost everywhere strongly measurable in `(σ, y)`, of period one in `σ`,
and square integrable over one period and `ℝ³`. The integral of its square is one term of the
sum that the certificate bounds. -/
theorem actuator_periodicField {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d) (i : Fin k) :
    IsPeriodicField (d.actuator i) :=
  ⟨hd.actuator_measurable i, hd.actuator_periodic i,
    lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans
      hd.actuator_norm) ENNReal.ofReal_lt_top⟩

end Breakdown.Cert
