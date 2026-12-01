/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeDefs
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The statements of the shape step: what a field given by shape data has to satisfy

A field given by shape data is the real part of a sum of key fields, each a phase times components
built from amplitude splines in a chart. `Breakdown.CertCell.GivenShape.ShapeParts` collects the 33
propositions of the shape step, from smoothness of a joined spline to regularity, decay, zero
divergence, symmetries and the harmonic expansion of the field. If `ShapeParts` holds and the data
come from a shape entry (`IsGivenShapeEntry D X F`), then
`Breakdown.CertCell.GivenShape.layerShapeFacts_of_entry` gives `LayerShapeFacts D X`, what the cell
layer uses. `Breakdown.CertCell.GivenShape.shapeParts_closed` proves `ShapeParts`.

## Motivation

In a cell system the model profile and the actuators (the auxiliary forces) are not arbitrary
fields: they are given by shape data, finitely many splines in a chart, with phases. The cell
layer needs these fields to be regular, to decay, to be divergence free, to have the
symmetries of the certificate and a finite expansion in harmonics. This module states what has
to be proved, as one proposition per lemma, and derives the facts that the layer uses. It
serves the shape step of the cell layer (question `unforced`).

## The idea

A key `κ` (a label in `ℤ × ℤ` and a phase index) gives a complex field `keyVector`: a phase in
time, angle and radius times three components in a spherical frame, which are built from the
amplitude splines in the chart coordinates `t = ‖y‖ / (‖y‖ + L)` and `x = y₂ / ‖y‖`. The field
`shapeInfoField P D` is the real part of the sum of the key fields over the keys of `D`, and
`shapeHess P D` is the real part of the sum of their second derivatives. The 33 propositions
of `ShapeParts` go from the splines to the field. Splines: a joined spline is smooth to the
order of its joins, its gradient is Lipschitz on balls, its derivatives, reflection and
conjugate are joined splines with the expected values. Jets: a spline given by jet
coefficients is joined, and symmetry or vanishing of the coefficients gives symmetry or
vanishing of the spline. Data: the logarithmic phase is a radial phase, the origin profile is
twice continuously differentiable, and key data given for one key of each orbit under
negation and flip extend to valid field data. Keys: each key field is continuously
differentiable with a gradient that is Lipschitz on balls (`IsKeyFieldSmooth`); it is bounded
by `C / (1 + ‖y‖)`, and its first two derivatives by `C / (1 + ‖y‖)²` and `C / (1 + ‖y‖)³`
(`IsKeyFieldDecay`); it is divergence free; and it transforms by a phase or by conjugation
under time shifts, rotations about the axis, the flip, and the passage to the negative key.
Field: the same regularity, decay and zero divergence for the sum, the weak second
derivative, the symmetry class, the formula for the modes, the finite harmonic expansion,
compact support of fields whose amplitudes vanish from a chart time on, and the facts asked
of an actuator.

## Main results

* **definition** `Breakdown.CertCell.GivenShape.ShapeParts`: the structure of the 33
  propositions; a proof of it is the result of the shape step.
* **definition** `Breakdown.CertCell.GivenShape.IsKeyFieldSmooth`,
  `Breakdown.CertCell.GivenShape.IsKeyFieldDecay`: the regularity and the decay asked of one
  key field, as described above.
* **definition** `Breakdown.CertCell.GivenShape.complexDivergence`: the divergence of a field
  with values in `ℂ³`, the sum of `∂ᵢ fᵢ`.
* **definition** `Breakdown.CertCell.GivenShape.IsGivenShapeEntry`: the data of a cell layer
  come from a shape entry `F`: valid parameters and field data, `D.given` and `D.givenHess`
  are `shapeInfoField` and `shapeHess` of `F`, the labels of `F` are among `D.givenLabels`,
  and the actuators of the certificate are the fields of the compact data of `F`.
* **definition** `Breakdown.CertCell.GivenShape.LayerShapeFacts`: what the cell layer uses:
  the facts on the actuators, the flip invariance of the model, its state with a weak second
  derivative, its harmonic expansion over `D.givenLabels`, and the expansion of the field over
  every larger symmetric set.
* **all** `Breakdown.CertCell.GivenShape.layerShapeFacts_of_entry`: from `ShapeParts` and
  `IsGivenShapeEntry D X F` it follows `LayerShapeFacts D X`.
* **all** `Breakdown.CertCell.GivenShape.weakHessianState_of_parts`: from `ShapeParts`, for
  valid `P` and `D` there is a bound `B` with
  `CoerciveWeak.IsWeakSecondDerivState (shapeInfoField P D) (shapeHess P D) B`.
* **all** `Breakdown.CertCell.GivenShape.flipModel_of_parts`: from `ShapeParts`, for valid `P`
  and `D` the pair `(shapeInfoField P D, shapeHess P D)` is a flip invariant model.

The other public declarations are the 33 propositions, one definition each, such as
`JoinedSplineSmooth`, `TypeOneKeySmooth`, `KeyDivergenceFree`, `FieldHarmonicExpansion`.

* **general lemma** `Breakdown.CertCell.GivenShape.spline_differentiable`, in the last section of
  the file: basic facts that several modules use. Each has its own docstring.

## Relations

The objects are defined in `NavierStokes.Unforced.CertCell.StatementDefs` and
`NavierStokes.Unforced.CertCell.ShapeDefs`. The propositions are proved in the other modules
of the family (for example `NavierStokes.Unforced.CertCell.ShapeSplineSmooth`,
`NavierStokes.Unforced.CertCell.ShapeKeyRotation`,
`NavierStokes.Unforced.CertCell.ShapeFieldDecay`), and
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` collects the proofs.
`layerShapeFacts_of_entry` is used by `NavierStokes.Unforced.CertCell.ShapeJetEntry`. The
definitions `IsKeyFieldSmooth` and `IsGivenShapeEntry` are also used by modules of the
reduction, among them `NavierStokes.Unforced.CellReduction.InstanceStatements` and
`NavierStokes.Unforced.CellReduction.PotGenerator`.

## What stays open

The 33 propositions are stated here, not proved; the library proves all of them. That the
data of a cell layer come from a shape entry is a hypothesis, which a cell system supplies.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount atFirst)

structure IsKeyFieldSmooth (f : Space → Fin 3 → ℂ) : Prop where
  smooth : ContDiff ℝ 1 f
  gradient_slope_bound : ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ f) (Metric.closedBall 0 R)

structure IsKeyFieldDecay (f : Space → Fin 3 → ℂ) : Prop where
  bound : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C / (1 + ‖y‖) ∧ ‖fderiv ℝ f y‖ ≤ C / (1 + ‖y‖) ^ 2 ∧
    ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C / (1 + ‖y‖) ^ 3

/-- The divergence of a field with values in `ℂ³`, the sum of `∂ᵢ fᵢ`. -/
def complexDivergence (f : Space → Fin 3 → ℂ) (y : Space) : ℂ :=
  ∑ i : Fin 3, fderiv ℝ f y (unitVector i) i

def LogPhaseIsRadial : Prop :=
  ∀ rate hbase : ℝ, 0 < hbase → IsRadialPhase (logRadialPhase rate hbase)

def OriginProfileSmooth : Prop :=
  ∀ g : OriginProfile, IsOriginProfile g → ContDiffOn ℝ 2 g.eval (Set.Iio 1) ∧
    ∀ R : ℝ, R < 1 → ∃ L : NNReal, LipschitzOnWith L (deriv (deriv g.eval)) (Set.Icc (-R) R)

def JoinedSplineSmooth : Prop :=
  ∀ (a b : ℕ) (S : Spline), IsJoinedSpline a b S →
    ContDiff ℝ (min a b) (fun z : ℝ × ℝ => S.evalHalf z.1 z.2)

def JoinedSplineGradSlopeBound : Prop :=
  ∀ (a b : ℕ) (S : Spline), IsJoinedSpline a b S → 1 ≤ a → 1 ≤ b → ∀ R : ℝ, ∃ L : NNReal,
    LipschitzOnWith L (fderiv ℝ (fun z : ℝ × ℝ => S.evalHalf z.1 z.2)) (Metric.closedBall 0 R)

def SplineDerivatives : Prop :=
  ∀ (a b : ℕ) (S : Spline), IsJoinedSpline a b S →
    (1 ≤ a → IsJoinedSpline (a - 1) b (tDerivSpline S) ∧
      ∀ t x, deriv (fun t' => S.evalHalf t' x) t = (tDerivSpline S).evalHalf t x) ∧
    (1 ≤ b → IsJoinedSpline a (b - 1) (xDerivSpline S) ∧
      ∀ t x, deriv (fun x' => S.evalHalf t x') x = (xDerivSpline S).evalHalf t x)

def SplineReflection : Prop :=
  ∀ (a b : ℕ) (odd : Bool) (S : Spline), IsJoinedSpline a b S →
    IsJoinedSpline a b (reflectSpline odd S) ∧
      ∀ t x, (reflectSpline odd S).evalHalf t x = (if odd then -1 else 1) * S.evalHalf t (-x)

def SplineConjugation : Prop :=
  ∀ (a b : ℕ) (S : Spline), IsJoinedSpline a b S →
    IsJoinedSpline a b S.conj ∧ ∀ t x, S.conj.evalHalf t x = starRingEnd ℂ (S.evalHalf t x)

def SplineAgreementRules : Prop :=
  ∀ (a b : ℕ) (odd : Bool) (S T U : Spline),
    SplineAgrees S S ∧ (SplineAgrees S T → SplineAgrees T S) ∧
    (SplineAgrees S T → SplineAgrees T U → SplineAgrees S U) ∧
    (SplineAgrees S T → SplineAgrees S.conj T.conj ∧ SplineAgrees (reflectSpline odd S) (reflectSpline odd T)) ∧
    SplineAgrees S.conj.conj S ∧ SplineAgrees (reflectSpline odd (reflectSpline odd S)) S ∧
    SplineAgrees (reflectSpline odd S).conj (reflectSpline odd S.conj) ∧
    (SplineAgrees S T → IsJoinedSpline a b S → IsJoinedSpline a b T) ∧
    (SplineAgrees S T → IsFullMesh S.mesh → ∀ t x, S.evalHalf t x = T.evalHalf t x)

def JetSplineJoined : Prop :=
  ∀ H : JetSpline, IsJetAxis H.tAxis 0 1 → IsJetAxis H.xAxis (-1) 1 →
    IsJoinedSpline (H.tAxis.depth - 1) (H.xAxis.depth - 1) H.toSpline

def JetReflection : Prop :=
  ∀ (odd : Bool) (H : JetSpline), IsJetAxis H.tAxis 0 1 → IsJetAxis H.xAxis (-1) 1 →
    IsSymmetricAxis H.xAxis → H.IsReflectFixed odd → SplineAgrees H.toSpline (reflectSpline odd H.toSpline)

def JetConjReflection : Prop :=
  ∀ (odd : Bool) (H : JetSpline), IsJetAxis H.tAxis 0 1 → IsJetAxis H.xAxis (-1) 1 →
    IsSymmetricAxis H.xAxis → H.IsConjReflectFixed odd →
      SplineAgrees H.toSpline (reflectSpline odd H.toSpline.conj)

def JetStartVanish : Prop :=
  ∀ H : JetSpline, IsJetAxis H.tAxis 0 1 → IsJetAxis H.xAxis (-1) 1 → H.VanishesAtStart →
    ∀ j < cellCount H.toSpline.mesh.xBreaks, atFirst 0 (H.toSpline.piece 0 j) = 0

def JetSplineVanishesFrom : Prop :=
  ∀ (H : JetSpline) (tb : ℝ), IsJetAxis H.tAxis 0 1 → IsJetAxis H.xAxis (-1) 1 →
    (∀ k p e, tb ≤ H.tAxis.breaks.getD k 1 → H.coef (JetDof.node k p) e = 0) →
    (∀ i s e, tb ≤ H.tAxis.breaks.getD i 1 → H.coef (JetDof.bubble i s) e = 0) →
      H.toSpline.VanishesFrom tb

def ClosureDataValid : Prop :=
  ∀ (S : Finset FieldKey) (given : FieldKey → KeyAmp), IsGivenKeyData S given →
    IsTimeFieldData (closureData S given)

def TypeOneKeySmooth : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ), IsShapeParams P → IsTimeFieldData D →
    κ ∈ D.keys → κ.label.1 ≠ 0 → IsKeyFieldSmooth (keyVector P κ (D.amp κ) σ)

def TypeTwoKeySmooth : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ), IsShapeParams P → IsTimeFieldData D →
    κ ∈ D.keys → κ.label.1 = 0 → IsKeyFieldSmooth (keyVector P κ (D.amp κ) σ)

def TypeOneKeyDecay : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ), IsShapeParams P → IsTimeFieldData D →
    κ ∈ D.keys → κ.label.1 ≠ 0 → IsKeyFieldDecay (keyVector P κ (D.amp κ) σ)

def TypeTwoKeyDecay : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ), IsShapeParams P → IsTimeFieldData D →
    κ ∈ D.keys → κ.label.1 = 0 → IsKeyFieldDecay (keyVector P κ (D.amp κ) σ)

def KeyDivergenceFree : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ) (y : Space), IsShapeParams P →
    IsTimeFieldData D → κ ∈ D.keys → complexDivergence (keyVector P κ (D.amp κ) σ) y = 0

def KeyTimeShift : Prop :=
  ∀ (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ τ : ℝ) (y : Space),
    keyVector P κ A (σ + τ) y =
      fun i => Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * τ : ℝ) : ℂ) * Complex.I) * keyVector P κ A σ y i

def KeyRotation : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ φ : ℝ) (y : Space), IsTimeFieldData D →
    κ ∈ D.keys → keyVector P κ (D.amp κ) σ (axialRot φ y) =
      fun i => Complex.exp ((((labelAzimuth P.azimuthOrder κ.label : ℝ) * φ : ℝ) : ℂ) * Complex.I) *
        rotateVec φ (keyVector P κ (D.amp κ) σ y) i

def KeyFlip : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ) (y : Space), IsTimeFieldData D →
    κ ∈ D.keys → keyVector P κ.flipKey (D.amp κ.flipKey) σ (flipPoint y) = flipVec (keyVector P κ (D.amp κ) σ y)

def KeyConjugate : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (κ : FieldKey) (σ : ℝ) (y : Space), IsTimeFieldData D →
    κ ∈ D.keys → keyVector P κ.negKey (D.amp κ.negKey) σ y = fun i => starRingEnd ℂ (keyVector P κ (D.amp κ) σ y i)

def FieldJointSmooth : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData), IsShapeParams P → IsTimeFieldData D →
    ContDiff ℝ 1 (fun z : ℝ × Space => shapeInfoField P D z.1 z.2) ∧ IsTimePeriodic (shapeInfoField P D) ∧
      AEStronglyMeasurable (fun z : ℝ × Space => shapeHess P D z.1 z.2) volume ∧ IsTimePeriodic (shapeHess P D)

def FieldDivergenceFree : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData), IsShapeParams P → IsTimeFieldData D →
    ∀ σ y, divergenceAt (shapeInfoField P D σ) y = 0

def FieldWeakHessian : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData), IsShapeParams P → IsTimeFieldData D → ∀ σ (j : Fin 3),
    IsWeakGradient (fun y => fderiv ℝ (shapeInfoField P D σ) y (unitVector j))
      (fun y => (shapeHess P D σ y).flip (unitVector j))

def FieldDecay : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData), IsShapeParams P → IsTimeFieldData D → ∃ B : ℝ, ∀ σ y,
    ‖shapeInfoField P D σ y‖ ≤ B / (1 + ‖y‖) ∧ ‖fderiv ℝ (shapeInfoField P D σ) y‖ ≤ B / (1 + ‖y‖) ^ 2 ∧
      ‖shapeHess P D σ y‖ ≤ B / (1 + ‖y‖) ^ 3

def FieldClassInvariant : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData), IsShapeParams P → IsTimeFieldData D →
    (∀ σ y, shapeInfoField P D σ (flipPoint y) = flipPoint (shapeInfoField P D σ y)) ∧
    (∀ σ y, shapeInfoField P D (σ + 1 / 2) (axialRot (Real.pi / P.azimuthOrder) y) =
      axialRot (Real.pi / P.azimuthOrder) (shapeInfoField P D σ y)) ∧
    (∀ σ y, shapeInfoField P D σ (axialRot (2 * Real.pi / P.azimuthOrder) y) =
      axialRot (2 * Real.pi / P.azimuthOrder) (shapeInfoField P D σ y))

def FieldHessFlip : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData), IsShapeParams P → IsTimeFieldData D → ∀ σ y a b,
    shapeHess P D σ (flipPoint y) (flipPoint a) (flipPoint b) = flipPoint (shapeHess P D σ y a b)

def FieldModeFormula : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData), IsShapeParams P → IsTimeFieldData D → ∀ ξ σ y,
    modeVel ξ (shapeInfoField P D) σ y = ∑ κ ∈ keysOfHarmonic P.azimuthOrder D ξ, keyVector P κ (D.amp κ) σ y

def FieldHarmonicExpansion : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (S : Finset (ℤ × ℤ)), IsShapeParams P → IsTimeFieldData D →
    harmonicsOf P.azimuthOrder D ⊆ S → (∀ β ∈ S, -β ∈ S) →
      Bridge.IsHarmonicExpansion S (shapeInfoField P D) (shapeHess P D)

def CompactFieldSupport : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (tb : ℝ), IsShapeParams P → IsCompactTimeFieldData tb D →
    ∃ R : ℝ, ∀ σ y, R < ‖y‖ → shapeInfoField P D σ y = 0

def ActuatorShape : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData) (tb : ℝ), IsShapeParams P → IsCompactTimeFieldData tb D →
    Instance.ActuatorShapeFacts P.azimuthOrder (labelsOf D) (shapeInfoField P D)

/-- The structure of the 33 propositions of the shape step, which go from the splines of shape data
to the field they give. They cover the splines and their jets, the data (radial phase, origin
profile, closure of key data), each key field (regularity, decay, zero divergence, symmetries) and
the field `shapeInfoField P D` (regularity, decay, zero divergence, weak second derivative, symmetry
class, modes, harmonic expansion, compact support, actuators). A proof of it is the result of the
shape step. -/
structure ShapeParts : Prop where
  log_phase : LogPhaseIsRadial
  origin_profile : OriginProfileSmooth
  spline_smooth : JoinedSplineSmooth
  spline_slope_bound : JoinedSplineGradSlopeBound
  spline_derivatives : SplineDerivatives
  spline_reflection : SplineReflection
  spline_conjugation : SplineConjugation
  agreement_rules : SplineAgreementRules
  jet_joined : JetSplineJoined
  jet_reflection : JetReflection
  jet_conj_reflection : JetConjReflection
  jet_start : JetStartVanish
  jet_vanish : JetSplineVanishesFrom
  closure_valid : ClosureDataValid
  type_one_smooth : TypeOneKeySmooth
  type_two_smooth : TypeTwoKeySmooth
  type_one_decay : TypeOneKeyDecay
  type_two_decay : TypeTwoKeyDecay
  key_divergence : KeyDivergenceFree
  key_time : KeyTimeShift
  key_rotation : KeyRotation
  key_flip : KeyFlip
  key_conjugate : KeyConjugate
  field_smooth : FieldJointSmooth
  field_divergence : FieldDivergenceFree
  field_weak_hessian : FieldWeakHessian
  field_decay : FieldDecay
  field_class : FieldClassInvariant
  field_hess_flip : FieldHessFlip
  field_modes : FieldModeFormula
  field_expansion : FieldHarmonicExpansion
  compact_support : CompactFieldSupport
  actuator_shape : ActuatorShape

/-- If `ShapeParts` holds, for valid `P` and `D` there is a bound `B` with
`CoerciveWeak.IsWeakSecondDerivState (shapeInfoField P D) (shapeHess P D) B`. Here `P` are shape
parameters and `D` field data. -/
theorem weakHessianState_of_parts (h : ShapeParts) (P : ShapeParams) (D : TimeFieldData)
    (hP : IsShapeParams P) (hD : IsTimeFieldData D) :
    ∃ B : ℝ, CoerciveWeak.IsWeakSecondDerivState (shapeInfoField P D) (shapeHess P D) B := by
  obtain ⟨hs, hp, hm, hhp⟩ := h.field_smooth P D hP hD
  obtain ⟨B, hB⟩ := h.field_decay P D hP hD
  exact ⟨B, ⟨hs, hp, h.field_divergence P D hP hD, hm, hhp, h.field_weak_hessian P D hP hD, hB⟩⟩

/-- If `ShapeParts` holds, then for valid shape parameters `P` and valid field data `D` the pair
`(shapeInfoField P D, shapeHess P D)` is a flip invariant model. -/
theorem flipModel_of_parts (h : ShapeParts) (P : ShapeParams) (D : TimeFieldData)
    (hP : IsShapeParams P) (hD : IsTimeFieldData D) :
    Bridge.IsFlipInvariantModel (shapeInfoField P D) (shapeHess P D) :=
  ⟨(h.field_class P D hP hD).1, h.field_hess_flip P D hP hD⟩

/-- The proposition that the data `D` of a cell layer and the instance data `X` come from a shape
entry `F`. The parameters and field data of `F` are valid, `D.given` and `D.givenHess` are
`shapeInfoField` and `shapeHess` of the model of `F`, and the harmonics of the model are among
`D.givenLabels`, a symmetric set. The actuators of the certificate are the fields `shapeInfoField`
of the compact data of `F`, with the azimuthal order of `D` and the labels `X.actuatorModes`. -/
structure IsGivenShapeEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (F : GivenShapeEntry k) : Prop where
  params_valid : IsShapeParams F.params
  model_valid : IsTimeFieldData F.model
  actuatorParams_valid : ∀ i, IsShapeParams (F.actuatorParams i)
  actuators_valid : ∀ i, IsCompactTimeFieldData (F.actuatorEdge i) (F.actuators i)
  azimuth_eq : F.params.azimuthOrder = D.azimuthOrder
  actuatorAzimuth_eq : ∀ i, (F.actuatorParams i).azimuthOrder = D.azimuthOrder
  given_eq : D.given = shapeInfoField F.params F.model
  givenHess_eq : D.givenHess = shapeHess F.params F.model
  labels_cover : harmonicsOf D.azimuthOrder F.model ⊆ D.givenLabels
  labels_symm : ∀ β ∈ D.givenLabels, -β ∈ D.givenLabels
  actuator_eq : ∀ i, D.cert.actuator i = shapeInfoField (F.actuatorParams i) (F.actuators i)
  actuatorModes_eq : ∀ i, X.actuatorModes i = labelsOf (F.actuators i)

/-- The facts on the given field and the actuators that the cell layer uses, for cell layer data `D`
and instance data `X`. They are `Instance.ActuatorShapeFacts` for each actuator, the flip invariance
of the model `(D.given, D.givenHess)`, its state with a weak second derivative
(`CoerciveWeak.IsWeakSecondDerivState` with some bound) and its harmonic expansion over
`D.givenLabels`. The fifth is the expansion of `D.given` in the modes of every symmetric set that
contains `D.givenLabels`. -/
structure LayerShapeFacts {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) : Prop where
  actuator_shape : ∀ i, Instance.ActuatorShapeFacts D.azimuthOrder (X.actuatorModes i) (D.cert.actuator i)
  flip_model : Bridge.IsFlipInvariantModel D.given D.givenHess
  model_state : ∃ B : ℝ, CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B
  model_harmonics : Bridge.IsHarmonicExpansion D.givenLabels D.given D.givenHess
  harmonics_span : ∀ S : Finset (ℤ × ℤ), D.givenLabels ⊆ S → (∀ β ∈ S, -β ∈ S) → ∀ σ y i,
    D.given σ y i = ∑ β ∈ S, (modeVel β D.given σ y i).re

/-- If `ShapeParts` and `IsGivenShapeEntry D X F` hold, then `LayerShapeFacts D X` holds: the facts
on the given field and the actuators that the cell layer uses. The hypothesis
`IsGivenShapeEntry D X F` says that the cell layer data `D` and the instance data `X` come from the
shape entry `F`. -/
theorem layerShapeFacts_of_entry (h : ShapeParts) {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM) (F : GivenShapeEntry k)
    (hF : IsGivenShapeEntry D X F) : LayerShapeFacts D X := by
  have hcov : harmonicsOf F.params.azimuthOrder F.model ⊆ D.givenLabels := hF.azimuth_eq ▸ hF.labels_cover
  refine ⟨fun i => ?_, ?_, ?_, ?_, fun S hS hSy σ y i => ?_⟩
  · rw [hF.actuatorModes_eq i, hF.actuator_eq i, ← hF.actuatorAzimuth_eq i]
    exact h.actuator_shape (F.actuatorParams i) (F.actuators i) (F.actuatorEdge i) (hF.actuatorParams_valid i)
      (hF.actuators_valid i)
  · rw [hF.given_eq, hF.givenHess_eq]
    exact flipModel_of_parts h F.params F.model hF.params_valid hF.model_valid
  · rw [hF.given_eq, hF.givenHess_eq]
    exact weakHessianState_of_parts h F.params F.model hF.params_valid hF.model_valid
  · rw [hF.given_eq, hF.givenHess_eq]
    exact h.field_expansion F.params F.model D.givenLabels hF.params_valid hF.model_valid hcov hF.labels_symm
  · rw [hF.given_eq]
    exact (h.field_expansion F.params F.model S hF.params_valid hF.model_valid (hcov.trans hS) hSy).field_span σ y i

end GivenShape

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.GivenShape

open scoped ContDiff in
/-- Assume `JoinedSplineSmooth` (every joined spline of orders `a`, `b` is `C^(min a b)`). If `S`
is a joined spline of orders `a ≥ 1` and `b ≥ 1` (`IsJoinedSpline a b S`), then
`p ↦ S.evalHalf p.1 p.2` is differentiable on `ℝ × ℝ`. -/
theorem spline_differentiable (hsm : JoinedSplineSmooth) {a b : ℕ} {S : CellCert.GivenFields.Spline} (hS : IsJoinedSpline a b S)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : Differentiable ℝ (fun p : ℝ × ℝ => S.evalHalf p.1 p.2) :=
  ((hsm a b S hS).of_le (le_min (by exact_mod_cast ha) (by exact_mod_cast hb))).differentiable one_ne_zero

end Breakdown.CertCell.GivenShape
