/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointConcreteProjection.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.FreezingConcreteMultipliers
public import Euler.Torus.Endpoint.FreezingSolvability
public import Euler.Torus.Endpoint.MixedOperators
public import Euler.Torus.Endpoint.MixedProjection
public import Euler.Torus.Endpoint.RealFourierTransfer
public import Euler.Torus.Endpoint.SpatialRegularity
public import Euler.Torus.Endpoint.WeakInstantaneous

/-!
# The Leray projections on Hölder fields and their counterparts in `L²`

We build the Leray projection on Hölder fields of exponent `1/2` on the torus as a Fourier
multiplier, and a second projection for fields with values in paths in time, which also subtracts
the time mean. The main result is `TorusEuler.endpointStrongSpatialLeray_agrees_L2`: in `L²` the
projected field is the orthogonal projection of the field onto the weakly divergence-free fields.
`Euler.Torus.Endpoint.ConcreteInverses` inserts both projections,
`TorusEuler.endpointStrongSpatialLeray` and `TorusEuler.endpointStrongMixedLeray`, into the freezing
argument.

## Motivation

Appendix A of the paper uses the Leray projection `P` on the Hölder space `C^{0,1/2}(𝕋³; ℝ³)` and
the projection `R = P Q` on Hölder fields with values in paths in time, where `Q` subtracts the
time mean. Lemma A.2 and the proof of Theorem A.1 take for granted that both are bounded on
these spaces and that they are the orthogonal projections known from `L²`. This module
constructs the two projections as Fourier multipliers on half-Hölder fields and proves what the
freezing argument and the recovery of the velocity at each time ask of them. Theorem A.1 gives
Theorem 4.2, the inverse that selects the mean corrections.

## The idea

At the frequency `k` the symbol of `P` is the orthogonal projection onto the plane perpendicular
to `k`. It is smooth away from zero and homogeneous of degree zero, so the multiplier theorem for
half-Hölder fields gives a bounded operator whose Fourier coefficients are the symbol applied to
the coefficients of the field. Since the fields are real, the real symbol is extended to complex
coefficients, the complex multiplier is applied to the field, and the real part is taken. The
symbol is even in the frequency, so the operator acts on the real moments of a field, against
the cosines and sines, by the real symbol.

A continuous field is determined by its Fourier coefficients. The orthogonal projection of `L²`
onto the weakly divergence-free fields has the same coefficients, so on a Hölder field the two
projections agree. Three properties follow: the multiplier is idempotent, the fields that it
fixes are the weakly divergence-free Hölder fields, and it is symmetric for the `L²` pairing
with the fields that it fixes. The same construction with the symbol on paths gives `R = P Q`.
Its counterpart is the orthogonal projection of `L²` of time and label onto the fields that are
weakly divergence-free and have time mean zero. Hence a projected path-valued field has time
integral zero at every label.

## Main results

* **definition** `TorusEuler.endpointStrongSpatialLeray`: the Leray projection on half-Hölder
  fields on the torus with values in `ℝ³`, the Fourier multiplier with symbol `angularLeray`.
* **lemma** `TorusEuler.endpointStrongSpatialLeray_agrees_L2`: for every half-Hölder field `u`,
  the class in `L²` of the projected field is the orthogonal projection of the class of `u` onto
  the weakly divergence-free fields.
* **lemma** `TorusEuler.endpointStrongSpatialLeray_fixed_iff` and
  `TorusEuler.endpointStrongSpatialLeray_idempotent`: a half-Hölder field is fixed by the
  projection exactly when it is weakly divergence-free, and the projection is idempotent.
* **definition** `TorusEuler.endpointStrongSpatialProjection`: the same projection with values in
  the subspace of divergence-free half-Hölder fields; by
  `TorusEuler.endpointStrongSpatialProjection_agrees_weak` it corresponds to the orthogonal
  projection of `L²` under the embedding of Hölder fields.
* **definition** `TorusEuler.endpointStrongMixedLeray`: the projection `P Q` on half-Hölder
  fields with values in the paths `L²((0, T]; ℝ³)`, the multiplier with symbol
  `angularTimeLeray T`.
* **lemma** `TorusEuler.endpointStrongMixedLeray_agrees_L2` and
  `TorusEuler.endpointStrongMixedLeray_idempotent`: for `T > 0`, the path-valued projection
  corresponds to the orthogonal projection of `L²` of time and label onto the weakly
  divergence-free fields of time mean zero, and it is idempotent.
* **lemma** `TorusEuler.endpointStrongMixedLeray_timeIntegral_eq_zero`: for `T > 0`, every
  projected path-valued field has time integral zero at every label.
* **lemma** `TorusEuler.endpointStrongSpatialLeray_complexCoefficient`,
  `TorusEuler.endpointStrongSpatialLeray_pairing`,
  `TorusEuler.endpointStrongMixedLeray_complexCoefficient` and
  `TorusEuler.endpointStrongMixedLeray_pairing`: for each of the two projections, the law for
  the complex Fourier coefficients and the symmetry for the `L²` pairing with fixed fields.
  These are the two inputs of the freezing argument.

## Relations

Both projections are `TorusEuler.realHomogeneousHalfHolderMultiplier`
(`Euler.Torus.Endpoint.FreezingConcreteMultipliers`), the real form of the multiplier
`TorusEuler.homogeneousHalfHolderMultiplier`
(`Euler.Torus.Endpoint.HalfHolderFourierMultiplier`). The symbols are in
`Euler.Torus.Endpoint.AngularLeraySymbol` and the complex extension in
`Euler.Torus.Endpoint.Complexification`. The projections of `L²` are
`TorusEuler.periodicRealLeray` (`Euler.Torus.Endpoint.PeriodicLerayReal`),
`TorusEuler.endpointWeakSpatialProjection` (`Euler.Torus.Endpoint.WeakInstantaneous`) and
`TorusEuler.endpointJointConstraintProjection` (`Euler.Torus.Endpoint.MixedProjection`); the
passage between real moments and complex coefficients is in
`Euler.Torus.Endpoint.RealFourierTransfer`.

`Euler.Torus.Endpoint.ConcreteInverses` inserts both projections into the freezing argument.
`Euler.Torus.Endpoint.MixedTimeRecovery` passes `endpointStrongSpatialProjection_agrees_weak` to
the recovery of the velocity at each time, where it is the hypothesis of
`TorusEuler.endpointCompressedCoefficient_compat`
(`Euler.Torus.Endpoint.CoefficientCompatibility`). Outside this folder
`endpointStrongSpatialLeray` is the Leray projection of Hölder fields for the whole library:
`Euler.Torus.Fourier.PeriodicLerayHolderLift`, the stages of the folder `Induction/`, the limit
solution and its pressure (`Euler.Torus.Limit.PeriodicEulerLimit`), the folder `Terminal/` and
the statements of Appendix A in the folder `Paper/` use it.

## What stays open

The operator norms of the two projections are not estimated here. They are finite by the
multiplier theorem, with a constant that is not computed; a bound for the path-valued projection
that does not depend on `T` is in `Euler.Torus.Endpoint.MixedProjectionUniform`. Divergence-free
is meant in the weak sense, by testing against smooth potentials. The statements about the
path-valued projection need `T > 0`.
-/

@[expose] public section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)
local notation "Punctured" => ({0}ᶜ : Set Vec3)
local notation "TimePaths(" T ")" => Lp Vec3 2 (volume.restrict (Ioc (0 : ℝ) T))

section Angular

variable {H HC : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup HC] [NormedSpace ℂ HC] [CompleteSpace HC]

omit [CompleteSpace H] [CompleteSpace HC] in
/-- If a symbol with values in the real operators is smooth away from the zero frequency, so is
its complex extension along a complexification. -/
theorem contDiffOn_complexAngular (X : EndpointComplexification H HC)
    {P : Vec3 → H →L[ℝ] H} (hP : ContDiffOn ℝ ∞ P Punctured) :
    ContDiffOn ℝ ∞ (fun ξ => X.extendOperator (P ξ)) Punctured :=
  X.extendOperatorCLM.contDiff.comp_contDiffOn hP

/-- An even real angular symbol has the expected action on every real character. Let `P` be a
symbol with values in the real operators on a Hilbert space `H` that is smooth away from zero,
even and homogeneous of degree zero, and let `M` be the real multiplier built from its complex
extension. Then for every half-Hölder field `f`, every integer frequency `k` and every complex
`c`, the integral of `M f` against the real character `a ↦ Re (c e_k(a))` is `P (k)` applied to
the same integral of `f`. With `c = 1` and `c = -i` these are the cosine and sine moments. -/
theorem realHomogeneousHalfHolderMultiplier_realCoefficient
    (X : EndpointComplexification H HC) {P : Vec3 → H →L[ℝ] H}
    (hP : ContDiffOn ℝ ∞ P Punctured) (hEven : Function.Even P)
    (hHom : ∀ r : ℝ, 0 < r → ∀ ξ : Vec3, ξ ≠ 0 → P (r • ξ) = P ξ)
    (f : HalfHolder Labels H) (k : Fin 3 → ℤ) (c : ℂ) :
    (∫ a, (c * mFourier k a).re • HalfHolder.eval a
      (realHomogeneousHalfHolderMultiplier X (contDiffOn_complexAngular X hP) f)
      ∂unitTorusMeasure) =
      P (latticeVector k)
        (∫ a, (c * mFourier k a).re • HalfHolder.eval a f ∂unitTorusMeasure) := by
  let A := fun ξ => X.extendOperator (P ξ)
  let fC := HalfHolder.map X.ofReal f
  let gC := homogeneousHalfHolderMultiplier dyadicMultiplierCutoff_smooth
    dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero (contDiffOn_complexAngular X hP) fC
  have hCoeff (j : Fin 3 → ℤ) :
      mFourierCoeff (continuousHalfHolder gC) j =
        A (latticeVector j) (mFourierCoeff (continuousHalfHolder fC) j) :=
    mFourierCoeff_homogeneousHalfHolderMultiplier dyadicMultiplierCutoff_smooth
      dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero (contDiffOn_complexAngular X hP)
      (fun r hr ξ hξ => congrArg X.extendOperator (hHom r hr ξ hξ)) fC j
  have hNeg : mFourierCoeff (continuousHalfHolder gC) (-k) =
      A (latticeVector k) (mFourierCoeff (continuousHalfHolder fC) (-k)) := by
    rw [hCoeff, latticeVector_neg,
      show A (-latticeVector k) = A (latticeVector k) from
        congrArg X.extendOperator (hEven (latticeVector k))]
  have hReal (a : Labels) : X.re (continuousHalfHolder fC a) = HalfHolder.eval a f := by
    change X.re (HalfHolder.eval a (HalfHolder.map X.ofReal f)) = HalfHolder.eval a f
    rw [HalfHolder.eval_map, X.re_ofReal]
  have h := realPart_fourierCoeff_pair_transfer X.re (P (latticeVector k))
    (A (latticeVector k)) (X.re_extendOperator (P (latticeVector k)))
    (continuousHalfHolder fC) (continuousHalfHolder gC) k c hNeg (hCoeff k)
  change (∫ a, (c * mFourier k a).re • HalfHolder.eval a
    (HalfHolder.map X.re gC) ∂unitTorusMeasure) = _
  have hEval (a : Labels) : continuousHalfHolder gC a = HalfHolder.eval a gC := rfl
  simpa only [HalfHolder.eval_map, hReal, hEval] using h

end Angular

/-- The actual fixed-time Leray projection on real half-Hölder fields: the bounded operator on
the half-Hölder fields on the torus with values in `ℝ³` that is the Fourier multiplier with the
symbol `angularLeray`, extended to complex coefficients. It is the projection `P` of Appendix A,
and the rest of the library uses it as the Leray projection of Hölder fields, for example for
the pressure of the limit solution. That it is a projection onto the weakly divergence-free
fields is proved below, in `endpointStrongSpatialLeray_fixed_iff` and
`endpointStrongSpatialLeray_idempotent`. -/
def endpointStrongSpatialLeray :
    HalfHolder Labels Vec3 →L[ℝ] HalfHolder Labels Vec3 :=
  realHomogeneousHalfHolderMultiplier endpointSpatialComplexification
    (contDiffOn_complexAngular endpointSpatialComplexification contDiffOn_angularLeray)

private theorem endpointSpatial_realPart_embedding
    (u : HalfHolder Labels ComplexEuclideanVec3) :
    endpointHalfHolderToL2 (HalfHolder.map endpointSpatialComplexification.re u) =
      periodicRealPartL2 (halfHolderTorusL2 u) := by
  apply Lp.ext
  filter_upwards [endpointHalfHolderToL2_apply_ae
    (HalfHolder.map endpointSpatialComplexification.re u),
    periodicRealPartL2_apply_ae (halfHolderTorusL2 u),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) unitTorusMeasure (continuousHalfHolder u)]
    with a hLeft hRight hL2
  rw [hLeft, hRight, HalfHolder.eval_map]
  change endpointSpatialComplexification.re (HalfHolder.eval a u) =
    periodicRealPartVector (halfHolderTorusL2 u a)
  change halfHolderTorusL2 u a = HalfHolder.eval a u at hL2
  rw [hL2]
  rfl

/-- The strong real spatial projector is the same as the weak orthogonal
Leray projector under the canonical embedding: for every half-Hölder field `u` on the torus with
values in `ℝ³`, the class in `L²` of `endpointStrongSpatialLeray u` is `periodicRealLeray`, the
orthogonal projection onto the weakly divergence-free fields, applied to the class of `u`.
Idempotence, the description of the fixed fields and the pairing identity all follow from this,
and the recovery of the velocity at each time uses it to compare the Hölder and the `L²`
equations. The proof compares Fourier coefficients: the complex multiplier and the complex
orthogonal projection both act at the frequency `k` by the projection onto the complement of
`k`, and the real parts are then taken. -/
theorem endpointStrongSpatialLeray_agrees_L2 (u : HalfHolder Labels Vec3) :
    endpointHalfHolderToL2 (endpointStrongSpatialLeray u) =
      periodicRealLeray (endpointHalfHolderToL2 u) := by
  let X := endpointSpatialComplexification
  let P := fun ξ => X.extendOperator (angularLeray ξ)
  let f := HalfHolder.map X.ofReal u
  let g := homogeneousHalfHolderMultiplier dyadicMultiplierCutoff_smooth
    dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero
    (contDiffOn_complexAngular X contDiffOn_angularLeray) f
  have hG : halfHolderTorusL2 g = periodicComplexLeray (halfHolderTorusL2 f) := by
    apply homogeneousHalfHolderMultiplier_agrees_L2 dyadicMultiplierCutoff_smooth
      dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero
      (contDiffOn_complexAngular X contDiffOn_angularLeray)
      (fun r hr ξ _ => congrArg X.extendOperator (angularLeray_pos_smul hr ξ))
      (periodicComplexLeray.restrictScalars ℝ)
    intro v k
    change mFourierCoeff (periodicComplexLeray v) k = P (latticeVector k) (mFourierCoeff v k)
    rw [← periodicL2Coefficient_eq_mFourierCoeff, ← periodicL2Coefficient_eq_mFourierCoeff,
      periodicL2Coefficient_leray, show P (latticeVector k) = lerayModeProjection k from
        endpointComplexify_angularLeray_latticeVector k]
  have hReal : HalfHolder.map X.re f = u := by
    apply HalfHolder.ext
    intro a
    simp only [f, HalfHolder.eval_map, X.re_ofReal]
  change endpointHalfHolderToL2 (HalfHolder.map X.re g) = _
  rw [endpointSpatial_realPart_embedding, hG, ← periodicRealLeray_realPart_eq,
    ← endpointSpatial_realPart_embedding, hReal]

/-- A half-Hölder field on the torus is fixed by the Leray projection `endpointStrongSpatialLeray`
exactly when it is weakly divergence-free, that is, lies in `endpointHalfHolderSolenoidal`. This
identifies the space on which the fixed-time inverse of Lemma A.2 acts, and the limit solution
and the pressure construction use it to pass between `P u = u` and `div u = 0`. Both directions
follow from `endpointStrongSpatialLeray_agrees_L2` and the injectivity of the embedding of
Hölder fields into `L²`. -/
theorem endpointStrongSpatialLeray_fixed_iff (u : HalfHolder Labels Vec3) :
    endpointStrongSpatialLeray u = u ↔ u ∈ endpointHalfHolderSolenoidal := by
  change endpointStrongSpatialLeray u = u ↔ endpointHalfHolderToL2 u ∈ endpointSpatialSolenoidal
  constructor
  · intro h
    have hP := endpointStrongSpatialLeray_agrees_L2 u
    rw [h] at hP
    rw [hP, ← range_periodicRealLeray]
    exact ⟨_, rfl⟩
  · intro h
    apply endpointHalfHolderToL2_injective
    rw [endpointStrongSpatialLeray_agrees_L2]
    exact Submodule.starProjection_eq_self_iff.mpr h

/-- The Leray projection on half-Hölder fields is idempotent: projecting twice is projecting
once. The freezing argument asks this of its projection. The proof: the projected field is
weakly divergence-free by `endpointStrongSpatialLeray_agrees_L2`, hence fixed. -/
theorem endpointStrongSpatialLeray_idempotent (u : HalfHolder Labels Vec3) :
    endpointStrongSpatialLeray (endpointStrongSpatialLeray u) = endpointStrongSpatialLeray u := by
  apply (endpointStrongSpatialLeray_fixed_iff _).2
  change endpointHalfHolderToL2 (endpointStrongSpatialLeray u) ∈ endpointSpatialSolenoidal
  rw [endpointStrongSpatialLeray_agrees_L2, ← range_periodicRealLeray]
  exact ⟨_, rfl⟩

/-- The Leray projection on half-Hölder fields, with values in the closed subspace
`endpointHalfHolderSolenoidal` of weakly divergence-free half-Hölder fields. The fixed-time
equation `P (K(t) v) = g(t)` of the recovery step is written with it
(`Euler.Torus.Endpoint.InstantaneousInverse`, `Euler.Torus.Endpoint.MixedTimeRecovery`). -/
def endpointStrongSpatialProjection :
    HalfHolder Labels Vec3 →L[ℝ] endpointHalfHolderSolenoidal :=
  endpointStrongSpatialLeray.codRestrict _ (fun f =>
    (endpointStrongSpatialLeray_fixed_iff _).mp (endpointStrongSpatialLeray_idempotent f))

/-- For every half-Hölder field `f`, the orthogonal projection of the class of `f` in `L²` onto
the weakly divergence-free fields is the class of the Hölder projection of `f`. This is the
compatibility of the two projections that `endpointCompressedCoefficient_compat` and the
recovery of the velocity at each time take as a hypothesis. It restates
`endpointStrongSpatialLeray_agrees_L2` for the projections with values in the subspaces. -/
theorem endpointStrongSpatialProjection_agrees_weak (f : HalfHolder Labels Vec3) :
    endpointWeakSpatialProjection (endpointHalfHolderToL2 f) =
      endpointSolenoidalEmbedding (endpointStrongSpatialProjection f) := by
  apply Subtype.ext
  exact (endpointStrongSpatialLeray_agrees_L2 f).symm

/-- The Leray projection acts on the real Fourier moments of a half-Hölder field by its symbol:
the integral of the projected field against a real character of frequency `k` is `angularLeray`
at `k` applied to the same integral of the field. -/
theorem endpointStrongSpatialLeray_realCoefficient (u : HalfHolder Labels Vec3)
    (k : Fin 3 → ℤ) (c : ℂ) :
    (∫ a, endpointRealFourierCharacter k c a • HalfHolder.eval a (endpointStrongSpatialLeray u)
      ∂unitTorusMeasure) =
      angularLeray (latticeVector k)
        (∫ a, endpointRealFourierCharacter k c a • HalfHolder.eval a u ∂unitTorusMeasure) :=
  realHomogeneousHalfHolderMultiplier_realCoefficient endpointSpatialComplexification
    contDiffOn_angularLeray angularLeray_neg
    (fun _ hr ξ _ => angularLeray_pos_smul hr ξ) u k c

/-- The Leray projection acts on complex Fourier coefficients by its symbol: for every
half-Hölder field `u` and integer frequency `k`, the Fourier coefficient at `k` of the
complexified projected field is the complex extension of `angularLeray` at `k` applied to the
coefficient of the complexified field. The freezing argument takes this law as the description
of its projection (`Euler.Torus.Endpoint.ConcreteInverses`), and
`Euler.Torus.Induction.ParentVelocityEstimates` and `Euler.Torus.Induction.TruncatedChildStage`
use it for the Fourier coefficients of projected fields. It follows from the law for real
moments, `endpointStrongSpatialLeray_realCoefficient`, by the transfer of
`Euler.Torus.Endpoint.RealFourierTransfer`. -/
theorem endpointStrongSpatialLeray_complexCoefficient (u : HalfHolder Labels Vec3)
    (k : Fin 3 → ℤ) :
    complexifiedHalfHolderFourierCoeff endpointSpatialComplexification
      (endpointStrongSpatialLeray u) k =
    endpointSpatialComplexification.extendOperator (angularLeray (latticeVector k))
      (complexifiedHalfHolderFourierCoeff endpointSpatialComplexification u k) :=
  complexifiedHalfHolderFourierCoeff_multiplier_of_realCharacterMoments
    endpointSpatialComplexification endpointStrongSpatialLeray angularLeray
    endpointStrongSpatialLeray_realCoefficient u k

/-- The concrete, fixed-time spatial Leray projector commutes with torus translation. -/
theorem endpointStrongSpatialLeray_torusTranslate (b : Labels) (z : HalfHolder Labels Vec3) :
    endpointStrongSpatialLeray (HalfHolder.torusTranslate b z) =
      HalfHolder.torusTranslate b (endpointStrongSpatialLeray z) :=
  halfHolder_torusTranslate_commutes_of_complexFourierCoefficient endpointSpatialComplexification
    endpointStrongSpatialLeray
    (fun k => endpointSpatialComplexification.extendOperator (angularLeray (latticeVector k)))
    endpointStrongSpatialLeray_complexCoefficient b z

/-- The Leray projection is symmetric for the `L²` pairing with the fields that it fixes: for
every half-Hölder field `w` and every field `v` with `P v = v`, the `L²` inner product of `P w`
with `v` is that of `w` with `v`. The freezing argument uses this identity to turn pointwise
coercivity of the coefficient into the `L²` estimate of the proof of Lemma A.2. It holds because
the class of `P w` is the orthogonal projection of the class of `w` and `v` lies in its range. -/
theorem endpointStrongSpatialLeray_pairing (w : HalfHolder Labels Vec3)
    (v : freezingFixedSpace endpointStrongSpatialLeray) :
    ⟪freezingHaarEmbedding (endpointStrongSpatialLeray w), freezingHaarEmbedding v.val⟫_ℝ =
      ⟪freezingHaarEmbedding w, freezingHaarEmbedding v.val⟫_ℝ := by
  have hv : v.val ∈ endpointHalfHolderSolenoidal :=
    (endpointStrongSpatialLeray_fixed_iff _).mp ((mem_freezingFixedSpace _ _).mp v.property)
  let z := endpointSolenoidalEmbedding ⟨v.val, hv⟩
  let : CompleteSpace endpointSpatialSolenoidal :=
    isClosed_endpointSpatialSolenoidal.completeSpace_coe
  change ⟪endpointHalfHolderToL2 (endpointStrongSpatialLeray w), (z : Lp Vec3 2 unitTorusMeasure)⟫_ℝ =
    ⟪endpointHalfHolderToL2 w, (z : Lp Vec3 2 unitTorusMeasure)⟫_ℝ
  rw [endpointStrongSpatialLeray_agrees_L2]
  exact endpointSpatialSolenoidal.inner_orthogonalProjectionOnto_eq_of_mem_right z _

/-- The actual path-valued projection imposes both the spatial Leray and the
zero-time-mean constraints: the bounded operator on the half-Hölder fields on the torus with
values in the paths `L²((0, T]; ℝ³)` that is the Fourier multiplier with the symbol
`angularTimeLeray T`, extended to complex coefficients. It is the projection `R = P Q` of the
second case of Lemma A.2 and of the proof of Theorem A.1, and the mean correction is the solution
of an equation projected by it (`Euler.Torus.Endpoint.PhysicalMeanSolve`). For `T > 0` it is a
projection onto the fields that are weakly divergence-free with time integral zero; see
`endpointStrongMixedLeray_agrees_L2` and `endpointStrongMixedLeray_idempotent`. -/
def endpointStrongMixedLeray (T : ℝ) :
    HalfHolder Labels TimePaths(T) →L[ℝ] HalfHolder Labels TimePaths(T) :=
  let X := endpointL2Complexification (volume.restrict (Ioc 0 T))
  realHomogeneousHalfHolderMultiplier X
    (contDiffOn_complexAngular X (contDiffOn_angularTimeLeray T))

set_option maxHeartbeats 600000 in
/-- The path-valued projection acts on the real Fourier moments of a field by its symbol: the
integral of the projected field against a real character of frequency `k` is
`angularTimeLeray T` at `k` applied to the same integral of the field. -/
theorem endpointStrongMixedLeray_realCoefficient (T : ℝ) (u : HalfHolder Labels TimePaths(T))
    (k : Fin 3 → ℤ) (c : ℂ) :
    (∫ a, endpointRealFourierCharacter k c a • HalfHolder.eval a (endpointStrongMixedLeray T u)
      ∂unitTorusMeasure) =
      angularTimeLeray T (realFourierFrequency k)
        (∫ a, endpointRealFourierCharacter k c a • HalfHolder.eval a u ∂unitTorusMeasure) := by
  let X := endpointL2Complexification (volume.restrict (Ioc 0 T))
  have hEven : Function.Even (angularTimeLeray T) := by
    intro ξ
    simp only [angularTimeLeray, angularLeray_neg]
  exact realHomogeneousHalfHolderMultiplier_realCoefficient X (contDiffOn_angularTimeLeray T)
    hEven (fun r hr ξ _ => angularTimeLeray_pos_smul T hr ξ) u k c

set_option maxHeartbeats 800000 in
/-- The path-valued projection acts on complex Fourier coefficients by its symbol: the Fourier
coefficient at `k` of the complexified projected field is the complex extension of
`angularTimeLeray T` at `k` applied to the coefficient of the complexified field. The freezing
argument takes this law as the description of its projection
(`Euler.Torus.Endpoint.ConcreteInverses`). It follows from
`endpointStrongMixedLeray_realCoefficient` by the transfer of
`Euler.Torus.Endpoint.RealFourierTransfer`. -/
theorem endpointStrongMixedLeray_complexCoefficient (T : ℝ) (u : HalfHolder Labels TimePaths(T))
    (k : Fin 3 → ℤ) :
    let X := endpointL2Complexification (volume.restrict (Ioc 0 T))
    complexifiedHalfHolderFourierCoeff X (endpointStrongMixedLeray T u) k =
      X.extendOperator (angularTimeLeray T (latticeVector k))
        (complexifiedHalfHolderFourierCoeff X u k) := by
  let X := endpointL2Complexification (volume.restrict (Ioc 0 T))
  exact complexifiedHalfHolderFourierCoeff_multiplier_of_realCharacterMoments X
    (endpointStrongMixedLeray T) (angularTimeLeray T)
    (endpointStrongMixedLeray_realCoefficient T) u k

/-- For `T > 0` and every half-Hölder field `u` with values in the paths `L²((0, T]; ℝ³)`, the
image in `L²` of time and label of the projected field is the orthogonal projection of the image
of `u` onto `endpointTorusSpace T`, the fields that are weakly divergence-free and have time mean
zero. So the path-valued projection of the Hölder theory is the projection of the weak theory,
which `Euler.Torus.Endpoint.MixedTimeRecovery` needs to read the Hölder solution as the weak
one. The proof compares the real Fourier moments of both sides with
`endpointMixedToJoint_eq_projection_of_fourierCoeff`. -/
theorem endpointStrongMixedLeray_agrees_L2 {T : ℝ} (hT : 0 < T)
    (u : HalfHolder Labels TimePaths(T)) :
    endpointMixedToJoint T (endpointStrongMixedLeray T u) =
      endpointJointConstraintProjection T (endpointMixedToJoint T u) :=
  endpointMixedToJoint_eq_projection_of_fourierCoeff hT u (endpointStrongMixedLeray T u)
    (endpointStrongMixedLeray_realCoefficient T u)

/-- For `T > 0` the path-valued projection is idempotent. The freezing argument asks this of its
projection. The proof embeds into `L²` of time and label, where the projection is orthogonal by
`endpointStrongMixedLeray_agrees_L2`, and uses that the embedding is injective. -/
theorem endpointStrongMixedLeray_idempotent {T : ℝ} (hT : 0 < T)
    (u : HalfHolder Labels TimePaths(T)) :
    endpointStrongMixedLeray T (endpointStrongMixedLeray T u) = endpointStrongMixedLeray T u := by
  apply endpointMixedToJoint_injective T
  rw [endpointStrongMixedLeray_agrees_L2 hT, endpointStrongMixedLeray_agrees_L2 hT,
    endpointJointConstraintProjection]
  exact Submodule.starProjection_eq_self_iff.mpr ((endpointTorusSpace T).starProjection_apply_mem _)

/-- For `T > 0`, the image in `L²` of time and label of a projected path-valued field lies in
`endpointTorusSpace T`: it is weakly divergence-free and has time mean zero. -/
theorem endpointStrongMixedLeray_mem_weak {T : ℝ} (hT : 0 < T)
    (u : HalfHolder Labels TimePaths(T)) :
    endpointMixedToJoint T (endpointStrongMixedLeray T u) ∈ endpointTorusSpace T := by
  rw [endpointStrongMixedLeray_agrees_L2 hT, ← range_endpointJointConstraintProjection]
  exact ⟨_, rfl⟩

/-- The time mean of a strongly projected path vanishes at every spatial label: for `T > 0`,
every half-Hölder field `u` with values in the paths `L²((0, T]; ℝ³)` and every label `a`, the
path of the projected field at `a` has time integral zero. This is the condition `z(T) = 0` of
the endpoint problem for the displacement `z`, the primitive of the label velocity; and because
of it the coercivity of the coefficient is needed only on such paths
(`Euler.Torus.Endpoint.ConcreteInverses`). The proof: the image of the projected field in `L²`
of time and label has time integral zero, so the Hölder field of the integrals up to time `T`
vanishes in `L²` of the torus, hence at every label by continuity. -/
theorem endpointStrongMixedLeray_timeIntegral_eq_zero {T : ℝ} (hT : 0 < T)
    (u : HalfHolder Labels TimePaths(T)) (a : Labels) :
    endpointIntegral T (HalfHolder.eval a (endpointStrongMixedLeray T u)) = 0 := by
  let v := endpointStrongMixedLeray T u
  let w := endpointMixedToJoint T v
  have hw : w ∈ endpointTorusSpace T := endpointStrongMixedLeray_mem_weak hT u
  have hWeak : endpointTorusTimeIntegral hT.le w = 0 :=
    (endpointTimeIntegral_eq_zero_iff hT.le w).mpr ((mem_endpointTorusSpace_iff_slices T w).mp hw).1
  have hStrong : HalfHolder.map (endpointPrimitiveEvaluation ⟨T, hT.le, le_rfl⟩) v = 0 := by
    apply endpointHalfHolderToL2_injective
    rw [endpointMixedToJoint_terminal hT.le, map_zero]
    exact hWeak
  have ha := congrArg (HalfHolder.eval a) hStrong
  rw [HalfHolder.eval_map, endpointPrimitiveEvaluation_apply, map_zero, endpointPrimitive,
    intervalIntegral.integral_of_le hT.le, ← endpointIntegral_apply] at ha
  exact ha

set_option maxHeartbeats 800000 in
private theorem endpointMixedToJoint_inner_eq_freezingHaarEmbedding {T : ℝ}
    (u v : HalfHolder Labels TimePaths(T)) :
    ⟪endpointMixedToJoint T u, endpointMixedToJoint T v⟫_ℝ =
      ⟪freezingHaarEmbedding u, freezingHaarEmbedding v⟫_ℝ := by
  have h (w : HalfHolder Labels TimePaths(T)) :
      ‖endpointMixedToJoint T w‖ ^ 2 = ‖freezingHaarEmbedding w‖ ^ 2 := by
    rw [endpointMixedToJoint_norm_sq, norm_freezingHaarEmbedding_eq, Real.sq_sqrt]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have huv := h (u + v)
  rw [map_add, map_add, norm_add_sq_real, norm_add_sq_real, h u, h v] at huv
  linarith

set_option maxHeartbeats 800000 in
/-- For `T > 0` the path-valued projection is symmetric for the `L²` pairing with the fields
that it fixes: for every path-valued half-Hölder field `w` and every `v` with `R v = v`, the
inner product of `R w` with `v` in `L²` of the torus with values in paths is that of `w` with
`v`. The freezing argument uses this identity for the `L²` estimate of the proof of Lemma A.2.
The proof passes to `L²` of time and label, where the pairing is the same and the projection is
orthogonal. -/
theorem endpointStrongMixedLeray_pairing {T : ℝ} (hT : 0 < T) (w : HalfHolder Labels TimePaths(T))
    (v : freezingFixedSpace (endpointStrongMixedLeray T)) :
    ⟪freezingHaarEmbedding (endpointStrongMixedLeray T w), freezingHaarEmbedding v.val⟫_ℝ =
      ⟪freezingHaarEmbedding w, freezingHaarEmbedding v.val⟫_ℝ := by
  have hv := (mem_freezingFixedSpace _ _).mp v.property
  have hmem : endpointMixedToJoint T v.val ∈ endpointTorusSpace T := by
    rw [← hv]
    exact endpointStrongMixedLeray_mem_weak hT v.val
  let z : endpointTorusSpace T := ⟨endpointMixedToJoint T v.val, hmem⟩
  let : CompleteSpace (endpointTorusSpace T) := (isClosed_endpointTorusSpace T).completeSpace_coe
  rw [← endpointMixedToJoint_inner_eq_freezingHaarEmbedding,
    ← endpointMixedToJoint_inner_eq_freezingHaarEmbedding, endpointStrongMixedLeray_agrees_L2 hT]
  exact (endpointTorusSpace T).inner_orthogonalProjectionOnto_eq_of_mem_right z _

end

end TorusEuler
