/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Paths
public import Euler.Analysis.Lp.Supported.ConstructedEvolution
public import Euler.Mean.Coefficients.PathJets

/-!
# Angle-independent coefficients acting on cylinder L²

Spatial coefficient fields act on ℝ³ × T by pointwise multiplication. Mixed translation intertwines
these operators exactly as L² operators. The homogeneous evolution on the cylinder is constructed
from the Banach-algebra fundamental fields of the spatial coefficient. Its H³ bound is used only on
the spatial support; no angular regularity or global H³ extension is assumed.

## Main definitions

* `liftedOperator`: the multiplication operator of a spatial coefficient on supported cylinder L²
* `liftedOperatorPath`: the entire coefficient time path, acting on the supported cylinder
* `liftedOperatorPathLinear`: the linear map underlying coefficient-path lifting
* `liftedOperatorPathMap`: lifting spatial coefficient paths to cylinder operators is a linear
  contraction
* `constructedEvolution`: the cylinder evolution constructed from the spatial fundamental fields

## Main results

* `operator_intertwines`: mixed translation intertwines the spatial multiplication operators
* `liftedOperatorPath_norm`: pointwise operator lifting does not enlarge the uniform coefficient
  norm
* `liftedOperatorPathMap_norm`: the L² lifting loses no coefficient amplitude
* `constructedEvolution_propagator_norm`: the cylinder propagator retains the exact relative H3
  profile on spatial support

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderCoefficients

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpSupportedMultiplier
  Euler.LpSupportedEvolution Euler.LpSupportedConstructedEvolution Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.LinearDuhamel Euler.LinearFundamentalExistence Euler.MeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The canonical operator normed ring on the coefficient fibre. -/
public local instance coefficientOperatorNormedRing :
    NormedRing (V →L[ℝ] V) := inferInstance
/-- The canonical normed ring of bounded spatial coefficient fields. -/
public local instance spatialCoefficientNormedRing :
    NormedRing (ℝ^3 →ᵇ V →L[ℝ] V) := inferInstance
/-- The canonical normed ring of bounded coefficient fields on the lifted cylinder. -/
public local instance liftedCoefficientNormedRing :
    NormedRing (LiftDomain period →ᵇ V →L[ℝ] V) := inferInstance

variable (S : Set ℝ^3) (hS : MeasurableSet S)

/-- The induced normed additive group on supported cylinder L². -/
public local instance supportedNormedAddCommGroup :
    NormedAddCommGroup (Supported period V S hS) := inferInstance
/-- The induced real inner product on supported cylinder L². -/
public local instance supportedInnerProductSpace :
    InnerProductSpace ℝ (Supported period V S hS) := inferInstance
/-- The canonical operator norm on endomorphisms of supported cylinder L². -/
public local instance supportedOperatorNormedAddCommGroup :
    NormedAddCommGroup (Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance
/-- The canonical real normed space of operators on supported cylinder L². -/
public local instance supportedOperatorNormedSpace :
    NormedSpace ℝ (Supported period V S hS →L[ℝ] Supported period V S hS) :=
  inferInstance
/-- The canonical operator normed ring on supported cylinder L². -/
public local instance supportedOperatorNormedRing :
    NormedRing (Supported period V S hS →L[ℝ] Supported period V S hS) :=
  inferInstance

/-- The multiplication operator of a spatial coefficient on supported cylinder L². -/
@[expose] def liftedOperator (A : ℝ^3 →ᵇ V →L[ℝ] V) :
    Supported period V S hS →L[ℝ] Supported period V S hS :=
  operator (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
      (fieldLift period A)

omit [CompleteSpace V] in
/-- Mixed translation intertwines the spatial multiplication operators. -/
theorem operator_intertwines (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω)
    (a : LiftTangent) (ha : Euler.LpSupportedTranslation.shiftedSet a.1 S ⊆ Ω)
    (A : ℝ^3 →ᵇ V →L[ℝ] V) (u : Supported period V S hS) :
    liftedOperator period Ω hΩ (translated A a.1)
        (Euler.LpCylinderTranslation.intoLarger period a S Ω hS hΩ ha u) =
      Euler.LpCylinderTranslation.intoLarger period a S Ω hS hΩ ha
      (liftedOperator period S hS A u) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [full_ae (liftMeasure period) (fieldLift period (translated A a.1))
      (translate period a (u : CylinderL2 period V)),
    translate_ae period a (u : CylinderL2 period V),
    translate_ae period a
        (full (liftMeasure period) (fieldLift period A) (u : CylinderL2 period V)),
    (measurePreserving_translation period (coveringMap period a)).quasiMeasurePreserving.ae
      (full_ae (liftMeasure period) (fieldLift period A) (u : CylinderL2 period V))]
    with x hl hu hr hA
  change (full (liftMeasure period) (fieldLift period (translated A a.1))
    (translate period a (u : CylinderL2 period V))) x =
      (translate period a
          (full (liftMeasure period) (fieldLift period A) (u : CylinderL2 period V))) x
  rw [hl,hu,hr,hA]
  rfl

variable (T : ℝ)

/-- The entire coefficient time path, acting on the supported cylinder. -/
@[expose] def liftedOperatorPath (A : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ V →L[ℝ] V)) :
    C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS) :=
  operatorPath (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS) T
    (fieldPathLift period A)

omit [CompleteSpace V] in
/-- Pointwise operator lifting does not enlarge the uniform coefficient norm. -/
private theorem liftedOperatorPath_norm (A : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ V →L[ℝ] V)) :
    ‖liftedOperatorPath period S hS T A‖ ≤ ‖A‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  exact (operator_norm_le (liftMeasure period) (spatialSet period S)
    (spatialSet_measurable period S hS)
    (fieldLift period (A t)) ‖A t‖ (norm_nonneg _)
    (fun x _ ↦ (A t).norm_coe_le_norm x.1)).trans (A.norm_coe_le_norm t)

/-- The linear map underlying coefficient-path lifting. -/
@[expose] def liftedOperatorPathLinear : C(Icc (0 : ℝ) T,ℝ^3 →ᵇ V →L[ℝ] V) →ₗ[ℝ]
    C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS) where
  toFun := liftedOperatorPath period S hS T
  map_add' A D := by rfl
  map_smul' r A := by rfl

/-- Lifting spatial coefficient paths to cylinder operators is a linear contraction. -/
@[expose] def liftedOperatorPathMap : C(Icc (0 : ℝ) T,ℝ^3 →ᵇ V →L[ℝ] V) →L[ℝ]
    C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS) :=
  (liftedOperatorPathLinear period S hS T).mkContinuous 1 (fun A ↦ by
    change ‖liftedOperatorPath period S hS T A‖ ≤ 1*‖A‖
    exact (liftedOperatorPath_norm period S hS T A).trans_eq (one_mul ‖A‖).symm)

omit [CompleteSpace V] in
/-- The continuous lifting map applied to a path is the lifted operator path. -/
@[simp] theorem liftedOperatorPathMap_apply (A : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ V →L[ℝ] V)) :
    liftedOperatorPathMap (V := V) period S hS T A = liftedOperatorPath period S hS T A := by rfl

omit [CompleteSpace V] in
/-- The L² lifting loses no coefficient amplitude. -/
theorem liftedOperatorPathMap_norm : ‖liftedOperatorPathMap (V := V) period S hS T‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖liftedOperatorPath period S hS T A‖ ≤ 1*‖A‖
  exact (liftedOperatorPath_norm period S hS T A).trans_eq (one_mul ‖A‖).symm

variable (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ V →L[ℝ] V))

/-- The cylinder evolution constructed from the spatial fundamental fields. -/
@[expose] def constructedEvolution : Evolution T hT (liftedOperatorPath (V := V) period S hS T B) :=
  liftEvolution (V := V) (liftMeasure period) (spatialSet period S)
    (spatialSet_measurable period S hS) T hT
    (fieldPathLift period B)
    (fieldPathLift period (fundamentalPath T hT B).forward)
    (fieldPathLift period (fundamentalPath T hT B).backward)
    (fun t x _ ↦ congrArg (fun A : ℝ^3 →ᵇ V →L[ℝ] V ↦ A x.1)
      ((fundamentalPath T hT B).forward_backward t))
    (fun t x _ ↦ congrArg (fun A : ℝ^3 →ᵇ V →L[ℝ] V ↦ A x.1)
      ((fundamentalPath T hT B).backward_forward t))
    (fun t ht x ↦ fundamental_pointwise_derivative T hT B t ht x.1)

/-- The cylinder propagator retains the exact relative H3 profile on spatial support. -/
theorem constructedEvolution_propagator_norm
    (g : Icc (0 : ℝ) T → ℝ) (hg : ∀ t, 0 < g t) (C : ℝ) (hC : 0 ≤ C)
    (hprop : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x ∈ S,
      ‖((fundamentalPath T hT B).forward t x).comp ((fundamentalPath T hT B).backward s x)‖ ≤
        C*g t/g s)
    (t s : Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖(constructedEvolution period S hS T hT B).propagator t s‖ ≤ C*g t/g s := by
  change ‖(operator (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
      (fieldLift period ((fundamentalPath T hT B).forward t))).comp
    (operator (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
      (fieldLift period ((fundamentalPath T hT B).backward s)))‖ ≤ _
  rw [← operator_mul]
  exact operator_norm_le (liftMeasure period) (spatialSet period S)
    (spatialSet_measurable period S hS)
    _ (C*g t/g s) (div_nonneg (mul_nonneg hC (hg t).le) (hg s).le)
    (fun x hx ↦ hprop t s hst x.1 hx)

end Euler.LpCylinderCoefficients
