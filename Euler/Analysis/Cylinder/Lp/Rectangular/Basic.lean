/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Paths
public import Euler.Analysis.Lp.OperatorField.Path
public import Euler.Analysis.Continuous.Path.Calculus
public import Euler.Mean.Coefficients.Path

/-!
# Rectangular coefficient fields on the cylinder

Spatial fields of operators `E → F` act on cylinder L² and on its closed spatial-support subspaces.
All coefficient and continuous-path lifting maps are contractions. Mixed translation intertwines
these multipliers as an identity of L² classes, so projected forcing and the physical frame use the
same external-word calculus as the forward solution.

## Main definitions

* `fullOperatorMap`: multiplication on cylinder L² by an angle-independent operator field
* `fullPathMap`: the same contraction uniformly along a compact time set
* `fullMultiplierMap`: the coefficient-to-multiplication map on continuous cylinder paths
* `supportedOperatorMap`: restriction to the closed spatial-support subspaces
* `supportedPathMap`: the supported operator path of a coefficient path
* `supportedMultiplierMap`: the coefficient-to-multiplication map on continuous supported paths

## Main results

* `fullOperatorMap_norm`: the multiplication map is a contraction
* `fullPathMap_norm`: the operator path map is a contraction
* `fullMultiplierMap_norm`: the path multiplier map is a contraction
* `fullOperator_translation`: mixed translation intertwines the rectangular L² multipliers
* `fullMultiplier_translation`: the exact mixed-translation identity holds in the uniform
  continuous-path space
* `include_supportedMultiplier`: inclusion identifies the supported product with the full-cylinder
  product

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderRectangular

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.MeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftDomain period →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftDomain period →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 period E) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 period E) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 period F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 period F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 period E →L[ℝ] CylinderL2 period F) :=
  inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 period E →L[ℝ] CylinderL2 period F) :=
  inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,CylinderL2 period E) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,CylinderL2 period E) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,CylinderL2 period F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,CylinderL2 period F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,CylinderL2 period E →L[ℝ] CylinderL2 period F) :=
  inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,CylinderL2 period E →L[ℝ] CylinderL2 period F) :=
  inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance :
    NormedAddCommGroup (C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F)) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F)) :=
  inferInstance

/-- Multiplication on cylinder L² by an angle-independent operator field. -/
@[expose] def fullOperatorMap : (ℝ^3 →ᵇ E →L[ℝ] F) →L[ℝ]
    (CylinderL2 period E →L[ℝ] CylinderL2 period F) :=
  (Euler.LpOperatorField.fullMap (E := E) (F := F) (liftMeasure period)).comp (fieldLift period)

/-- The multiplication map is multiplication by the lifted field. -/
@[simp] theorem fullOperatorMap_apply (A : ℝ^3 →ᵇ E →L[ℝ] F) :
    fullOperatorMap period A =
      Euler.LpOperatorField.full (liftMeasure period) (fieldLift period A) := by rfl

/-- The multiplication map is a contraction. -/
theorem fullOperatorMap_norm :
    letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 period E) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 period E) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 period F) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 period F) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 period E →L[ℝ] CylinderL2 period F) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 period E →L[ℝ] CylinderL2 period F) := inferInstance
    ‖fullOperatorMap (E := E) (F := F) period‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul,fullOperatorMap_apply]
  exact (Euler.LpOperatorField.full_norm (liftMeasure period) (fieldLift period A)).trans
    ((fieldLift period).le_opNorm A |>.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (fieldLift_norm (W := E →L[ℝ] F) period)
          (norm_nonneg A)))

/-- The same contraction uniformly along a compact time set. -/
@[expose] def fullPathMap : C(K,ℝ^3 →ᵇ E →L[ℝ] F) →L[ℝ]
    C(K,CylinderL2 period E →L[ℝ] CylinderL2 period F) :=
  (fullOperatorMap (E := E) (F := F) period).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- Pointwise formula for the operator path map. -/
@[simp] theorem fullPathMap_apply (A : C(K, ℝ^3 →ᵇ E →L[ℝ] F)) (t : K) :
    fullPathMap period A t = fullOperatorMap period (A t) := by rfl

/-- The operator path map is a contraction. -/
theorem fullPathMap_norm :
    letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 period E) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 period E) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 period F) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 period F) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 period E →L[ℝ] CylinderL2 period F) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 period E →L[ℝ] CylinderL2 period F) := inferInstance
    letI : NormedAddCommGroup (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, CylinderL2 period E)) := inferInstance
    letI : NormedSpace ℝ (C(K, CylinderL2 period E)) := inferInstance
    letI : NormedAddCommGroup (C(K, CylinderL2 period F)) := inferInstance
    letI : NormedSpace ℝ (C(K, CylinderL2 period F)) := inferInstance
    letI : NormedAddCommGroup (C(K, CylinderL2 period E →L[ℝ] CylinderL2 period F)) := inferInstance
    letI : NormedSpace ℝ (C(K, CylinderL2 period E →L[ℝ] CylinderL2 period F)) := inferInstance
    ‖fullPathMap (K := K) (E := E) (F := F) period‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  exact ((fullOperatorMap (E := E) (F := F) period).le_opNorm (A t)).trans
    ((mul_le_mul_of_nonneg_right (fullOperatorMap_norm (E := E) (F := F) period)
      (norm_nonneg (A t))).trans
      (by simpa only [one_mul] using A.norm_coe_le_norm t))

/-- The coefficient-to-multiplication map on continuous cylinder paths. -/
@[expose] def fullMultiplierMap : C(K,ℝ^3 →ᵇ E →L[ℝ] F) →L[ℝ]
    (C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F)) :=
  (Euler.ContinuousPathCalculus.coefficientMap (K := K)
    (E := CylinderL2 period E) (F := CylinderL2 period F)).comp (fullPathMap period)

/-- Pointwise formula for the path multiplier. -/
@[simp] theorem fullMultiplierMap_apply (A : C(K, ℝ^3 →ᵇ E →L[ℝ] F))
    (u : C(K, CylinderL2 period E)) (t : K) :
    fullMultiplierMap period A u t = fullOperatorMap period (A t) (u t) := by rfl

/-- The path multiplier map is a contraction. -/
theorem fullMultiplierMap_norm :
    letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 period E) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 period E) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 period F) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 period F) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 period E →L[ℝ] CylinderL2 period F) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 period E →L[ℝ] CylinderL2 period F) := inferInstance
    letI : NormedAddCommGroup (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, CylinderL2 period E)) := inferInstance
    letI : NormedSpace ℝ (C(K, CylinderL2 period E)) := inferInstance
    letI : NormedAddCommGroup (C(K, CylinderL2 period F)) := inferInstance
    letI : NormedSpace ℝ (C(K, CylinderL2 period F)) := inferInstance
    letI : NormedAddCommGroup (C(K, CylinderL2 period E →L[ℝ] CylinderL2 period F)) := inferInstance
    letI : NormedSpace ℝ (C(K, CylinderL2 period E →L[ℝ] CylinderL2 period F)) := inferInstance
    ‖fullMultiplierMap (K := K) (E := E) (F := F) period‖ ≤ 1 := by
  calc
    _ ≤ ‖Euler.ContinuousPathCalculus.coefficientMap (K := K)
        (E := CylinderL2 period E) (F := CylinderL2 period F)‖ *
        ‖fullPathMap (K := K) (E := E) (F := F) period‖ :=
      ContinuousLinearMap.opNorm_comp_le
        (Euler.ContinuousPathCalculus.coefficientMap (K := K)
          (E := CylinderL2 period E) (F := CylinderL2 period F))
        (fullPathMap (K := K) (E := E) (F := F) period)
    _ ≤ 1 * 1 := mul_le_mul
      (Euler.ContinuousPathCalculus.coefficientMap_norm (K := K)
        (E := CylinderL2 period E) (F := CylinderL2 period F))
      (fullPathMap_norm (K := K) (E := E) (F := F) period)
      (norm_nonneg (fullPathMap (K := K) (E := E) (F := F) period)) zero_le_one
    _ = 1 := one_mul 1

/-- Mixed translation intertwines the rectangular L² multipliers. -/
theorem fullOperator_translation (a : LiftTangent) (A : ℝ^3 →ᵇ E →L[ℝ] F)
    (u : CylinderL2 period E) :
    fullOperatorMap period (translated A a.1) (translate period a u) =
      translate period a (fullOperatorMap period A u) := by
  apply Lp.ext
  filter_upwards [Euler.LpOperatorField.full_ae (liftMeasure period)
      (fieldLift period (translated A a.1))
      (translate period a u),
    translate_ae period a u,
    translate_ae period a (fullOperatorMap period A u),
    (measurePreserving_translation period (coveringMap period a)).quasiMeasurePreserving.ae
      (Euler.LpOperatorField.full_ae (liftMeasure period) (fieldLift period A) u)]
    with x hl hu hr hA
  change (Euler.LpOperatorField.full (liftMeasure period) (fieldLift period (translated A a.1))
    (translate period a u)) x = (translate period a (fullOperatorMap period A u)) x
  rw [hl,hu,hr]
  exact hA.symm

/-- The exact mixed-translation identity holds in the uniform continuous-path space. -/
theorem fullMultiplier_translation (a : LiftTangent) (A : C(K, ℝ^3 →ᵇ E →L[ℝ] F))
    (u : C(K, CylinderL2 period E)) :
    fullMultiplierMap period (translateCoefficientPath A a.1) (pathTranslate period a u) =
      pathTranslate period a (fullMultiplierMap period A u) := by
  apply ContinuousMap.ext
  intro t
  exact fullOperator_translation period a (A t) (u t)

variable (S : Set ℝ^3) (hS : MeasurableSet S)

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (Supported period E S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported period E S hS) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (Supported period F S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported period F S hS) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance :
    NormedAddCommGroup (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported period E S hS →L[ℝ] Supported period F S hS) :=
  inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,Supported period E S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,Supported period E S hS) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,Supported period F S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,Supported period F S hS) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance :
    NormedAddCommGroup C(K,Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,Supported period E S hS →L[ℝ] Supported period F S hS) :=
  inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance :
    NormedAddCommGroup (C(K,Supported period E S hS) →L[ℝ] C(K,Supported period F S hS)) :=
  inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance :
    NormedSpace ℝ (C(K,Supported period E S hS) →L[ℝ] C(K,Supported period F S hS)) := inferInstance

/-- Restriction to the closed spatial-support subspaces. -/
@[expose] def supportedOperatorMap : (ℝ^3 →ᵇ E →L[ℝ] F) →L[ℝ]
    (Supported period E S hS →L[ℝ] Supported period F S hS) :=
  (Euler.LpOperatorField.supportedMap (E := E) (F := F)
    (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)).comp
        (fieldLift period)

/-- The supported multiplier followed by inclusion is the full multiplier. -/
@[simp] theorem supportedOperatorMap_coe (A : ℝ^3 →ᵇ E →L[ℝ] F) (u : Supported period E S hS) :
    (supportedOperatorMap period S hS A u : CylinderL2 period F) =
      fullOperatorMap period A (u : CylinderL2 period E) := by rfl

/-- The supported operator path of a coefficient path. -/
@[expose] def supportedPathMap :
    letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (Supported period E S hS) := inferInstance
    letI : NormedSpace ℝ (Supported period E S hS) := inferInstance
    letI : NormedAddCommGroup (Supported period F S hS) := inferInstance
    letI : NormedSpace ℝ (Supported period F S hS) := inferInstance
    letI : NormedAddCommGroup (Supported period E S hS →L[ℝ] Supported period F S hS) :=
      inferInstance
    letI : NormedSpace ℝ (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
    letI : NormedAddCommGroup (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, Supported period E S hS)) := inferInstance
    letI : NormedSpace ℝ (C(K, Supported period E S hS)) := inferInstance
    letI : NormedAddCommGroup (C(K, Supported period F S hS)) := inferInstance
    letI : NormedSpace ℝ (C(K, Supported period F S hS)) := inferInstance
    letI : NormedAddCommGroup (C(K, Supported period E S hS →L[ℝ] Supported period F S hS)) :=
      inferInstance
    letI : NormedSpace ℝ (C(K, Supported period E S hS →L[ℝ] Supported period F S hS)) :=
      inferInstance
    C(K,ℝ^3 →ᵇ E →L[ℝ] F) →L[ℝ]
    C(K,Supported period E S hS →L[ℝ] Supported period F S hS) := by
  letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup (Supported period E S hS) := inferInstance
  letI : NormedSpace ℝ (Supported period E S hS) := inferInstance
  letI : NormedAddCommGroup (Supported period F S hS) := inferInstance
  letI : NormedSpace ℝ (Supported period F S hS) := inferInstance
  letI : NormedAddCommGroup (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
  letI : NormedSpace ℝ (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
  letI : NormedAddCommGroup (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
  letI : NormedSpace ℝ (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
  letI : NormedAddCommGroup (C(K, Supported period E S hS)) := inferInstance
  letI : NormedSpace ℝ (C(K, Supported period E S hS)) := inferInstance
  letI : NormedAddCommGroup (C(K, Supported period F S hS)) := inferInstance
  letI : NormedSpace ℝ (C(K, Supported period F S hS)) := inferInstance
  letI : NormedAddCommGroup (C(K, Supported period E S hS →L[ℝ] Supported period F S hS)) :=
    inferInstance
  letI : NormedSpace ℝ (C(K, Supported period E S hS →L[ℝ] Supported period F S hS)) :=
    inferInstance
  exact (supportedOperatorMap (E := E) (F := F) period S hS).compLeftContinuous ℝ K

/-- The coefficient-to-multiplication map on continuous supported paths. -/
@[expose] def supportedMultiplierMap :
    letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (Supported period E S hS) := inferInstance
    letI : NormedSpace ℝ (Supported period E S hS) := inferInstance
    letI : NormedAddCommGroup (Supported period F S hS) := inferInstance
    letI : NormedSpace ℝ (Supported period F S hS) := inferInstance
    letI : NormedAddCommGroup (Supported period E S hS →L[ℝ] Supported period F S hS) :=
      inferInstance
    letI : NormedSpace ℝ (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
    letI : NormedAddCommGroup (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, Supported period E S hS)) := inferInstance
    letI : NormedSpace ℝ (C(K, Supported period E S hS)) := inferInstance
    letI : NormedAddCommGroup (C(K, Supported period F S hS)) := inferInstance
    letI : NormedSpace ℝ (C(K, Supported period F S hS)) := inferInstance
    letI : NormedAddCommGroup (C(K, Supported period E S hS →L[ℝ] Supported period F S hS)) :=
      inferInstance
    letI : NormedSpace ℝ (C(K, Supported period E S hS →L[ℝ] Supported period F S hS)) :=
      inferInstance
    C(K,ℝ^3 →ᵇ E →L[ℝ] F) →L[ℝ]
    (C(K,Supported period E S hS) →L[ℝ] C(K,Supported period F S hS)) := by
  letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup (Supported period E S hS) := inferInstance
  letI : NormedSpace ℝ (Supported period E S hS) := inferInstance
  letI : NormedAddCommGroup (Supported period F S hS) := inferInstance
  letI : NormedSpace ℝ (Supported period F S hS) := inferInstance
  letI : NormedAddCommGroup (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
  letI : NormedSpace ℝ (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
  letI : NormedAddCommGroup (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
  letI : NormedSpace ℝ (C(K, ℝ^3 →ᵇ E →L[ℝ] F)) := inferInstance
  letI : NormedAddCommGroup (C(K, Supported period E S hS)) := inferInstance
  letI : NormedSpace ℝ (C(K, Supported period E S hS)) := inferInstance
  letI : NormedAddCommGroup (C(K, Supported period F S hS)) := inferInstance
  letI : NormedSpace ℝ (C(K, Supported period F S hS)) := inferInstance
  letI : NormedAddCommGroup (C(K, Supported period E S hS →L[ℝ] Supported period F S hS)) :=
    inferInstance
  letI : NormedSpace ℝ (C(K, Supported period E S hS →L[ℝ] Supported period F S hS)) :=
    inferInstance
  exact (Euler.ContinuousPathCalculus.coefficientMap (K := K)
      (E := Supported period E S hS) (F := Supported period F S hS)).comp
          (supportedPathMap period S hS)

/-- Pointwise formula for the supported path multiplier. -/
@[simp] theorem supportedMultiplierMap_apply (A : C(K, ℝ^3 →ᵇ E →L[ℝ] F))
    (u : C(K, Supported period E S hS)) (t : K) :
    supportedMultiplierMap period S hS A u t = supportedOperatorMap period S hS (A t) (u t) := by
  rfl

/-- Inclusion identifies the supported product with the full-cylinder product. -/
theorem include_supportedMultiplier (A : C(K, ℝ^3 →ᵇ E →L[ℝ] F))
    (u : C(K, Supported period E S hS)) :
    includePath period S hS (supportedMultiplierMap period S hS A u) =
      fullMultiplierMap period A (includePath period S hS u) := by rfl

end Euler.LpCylinderRectangular
