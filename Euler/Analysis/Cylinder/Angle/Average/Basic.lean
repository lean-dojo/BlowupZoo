/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Rectangular.Basic

/-!
# Angular averaging on the cylinder

The angular average of a field in `CylinderL2 P V` is the Bochner integral `P⁻¹ ∫₀ᴾ τ_(0,s) u ds` of
its angular translations. It is a contraction that commutes with every mixed translation, with every
operator that commutes with angular translations, and with angle-independent multipliers, and it
preserves the supported spaces. This is one of several angular means in the library:
`Euler.Analysis.Cylinder.Mean.Spatial`, `Euler.Analysis.Cylinder.Mean.Representative` and
`Euler.Analysis.Cylinder.Mean.Path` compute the same average for spatial fields, representatives
and paths.

## Main definitions

* `angleCurve`: the angular translation curve `s ↦ τ_(0,s) u`
* `averageIntegral`: the normalized integral `P⁻¹ ∫₀ᴾ τ_(0,s) u ds`
* `averageLinear`: the angular average as a linear map
* `average`: the angular average `P⁻¹ ∫₀ᴾ τ_(0,s) u ds`, as a contraction on cylinder L²
* `pathAverage`: the angular average acting pointwise on continuous paths
* `supportedAverage`: the angular average on a supported space

## Main results

* `angleCurve_continuous`: the angular translation curve is continuous
* `averageIntegral_norm`: the angular integral is a contraction
* `average_translation`: the average commutes with mixed translations
* `pathAverage_norm`: the path average is a contraction
* `pathAverage_translation`: the path average commutes with mixed path translations
* `average_intertwines`: every operator that commutes with angular translations commutes with the
  average
* `average_fullOperator`: spatial rectangular coefficients preserve angular means exactly
* `average_mem`: angular averaging preserves the spatial support subspace

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderAngleAverage

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.LpCylinderRectangular Euler.MeanCoefficients
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

section Average

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The angular translation curve `s ↦ τ_(0,s) u`. -/
@[expose] def angleCurve (u : CylinderL2 P V) (s : ℝ) : CylinderL2 P V :=
  translate P (0,s) u

omit [CompleteSpace V] in
/-- The angular translation curve is continuous. -/
theorem angleCurve_continuous (u : CylinderL2 P V) : Continuous (angleCurve P u) :=
  (translate_continuous P u).comp (continuous_const.prodMk continuous_id)

/-- The normalized integral `P⁻¹ ∫₀ᴾ τ_(0,s) u ds`. -/
@[expose] def averageIntegral (u : CylinderL2 P V) : CylinderL2 P V :=
  P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s)

omit [CompleteSpace V] in
/-- The angular integral is additive. -/
theorem averageIntegral_add (u v : CylinderL2 P V) :
    averageIntegral P (u+v) = averageIntegral P u+averageIntegral P v := by
  have he : angleCurve P (u+v) = angleCurve P u+angleCurve P v := by
    funext s
    exact map_add (translate P (0,s)) u v
  rw [averageIntegral, he]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add
    ((angleCurve_continuous P u).intervalIntegrable 0 P)
    ((angleCurve_continuous P v).intervalIntegrable 0 P), smul_add]
  rfl

omit [CompleteSpace V] in
/-- The angular integral is homogeneous. -/
theorem averageIntegral_smul (r : ℝ) (u : CylinderL2 P V) :
    averageIntegral P (r • u) = r • averageIntegral P u := by
  have he : angleCurve P (r • u) = r • angleCurve P u := by
    funext s
    exact map_smul (translate P (0,s)) r u
  rw [averageIntegral, he]
  simp only [Pi.smul_apply]
  rw [intervalIntegral.integral_smul, smul_comm P⁻¹ r]
  rfl

omit [CompleteSpace V] in
/-- The angular integral is a contraction. -/
private theorem averageIntegral_norm (u : CylinderL2 P V) : ‖averageIntegral P u‖ ≤ ‖u‖ := by
  have hP : 0 < P := Fact.out
  have hb : ‖∫ s in (0 : ℝ)..P, angleCurve P u s‖ ≤ ‖u‖*P := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := P) (f := angleCurve P u) (C := ‖u‖) (fun s _ ↦ by
        exact le_of_eq ((translate P (0,s)).norm_map u))
    simpa only [sub_zero, abs_of_pos hP] using h
  change ‖P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP)]
  calc
    _ ≤ P⁻¹*(‖u‖*P) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hP.le)
    _ = ‖u‖ := by field_simp

/-- The angular average as a linear map. -/
@[expose] def averageLinear : CylinderL2 P V →ₗ[ℝ] CylinderL2 P V where
  toFun := averageIntegral P
  map_add' := averageIntegral_add P
  map_smul' := averageIntegral_smul P

/-- The angular average `P⁻¹ ∫₀ᴾ τ_(0,s) u ds`, as a contraction on cylinder L². -/
@[expose] def average : CylinderL2 P V →L[ℝ] CylinderL2 P V :=
  (averageLinear P).mkContinuous 1 (fun u ↦ by
    change ‖averageIntegral P u‖ ≤ (1 : ℝ)*‖u‖
    simpa only [one_mul] using averageIntegral_norm P u)

omit [CompleteSpace V] in
/-- The average is the normalized angular integral. -/
@[simp] theorem average_apply (u : CylinderL2 P V) :
    average P u = averageIntegral P u := by rfl

/-- The average commutes with mixed translations. -/
private theorem average_translation (a : LiftTangent) (u : CylinderL2 P V) :
    average P (translate P a u) = translate P a (average P u) := by
  change P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P (translate P a u) s) =
    translate P a (P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s))
  rw [map_smul]
  change P⁻¹ • _ = P⁻¹ • (translate P a).toContinuousLinearMap _
  rw [← (translate P a).toContinuousLinearMap.intervalIntegral_comp_comm
    ((angleCurve_continuous P u).intervalIntegrable 0 P)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change translate P (0,s) (translate P a u) = translate P a (translate P (0,s) u)
  rw [translate_add, translate_add, add_comm (0,s) a]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The angular average acting pointwise on continuous paths. -/
@[expose] def pathAverage : C(K,CylinderL2 P V) →L[ℝ] C(K,CylinderL2 P V) :=
  (average P).compLeftContinuous ℝ K

omit [CompactSpace K] [CompleteSpace V] in
/-- Pointwise formula for the path average. -/
@[simp] theorem pathAverage_apply (u : C(K, CylinderL2 P V)) (t : K) :
    pathAverage P u t = average P (u t) := by rfl

omit [CompleteSpace V] in
/-- The path average is a contraction. -/
theorem pathAverage_norm : ‖pathAverage (K := K) (V := V) P‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  intro t
  exact (averageIntegral_norm P (u t)).trans (u.norm_coe_le_norm t)

omit [CompactSpace K] in
/-- The path average commutes with mixed path translations. -/
theorem pathAverage_translation (a : LiftTangent) (u : C(K, CylinderL2 P V)) :
    pathAverage P (pathTranslate P a u) = pathTranslate P a (pathAverage P u) := by
  apply ContinuousMap.ext
  intro t
  exact average_translation P a (u t)

end Average

section Intertwining

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Every operator that commutes with angular translations commutes with the average. -/
theorem average_intertwines (L : CylinderL2 P E →L[ℝ] CylinderL2 P F)
    (hL : ∀ s u, L (translate P (0, s) u) = translate P (0, s) (L u))
    (u : CylinderL2 P E) : average P (L u) = L (average P u) := by
  change P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P (L u) s) =
    L (P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s))
  rw [map_smul, ← L.intervalIntegral_comp_comm
    ((angleCurve_continuous P u).intervalIntegrable 0 P)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact (hL s u).symm

end Intertwining

section Coefficients

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Spatial rectangular coefficients preserve angular means exactly. -/
theorem average_fullOperator (A : ℝ^3 →ᵇ E →L[ℝ] F) (u : CylinderL2 P E) :
    average P (fullOperatorMap P A u) = fullOperatorMap P A (average P u) := by
  apply average_intertwines P
  intro s v
  simpa only [Prod.fst, translated_zero] using fullOperator_translation P (0,s) A v

end Coefficients

section Supported

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (S : Set ℝ^3) (hS : MeasurableSet S)

/-- Angular averaging preserves the spatial support subspace. -/
theorem average_mem (u : Supported P V S hS) :
    average P (u : CylinderL2 P V) ∈ Supported P V S hS := by
  have hs (s : ℝ) : translate P (0,s) (u : CylinderL2 P V) ∈ Supported P V S hS := by
    apply translate_mem P (0,s) S S hS hS _ u
    intro x hx
    change x+(0 : ℝ^3) ∈ S at hx
    simpa only [add_zero] using hx
  let f : ℝ → Supported P V S hS := fun s ↦ ⟨translate P (0,s) (u : CylinderL2 P V), hs s⟩
  have hf : Continuous f := Continuous.subtype_mk
    (angleCurve_continuous P (u : CylinderL2 P V)) _
  let v : Supported P V S hS := P⁻¹ • (∫ s in (0 : ℝ)..P, f s)
  have he : (v : CylinderL2 P V) = average P (u : CylinderL2 P V) := by
    change (Supported P V S hS).subtypeL (P⁻¹ • (∫ s in (0 : ℝ)..P, f s)) = _
    rw [map_smul, ← (Supported P V S hS).subtypeL.intervalIntegral_comp_comm
      (hf.intervalIntegrable 0 P)]
    rfl
  rw [← he]
  exact v.property

/-- The angular average on a supported space. -/
@[expose] def supportedAverage : Supported P V S hS →L[ℝ] Supported P V S hS :=
  ((average P).comp (Supported P V S hS).subtypeL).codRestrict
    (Supported P V S hS) (average_mem P S hS)

/-- The supported average is the full average after inclusion. -/
@[simp] theorem supportedAverage_coe (u : Supported P V S hS) :
    (supportedAverage P S hS u : CylinderL2 P V) = average P (u : CylinderL2 P V) := by rfl

end Supported

end Euler.CylinderAngleAverage
