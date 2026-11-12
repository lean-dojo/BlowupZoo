/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Integral.Prod

public import Euler.Analysis.Cylinder.Lp.Translation.Basic
import PDE.Analysis.MeasureTheory.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# The constant-angle embedding of spatial L² into cylinder L²

A spatial field `u ∈ L²(ℝ³; V)` (`EulerLpTranslation.L2Space V`) extends to the cylinder by
`z ↦ u z.1`. The extension is linear, multiplies inner products by the circle length `P`, and so has
norm `√P`.

## Main definitions

* `lift`: the constant-angle extension as a cylinder L² class
* `embeddingLinear`: the extension as a linear map
* `embedding`: the extension as a continuous linear map

## Main results

* `lifted_memLp`: the constant-angle extension of a spatial L² field is square integrable
* `lift_ae`: the extension agrees almost everywhere with `z ↦ u z.1`
* `lift_add`: the extension is additive
* `lift_smul`: the extension is homogeneous
* `lift_norm_sq`: the angle factor in the true product-space L² norm is exactly the period
* `embedding_norm`: the embedding has operator norm at most `√P`
* `embedding_inner`: the embedding multiplies inner products by `P`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSpatialEmbedding

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
open EulerLpTranslation (L2Space)

variable (P : ℝ) [Fact (0 < P)]

section Embedding

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- The constant-angle extension of a spatial L² field is square integrable. -/
theorem lifted_memLp (u : L2Space V) :
    MemLp (fun z : LiftDomain P ↦ u z.1) 2 (liftMeasure P) :=
  (Lp.memLp u).comp_fst (volume : Measure (AddCircle P))

/-- The constant-angle extension as a cylinder L² class. -/
@[expose] def lift (u : L2Space V) : CylinderL2 P V :=
  (lifted_memLp P u).toLp (fun z : LiftDomain P ↦ u z.1)

omit [NormedSpace ℝ V] in
/-- The extension agrees almost everywhere with `z ↦ u z.1`. -/
theorem lift_ae (u : L2Space V) :
    (lift P u : LiftDomain P → V) =ᵐ[liftMeasure P] (fun z ↦ u z.1) :=
  (lifted_memLp P u).coeFn_toLp

omit [NormedSpace ℝ V] in
/-- The extension is additive. -/
theorem lift_add (u v : L2Space V) : lift P (u+v) = lift P u+lift P v := by
  apply Lp.ext
  filter_upwards [lift_ae P (u+v), lift_ae P u, lift_ae P v,
    Lp.coeFn_add (lift P u) (lift P v),
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ^3))
      (ν := (volume : Measure (AddCircle P)))).ae (Lp.coeFn_add u v)] with z huv hu hv ha hs
  change (lift P (u+v)) z = (lift P u+lift P v) z
  rw [huv, ha]
  change (u+v) z.1 = (lift P u) z+(lift P v) z
  rw [hu,hv]
  exact hs

/-- The extension is homogeneous. -/
theorem lift_smul (r : ℝ) (u : L2Space V) : lift P (r • u) = r • lift P u := by
  apply Lp.ext
  filter_upwards [lift_ae P (r • u), lift_ae P u, Lp.coeFn_smul r (lift P u),
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ^3))
      (ν := (volume : Measure (AddCircle P)))).ae (Lp.coeFn_smul r u)] with z hru hu ha hs
  change (lift P (r • u)) z = (r • lift P u) z
  rw [hru,ha]
  change (r • u) z.1 = r • (lift P u) z
  rw [hu]
  exact hs

omit [NormedSpace ℝ V] in
/-- The angle factor in the true product-space L² norm is exactly the period. -/
private theorem lift_norm_sq (u : L2Space V) : ‖lift P u‖^2 = P*‖u‖^2 := by
  have hP : 0 ≤ P := le_of_lt (Fact.out : 0 < P)
  calc
    _ = ∫ z, ‖(lift P u) z‖^2 ∂liftMeasure P := Lp.norm_sq_eq_integral_norm_sq (lift P u)
    _ = ∫ z : LiftDomain P, ‖u z.1‖^2 ∂liftMeasure P := by
      apply integral_congr_ae
      filter_upwards [lift_ae P u] with z hz
      rw [hz]
    _ = ∫ x : ℝ^3, ∫ θ : AddCircle P, ‖u x‖^2 := by
      exact integral_prod _ ((memLp_two_iff_integrable_sq_norm
        (lifted_memLp P u).aestronglyMeasurable).mp (lifted_memLp P u))
    _ = P*(∫ x : ℝ^3, ‖u x‖^2) := by
      simp only [integral_const, measureReal_def, AddCircle.measure_univ,
        ENNReal.toReal_ofReal hP, smul_eq_mul]
      exact integral_const_mul P (fun x : ℝ^3 ↦ ‖u x‖^2)
    _ = _ := congrArg (P * ·) (Lp.norm_sq_eq_integral_norm_sq u).symm

omit [NormedSpace ℝ V] in
/-- The extension has norm at most `√P ‖u‖`. -/
theorem lift_norm_le (u : L2Space V) : ‖lift P u‖ ≤ Real.sqrt P*‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg P) (norm_nonneg u))).mp
  rw [mul_pow, Real.sq_sqrt (le_of_lt (Fact.out : 0 < P))]
  exact le_of_eq (lift_norm_sq P u)

/-- The extension as a linear map. -/
@[expose] def embeddingLinear : L2Space V →ₗ[ℝ] CylinderL2 P V where
  toFun := lift P
  map_add' := lift_add P
  map_smul' := lift_smul P

/-- The extension as a continuous linear map. -/
@[expose] def embedding : L2Space V →L[ℝ] CylinderL2 P V :=
  (embeddingLinear P).mkContinuous (Real.sqrt P) (lift_norm_le P)

/-- The continuous embedding applied to `u` is the extension. -/
@[simp] theorem embedding_apply (u : L2Space V) : embedding P u = lift P u := by rfl

/-- The embedding has operator norm at most `√P`. -/
theorem embedding_norm : ‖embedding (V := V) P‖ ≤ Real.sqrt P :=
  opNorm_le_bound _ (Real.sqrt_nonneg P) (lift_norm_le P)

end Embedding

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The embedding multiplies inner products by `P`. -/
theorem embedding_inner (u v : L2Space V) :
    inner ℝ (embedding P u) (embedding P v) = P*inner ℝ u v := by
  have h := lift_norm_sq P (u+v)
  rw [lift_add, norm_add_sq_real, norm_add_sq_real, lift_norm_sq, lift_norm_sq] at h
  change inner ℝ (lift P u) (lift P v) = _
  nlinarith

end Inner
end Euler.CylinderSpatialEmbedding
