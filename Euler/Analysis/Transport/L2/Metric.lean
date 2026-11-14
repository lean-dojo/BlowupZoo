/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.InnerProductSpace.Calculus

public import Euler.Analysis.Cylinder.Lifted.GradientSpace

/-!
# Metric transport on the lifted cylinder

Local lifts of cylinder fields to covering coordinates, the transport direction
`(κ v, ⟪m, v⟫)` of a lifted velocity, and the metric energy density `½ ⟪K e, e⟫`. For
symmetric `K` the derivative of the energy density is `⟪K e, ∂ᵥ e⟫ + ½ ⟪(∂ᵥ K) e, e⟫`,
which is the identity behind the transport integration by parts.

## Main definitions

* `Euler.MetricTransport.localFieldLift`: a field in covering coordinates around a point.
* `Euler.MetricTransport.transportDirection`: the tangent vector `(κ v, ⟪m, v⟫)`.
* `Euler.MetricTransport.vectorOfLinear`: the vector representing a scalar differential.
* `Euler.MetricTransport.metricEnergy`: the density `½ ⟪K e, e⟫`.

## Main results

* `Euler.MetricTransport.liftedGradient_eq_vectorOfLinear`: the lifted gradient represents the
  local derivative.
* `Euler.MetricTransport.metricEnergy_fderiv`: the derivative of the energy density.
* `Euler.MetricTransport.transportDirection_norm_le`: `‖(κ v, ⟪m, v⟫)‖ ≤ (|κ| + ‖m‖) ‖v‖`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
-/

public section

noncomputable section

namespace Euler.MetricTransport

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A field pulled back to real covering coordinates centered at a cylinder point. -/
@[expose] def localFieldLift {W : Type*} (f : LiftDomain period → W) (x : LiftDomain period) :
    LiftTangent → W := fun h ↦ f (x.1 + h.1, x.2 + (h.2 : AddCircle period))

section Fields

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [Fact (0 < period)] [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The local lift at a covering point is the lift at the origin, translated. -/
theorem localFieldLift_cover (f : LiftDomain period → W) (z : LiftTangent) :
    localFieldLift period f (coveringMap period z) =
      fun h ↦ localFieldLift period f 0 (z + h) := by
  funext h
  simp [localFieldLift, coveringMap]

omit [Fact (0 < period)] in
/-- The derivative of the lift at a covering point is the derivative of the lift at the
origin, evaluated there. -/
theorem fderiv_localFieldLift_cover (f : LiftDomain period → W) (z : LiftTangent) :
    fderiv ℝ (localFieldLift period f (coveringMap period z)) 0 =
      fderiv ℝ (localFieldLift period f 0) z := by
  rw [localFieldLift_cover, fderiv_comp_add_left, add_zero]

omit [Fact (0 < period)] in
/-- A locally smooth cylinder field is continuous. -/
theorem smoothField_continuous (f : LiftDomain period → W)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) : Continuous f := by
  apply (coveringMap_isOpenQuotient period).isQuotientMap.continuous_iff.mpr
  have heq : f ∘ coveringMap period = localFieldLift period f 0 := by
    funext z
    simp [localFieldLift, coveringMap]
  rw [heq]
  exact (hf 0).continuous

omit [Fact (0 < period)] in
/-- The local derivative of a locally smooth cylinder field is continuous. -/
theorem localFDeriv_continuous (f : LiftDomain period → W)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    Continuous (fun x ↦ fderiv ℝ (localFieldLift period f x) 0) := by
  apply (coveringMap_isOpenQuotient period).isQuotientMap.continuous_iff.mpr
  have heq : (fun x ↦ fderiv ℝ (localFieldLift period f x) 0) ∘ coveringMap period =
      fderiv ℝ (localFieldLift period f 0) := by
    funext z
    exact fderiv_localFieldLift_cover period f z
  rw [heq]
  exact (hf 0).continuous_fderiv (by simp)

end Fields

/-- The covering-space direction corresponding to one lifted gradient component. -/
@[expose] def coordinateDirection (κ : ℝ) (m : ℝ^3) (i : Fin 3) : LiftTangent :=
  (κ • EuclideanSpace.single i 1, m i)

/-- The four-dimensional transport vector `(κ v, ⟪m, v⟫)` of a lifted velocity `v`. -/
@[expose] def transportDirection (κ : ℝ) (m v : ℝ^3) : LiftTangent :=
  (κ • v, ⟪m, v⟫_ℝ)

/-- The vector of a scalar differential evaluated on the lifted coordinate directions. -/
@[expose] def vectorOfLinear (κ : ℝ) (m : ℝ^3) (L : LiftTangent →L[ℝ] ℝ) : ℝ^3 :=
  WithLp.toLp 2 fun i ↦ L (coordinateDirection κ m i)

/-- The transport direction of `v` is the combination of the coordinate directions with the
components of `v`. -/
theorem coordinateDirections_sum (κ : ℝ) (m v : ℝ^3) :
    ∑ i : Fin 3, v i • coordinateDirection κ m i = transportDirection κ m v := by
  have hrepr : ∑ i : Fin 3, v i • EuclideanSpace.single i 1 = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  apply Prod.ext
  · change (∑ i : Fin 3, v i • coordinateDirection κ m i).1 = κ • v
    calc
      (∑ i : Fin 3, v i • coordinateDirection κ m i).1 =
          ∑ i : Fin 3, v i • (κ • EuclideanSpace.single i 1) := by rfl
      _ = κ • ∑ i : Fin 3, v i • EuclideanSpace.single i 1 := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact smul_comm _ _ _
      _ = κ • v := by rw [hrepr]
  · change (∑ i : Fin 3, v i • coordinateDirection κ m i).2 = ⟪m, v⟫_ℝ
    simp [Prod.snd_sum, coordinateDirection, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm]

/-- The vector representing a linear functional pairs with `v` as the functional does with
the transport direction of `v`. -/
theorem vectorOfLinear_inner (κ : ℝ) (m v : ℝ^3) (L : LiftTangent →L[ℝ] ℝ) :
    ⟪vectorOfLinear κ m L, v⟫_ℝ = L (transportDirection κ m v) := by
  rw [← coordinateDirections_sum κ m v, map_sum]
  simp [vectorOfLinear, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    map_smul, smul_eq_mul]

omit [Fact (0 < period)] in
/-- The lifted gradient is the vector representing the local derivative. -/
theorem liftedGradient_eq_vectorOfLinear (κ : ℝ) (m : ℝ^3)
    (φ : LiftDomain period → ℝ) (x : LiftDomain period) :
    liftedGradient period κ m φ x =
      vectorOfLinear κ m (fderiv ℝ (localLift period φ x) 0) := by
  apply PiLp.ext
  intro i
  have hd : coordinateDirection κ m i =
      κ • (EuclideanSpace.single i 1, (0 : ℝ)) + m i • ((0 : ℝ^3), (1 : ℝ)) := by
    ext <;> simp [coordinateDirection]
  change κ * (fderiv ℝ (localLift period φ x) 0) (EuclideanSpace.single i 1, 0) +
      m i * (fderiv ℝ (localLift period φ x) 0) (0, 1) =
    (fderiv ℝ (localLift period φ x) 0) (coordinateDirection κ m i)
  rw [hd, map_add, map_smul, map_smul]
  rfl

/-- The pointwise quadratic metric energy of a vector field. -/
@[expose] def metricEnergy (K : LiftDomain period → ℝ^3 →L[ℝ] ℝ^3)
    (e : LiftDomain period → ℝ^3) (x : LiftDomain period) : ℝ :=
  (1 / 2 : ℝ) * ⟪K x (e x), e x⟫_ℝ

omit [Fact (0 < period)] in
/-- The metric energy density of smooth data is locally smooth. -/
theorem metricEnergy_smooth (K : LiftDomain period → ℝ^3 →L[ℝ] ℝ^3)
    (e : LiftDomain period → ℝ^3)
    (hK : ∀ x, ContDiff ℝ ∞ (localFieldLift period K x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x)) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localLift period (metricEnergy period K e) x) := by
  exact contDiff_const.mul (((hK x).clm_apply (he x)).inner ℝ (he x))

omit [Fact (0 < period)] in
/-- Derivative of the metric energy density `½⟨Ke, e⟩` for symmetric `K`. -/
theorem metricEnergy_fderiv (K : LiftDomain period → ℝ^3 →L[ℝ] ℝ^3)
    (e : LiftDomain period → ℝ^3)
    (hK : ∀ x, ContDiff ℝ ∞ (localFieldLift period K x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hsym : ∀ x v w, ⟪K x v, w⟫_ℝ = ⟪v, K x w⟫_ℝ)
    (x : LiftDomain period) (v : LiftTangent) :
    fderiv ℝ (localLift period (metricEnergy period K e) x) 0 v =
      ⟪K x (e x), fderiv ℝ (localFieldLift period e x) 0 v⟫_ℝ +
        (1 / 2 : ℝ) *
          ⟪(fderiv ℝ (localFieldLift period K x) 0 v) (e x), e x⟫_ℝ := by
  have hdK := ((hK x).differentiable (by simp)).differentiableAt.hasFDerivAt (x := 0)
  have hde := ((he x).differentiable (by simp)).differentiableAt.hasFDerivAt (x := 0)
  have hd := (((hdK.clm_apply hde).inner ℝ hde).const_mul (1 / 2 : ℝ)).fderiv
  have heq := congrArg (fun L : LiftTangent →L[ℝ] ℝ ↦ L v) hd
  dsimp [localFieldLift] at heq
  change fderiv ℝ (localLift period (metricEnergy period K e) x) 0 v = _ at heq
  rw [heq]
  simp only [smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.flip_apply, add_zero, inner_add_left]
  have hs : ⟪K x (fderiv ℝ (localFieldLift period e x) 0 v), e x⟫_ℝ =
      ⟪K x (e x), fderiv ℝ (localFieldLift period e x) 0 v⟫_ℝ := by
    rw [hsym]
    exact real_inner_comm _ _
  rw [hs]
  ring

/-- The transport direction grows at most by the factor `|κ| + ‖m‖`. -/
theorem transportDirection_norm_le (κ : ℝ) (m v : ℝ^3) :
    ‖transportDirection κ m v‖ ≤ (|κ| + ‖m‖) * ‖v‖ := by
  rw [transportDirection, Prod.norm_mk, norm_smul, Real.norm_eq_abs]
  apply max_le
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg m))
      (norm_nonneg v)
  · exact (norm_inner_le_norm m v).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg κ)) (norm_nonneg v))

end Euler.MetricTransport

end
