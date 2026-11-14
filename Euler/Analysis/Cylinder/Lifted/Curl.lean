/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Analysis.Cylinder.Lifted.WeakDerivative

/-!
# Fields in the lifted gradient space are curl-free

For `D = κ ∇_y + m ∂_θ` on ℝ³ × T, each smooth compact scalar test `ψ` and each pair of indices
`i, j` give an antisymmetric test field `curlTest` with `⟪D φ, curlTest ψ⟫ = 0` for every test
gradient `D φ`, by integration by parts and symmetry of mixed derivatives. Continuity of the inner
product carries this pairing to the closed span `gradientSpace`, so every element of the lifted
gradient space has zero distributional curl (`gradientSpace_weak_curl_zero`).

## Main definitions

* `scalarEmbedding`: isometric inclusion of a scalar into the first Euclidean component
* `curlTest`: a compact antisymmetric derivative test field for one lifted curl component
* `curlTestLp`: the L² class of a compact curl test field

## Main results

* `fieldDerivative_linear`: a cylinder directional derivative commutes with a continuous linear map
  applied to the field
* `scalar_integration_by_parts`: scalar integration by parts on the cylinder in any constant
  covering direction
* `fieldDerivatives_commute`: two constant-direction derivatives of a field with smooth local lifts
  commute
* `liftedGradient_component`: component `i` of the lifted gradient is the derivative along
  `coordinateDirection κ m i`
* `test_gradient_curl_integral`: the L² pairing of a test gradient with a curl test vanishes, by
  integration by parts twice
* `curlTestLp_ae`: the L² class of a curl test agrees almost everywhere with the test field
* `generator_curl_pairing`: every generator of the gradient space is orthogonal to each curl test
* `gradient_curl_pairing`: every element of the closed gradient space is orthogonal to each curl
  test

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.LiftedCurl

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.TransportDerivatives Euler.LiftedWeakDerivative
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Isometric inclusion of a scalar into the first Euclidean component. -/
def scalarEmbedding : ℝ →L[ℝ] ℝ^3 :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 3) 1)

omit [Fact (0 < period)] in
/-- The scalar embedding preserves inner products. -/
private theorem scalarEmbedding_inner (r s : ℝ) :
    ⟪scalarEmbedding r, scalarEmbedding s⟫_ℝ = r * s := by
  simp [scalarEmbedding, inner_smul_left, inner_smul_right, mul_comm]

omit [Fact (0 < period)] in
/-- A cylinder directional derivative commutes with a continuous linear map applied to the field. -/
theorem fieldDerivative_linear {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    (f : LiftDomain period → V) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (a : LiftTangent) (x : LiftDomain period) :
    fieldDerivative period a (fun y ↦ L (f y)) x = L (fieldDerivative period a f x) := by
  have hd := L.hasFDerivAt.comp (0 : LiftTangent)
    (((hf x).differentiable (by simp)) 0).hasFDerivAt
  have he := congrArg (fun D : LiftTangent →L[ℝ] W ↦ D a) hd.fderiv
  exact he

omit [Fact (0 < period)] in
/-- Embedding a scalar field with smooth local lifts gives a vector field with smooth local lifts.
-/
private theorem contDiff_localFieldLift_scalarEmbedding (φ : LiftDomain period → ℝ)
    (hφ : ∀ x, ContDiff ℝ ∞ (localFieldLift period φ x)) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (fun y ↦ scalarEmbedding (φ y)) x) :=
  scalarEmbedding.contDiff.comp (hφ x)

omit [Fact (0 < period)] in
/-- Embedding a compactly supported scalar field keeps compact support. -/
private theorem hasCompactSupport_scalarEmbedding (φ : LiftDomain period → ℝ)
    (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ scalarEmbedding (φ x)) := by
  apply hφ.mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  rw [hx, map_zero]

/-- Scalar integration by parts on the cylinder in any constant covering direction. -/
theorem scalar_integration_by_parts (a : LiftTangent) (φ ψ : LiftDomain period → ℝ)
    (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    (hφ : ∀ x, ContDiff ℝ ∞ (localFieldLift period φ x))
    (hψ : ∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x)) :
    (∫ x, fieldDerivative period a φ x * ψ x ∂liftMeasure period) =
      -(∫ x, φ x * fieldDerivative period a ψ x ∂liftMeasure period) := by
  let F := fun x ↦ scalarEmbedding (φ x)
  let G := fun x ↦ scalarEmbedding (ψ x)
  let hFc := hasCompactSupport_scalarEmbedding period φ hφc
  let hGc := hasCompactSupport_scalarEmbedding period ψ hψc
  let hFs := contDiff_localFieldLift_scalarEmbedding period φ hφ
  let hGs := contDiff_localFieldLift_scalarEmbedding period ψ hψ
  have hi := strong_translation_derivative_weak period a
    (smoothFieldLp period F hFc hFs) (derivativeFieldLp period a F hFc hFs)
    (smoothFieldLp_translation_hasDerivAt period a F hFc hFs) G hGc hGs
  have hleft : (∫ x, ⟪(derivativeFieldLp period a F hFc hFs) x, G x⟫_ℝ
      ∂liftMeasure period) = ∫ x, fieldDerivative period a φ x * ψ x ∂liftMeasure period := by
    apply integral_congr_ae
    filter_upwards [derivativeFieldLp_ae period a F hFc hFs] with x hx
    rw [hx]
    change ⟪fieldDerivative period a (fun y ↦ scalarEmbedding (φ y)) x,
      scalarEmbedding (ψ x)⟫_ℝ = _
    rw [fieldDerivative_linear period scalarEmbedding φ hφ, scalarEmbedding_inner]
  have hright : (∫ x, ⟪(smoothFieldLp period F hFc hFs) x, fieldDerivative period a G x⟫_ℝ
      ∂liftMeasure period) = ∫ x, φ x * fieldDerivative period a ψ x ∂liftMeasure period := by
    apply integral_congr_ae
    filter_upwards [smoothFieldLp_ae period F hFc hFs] with x hx
    rw [hx]
    change ⟪scalarEmbedding (φ x),
      fieldDerivative period a (fun y ↦ scalarEmbedding (ψ y)) x⟫_ℝ = _
    rw [fieldDerivative_linear period scalarEmbedding ψ hψ, scalarEmbedding_inner]
  rw [hleft, hright] at hi
  exact hi

omit [Fact (0 < period)] in
/-- Two constant-direction derivatives of a field with smooth local lifts commute. -/
theorem fieldDerivatives_commute {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a b : LiftTangent) (f : LiftDomain period → W)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    fieldDerivative period a (fieldDerivative period b f) x =
      fieldDerivative period b (fieldDerivative period a f) x := by
  have h := directional_transport_commutator a (fun _ : LiftTangent ↦ b)
    (localFieldLift period f x) contDiff_const (hf x) 0
  change fderiv ℝ (localFieldLift period (fieldDerivative period b f) x) 0 a =
    fderiv ℝ (localFieldLift period (fieldDerivative period a f) x) 0 b
  rw [localFieldLift_fieldDerivative, localFieldLift_fieldDerivative]
  change fderiv ℝ (directionalDerivative b (localFieldLift period f x)) 0 a =
    fderiv ℝ (directionalDerivative a (localFieldLift period f x)) 0 b +
      fderiv ℝ (localFieldLift period f x) 0 (fderiv ℝ (fun _ : LiftTangent ↦ b) 0 a) at h
  have hc : fderiv ℝ (fun _ : LiftTangent ↦ b) 0 = 0 := by simp
  rw [hc, zero_apply, map_zero, add_zero] at h
  exact h

/-- A compact antisymmetric derivative test field for one lifted curl component. -/
@[expose] def curlTest (κ : ℝ) (m : ℝ^3) (i j : Fin 3) (ψ : LiftDomain period → ℝ)
    (x : LiftDomain period) : ℝ^3 :=
  fieldDerivative period (coordinateDirection κ m j) ψ x • EuclideanSpace.single i 1 -
    fieldDerivative period (coordinateDirection κ m i) ψ x • EuclideanSpace.single j 1

omit [Fact (0 < period)] in
/-- The curl test field has smooth local lifts. -/
theorem curlTest_smooth (κ : ℝ) (m : ℝ^3) (i j : Fin 3) (ψ : LiftDomain period → ℝ)
    (hψ : ∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x)) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (curlTest period κ m i j ψ) x) := by
  exact ((fieldDerivative_smooth period _ ψ hψ x).smul contDiff_const).sub
    ((fieldDerivative_smooth period _ ψ hψ x).smul contDiff_const)

omit [Fact (0 < period)] in
/-- The curl test field has compact support. -/
theorem curlTest_compact (κ : ℝ) (m : ℝ^3) (i j : Fin 3) (ψ : LiftDomain period → ℝ)
    (hψ : HasCompactSupport ψ) : HasCompactSupport (curlTest period κ m i j ψ) := by
  apply HasCompactSupport.intro hψ
  intro x hx
  have hd : ∀ a, fieldDerivative period a ψ x = 0 := by
    intro a
    change fieldFDeriv period ψ x a = 0
    rw [fieldFDeriv_zero_outside period ψ x hx]
    rfl
  simp [curlTest, hd]

omit [Fact (0 < period)] in
/-- The inner product with a curl test field, written through the two directional derivatives. -/
private theorem vector_curlTest_inner (κ : ℝ) (m : ℝ^3) (i j : Fin 3)
    (ψ : LiftDomain period → ℝ) (x : LiftDomain period) (v : ℝ^3) :
    ⟪v, curlTest period κ m i j ψ x⟫_ℝ =
      v i * fieldDerivative period (coordinateDirection κ m j) ψ x -
        v j * fieldDerivative period (coordinateDirection κ m i) ψ x := by
  simp [curlTest, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]

omit [Fact (0 < period)] in
/-- Component `i` of the lifted gradient is the derivative along `coordinateDirection κ m i`. -/
theorem liftedGradient_component (κ : ℝ) (m : ℝ^3) (φ : LiftDomain period → ℝ)
    (x : LiftDomain period) (i : Fin 3) :
    liftedGradient period κ m φ x i = fieldDerivative period (coordinateDirection κ m i) φ x := by
  rw [liftedGradient_eq_vectorOfLinear]
  rfl

/-- A product of two directional derivatives of compact smooth scalars is integrable. -/
private theorem scalar_derivative_product_integrable (a b : LiftTangent)
    (φ ψ : LiftDomain period → ℝ) (hφc : HasCompactSupport φ)
    (hφ : ∀ x, ContDiff ℝ ∞ (localFieldLift period φ x))
    (hψ : ∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x)) :
    Integrable (fun x ↦ fieldDerivative period a φ x * fieldDerivative period b ψ x)
      (liftMeasure period) := by
  have hc := (smoothField_continuous period _ (fieldDerivative_smooth period a φ hφ)).mul
    (smoothField_continuous period _ (fieldDerivative_smooth period b ψ hψ))
  exact hc.integrable_of_hasCompactSupport (fieldDerivative_compact period a φ hφc).mul_right

/-- The L² pairing of a test gradient with a curl test vanishes, by integration by parts twice. -/
private theorem test_gradient_curl_integral (κ : ℝ) (m : ℝ^3) (i j : Fin 3)
    (φ ψ : LiftDomain period → ℝ) (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    (hφ : ∀ x, ContDiff ℝ ∞ (localFieldLift period φ x))
    (hψ : ∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x)) :
    ∫ x, ⟪liftedGradient period κ m φ x, curlTest period κ m i j ψ x⟫_ℝ
      ∂liftMeasure period = 0 := by
  simp only [vector_curlTest_inner, liftedGradient_component]
  rw [integral_sub (scalar_derivative_product_integrable period _ _ φ ψ hφc hφ hψ)
    (scalar_derivative_product_integrable period _ _ φ ψ hφc hφ hψ)]
  have hi := scalar_integration_by_parts period (coordinateDirection κ m i) φ
    (fieldDerivative period (coordinateDirection κ m j) ψ) hφc
    (fieldDerivative_compact period _ ψ hψc) hφ (fieldDerivative_smooth period _ ψ hψ)
  have hj := scalar_integration_by_parts period (coordinateDirection κ m j) φ
    (fieldDerivative period (coordinateDirection κ m i) ψ) hφc
    (fieldDerivative_compact period _ ψ hψc) hφ (fieldDerivative_smooth period _ ψ hψ)
  rw [hi, hj]
  have heq : (fun x ↦ φ x * fieldDerivative period (coordinateDirection κ m i)
      (fieldDerivative period (coordinateDirection κ m j) ψ) x) =
      fun x ↦ φ x * fieldDerivative period (coordinateDirection κ m j)
        (fieldDerivative period (coordinateDirection κ m i) ψ) x := by
    funext x
    rw [fieldDerivatives_commute period _ _ ψ hψ]
  rw [heq, sub_self]

/-- The L² class of a compact curl test field. -/
@[expose] def curlTestLp (κ : ℝ) (m : ℝ^3) (i j : Fin 3) (ψ : LiftDomain period → ℝ)
    (hψc : HasCompactSupport ψ) (hψ : ∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x)) :
    LiftL2 period := smoothFieldLp period (curlTest period κ m i j ψ)
      (curlTest_compact period κ m i j ψ hψc) (curlTest_smooth period κ m i j ψ hψ)

/-- The L² class of a curl test agrees almost everywhere with the test field. -/
theorem curlTestLp_ae (κ : ℝ) (m : ℝ^3) (i j : Fin 3) (ψ : LiftDomain period → ℝ)
    (hψc : HasCompactSupport ψ) (hψ : ∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x)) :
    curlTestLp period κ m i j ψ hψc hψ =ᵐ[liftMeasure period] curlTest period κ m i j ψ :=
  smoothFieldLp_ae period (curlTest period κ m i j ψ)
    (curlTest_compact period κ m i j ψ hψc) (curlTest_smooth period κ m i j ψ hψ)

/-- Every generator of the gradient space is orthogonal to each curl test. -/
private theorem generator_curl_pairing (κ : ℝ) (m : ℝ^3) (i j : Fin 3)
    (ψ : LiftDomain period → ℝ) (hψc : HasCompactSupport ψ)
    (hψ : ∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x))
    {g : LiftL2 period} (hg : g ∈ testGradientGenerators period κ m) :
    ⟪g, curlTestLp period κ m i j ψ hψc hψ⟫_ℝ = 0 := by
  obtain ⟨φ, hφ, hgφ⟩ := hg
  rw [L2.inner_def]
  rw [← test_gradient_curl_integral period κ m i j φ ψ hφ.1 hψc hφ.2 hψ]
  apply integral_congr_ae
  filter_upwards [hgφ, curlTestLp_ae period κ m i j ψ hψc hψ] with x hx hy
  rw [hx, hy]

/-- Every element of the closed gradient space is orthogonal to each curl test. -/
theorem gradient_curl_pairing (κ : ℝ) (m : ℝ^3) (i j : Fin 3)
    (ψ : LiftDomain period → ℝ) (hψc : HasCompactSupport ψ)
    (hψ : ∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x))
    {p : LiftL2 period} (hp : p ∈ gradientSpace period κ m) :
    ⟪p, curlTestLp period κ m i j ψ hψc hψ⟫_ℝ = 0 := by
  let L := innerSL ℝ (curlTestLp period κ m i j ψ hψc hψ)
  have hspan : Submodule.span ℝ (testGradientGenerators period κ m) ≤ L.ker := by
    apply Submodule.span_le.mpr
    intro g hg
    change ⟪curlTestLp period κ m i j ψ hψc hψ, g⟫_ℝ = 0
    rw [real_inner_comm]
    exact generator_curl_pairing period κ m i j ψ hψc hψ hg
  have hclosed : IsClosed (L.ker : Set (LiftL2 period)) := L.isClosed_ker
  have hclosure : gradientSpace period κ m ≤ L.ker :=
    Submodule.topologicalClosure_minimal _ hspan hclosed
  have h := hclosure hp
  change ⟪curlTestLp period κ m i j ψ hψc hψ, p⟫_ℝ = 0 at h
  rwa [real_inner_comm] at h

/-- Every field in the closed lifted gradient space has zero distributional lifted curl. -/
theorem gradientSpace_weak_curl_zero (κ : ℝ) (m : ℝ^3)
    {p : LiftL2 period} (hp : p ∈ gradientSpace period κ m)
    (i j : Fin 3) (ψ : LiftDomain period → ℝ) (hψc : HasCompactSupport ψ)
    (hψ : ∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x)) :
    ∫ x, ((p x) i * fieldDerivative period (coordinateDirection κ m j) ψ x -
      (p x) j * fieldDerivative period (coordinateDirection κ m i) ψ x)
      ∂liftMeasure period = 0 := by
  have h := gradient_curl_pairing period κ m i j ψ hψc hψ hp
  rw [L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [curlTestLp_ae period κ m i j ψ hψc hψ] with x hx
  rw [hx, vector_curlTest_inner]

end Euler.LiftedCurl

end

end
