/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PDE.Analysis.Scalar.ElementaryBounds

public import Euler.Mean.Solenoidal.GradientTestSpace
public import Core.Calculus.SpatialCurl
public import Euler.Mean.Localization.Cutoff.CurlBound
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The mean boundary operator

The mean inverse of §3.3 adds the boundary form `L⟨A z(0), b(0)⟩` with `A = curl χ N χ curl`
from (3.20), where `N = (-Δ)⁻¹`. The construction of `A` never inverts the Laplacian on L². For a
cutoff `χ`, the map `f ↦ curl(χ f)` on compactly supported vector tests is bounded by the
homogeneous norm `‖∇f‖₂`, so it extends to the completion `homogeneousSpace` as `cutoffCurl χ`.
Its Hilbert adjoint `weakPotential χ` plays the role of `N^{1/2} χ curl`, and the boundary
operator is `boundaryOperator χ = cutoffCurl χ ∘ weakPotential χ`.

The main facts are the pairing identity `⟨A z, w⟩ = ⟨N^{1/2} χ curl z, N^{1/2} χ curl w⟩`,
positivity `⟨A z, z⟩ = ‖weakPotential χ z‖² ≥ 0`, and that `A z` is solenoidal and supported in
`tsupport χ`.

## Main definitions

* `Cutoff`: a smooth compactly supported scalar cutoff.
* `cutoffBound`: the constant of the pairing estimate (3.22).
* `cutoffCurl`: the bounded extension of `f ↦ curl(χ f)` to `homogeneousSpace`.
* `weakPotential`: its adjoint, playing the role of `N^{1/2} χ curl`.
* `boundaryOperator`: the boundary operator `A = curl χ N χ curl` of (3.20).
* `supportedSpace`: the L² fields supported in `tsupport χ`.

## Main results

* `testCurl_bound`: the pairing estimate (3.22) on tests.
* `boundaryOperator_pairing`: `⟨A z, w⟩ = ⟨weakPotential χ z, weakPotential χ w⟩`.
* `boundaryOperator_energy`: `⟨A z, z⟩ = ‖weakPotential χ z‖²`.
* `boundaryOperator_solenoidal`: `A z` is solenoidal.
* `boundaryOperator_supported`: `A z` is supported in `tsupport χ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanBoundary

open PDE (partialDeriv)
open MeasureTheory InnerProductSpace EulerVectorCalculus EulerMeanSolenoidal EulerMeanCutoffCurl
  Euler.MeanGradientTest
open Core.SpatialCurl (curlLinear curlLinear_apply)
open scoped ContDiff ENNReal NNReal Gradient

/-- A cutoff: a smooth compactly supported scalar function on ℝ³. -/
structure Cutoff where
  /-- The cutoff as a function `ℝ³ → ℝ`. -/
  field : ℝ^3 → ℝ
  /-- The cutoff is `C^∞`. -/
  smooth : ContDiff ℝ ∞ field
  /-- The cutoff has compact support. -/
  compact : HasCompactSupport field

/-- At a point of differentiability, `curl f x` is `curlLinear` of the
Fréchet derivative. -/
theorem vectorCurl_eq_matrix (f : ℝ^3 → ℝ^3) (x : ℝ^3)
    (hf : DifferentiableAt ℝ f x) :
    vectorCurl f x = curlLinear (fderiv ℝ f x) := by
  ext i
  simp only [vectorCurl, curl_apply, partialDeriv, PDE.Analysis.fderiv_coordinate hf,
    curlLinear_apply]

/-- Curl is additive on differentiable fields. -/
theorem vectorCurl_add (f g : ℝ^3 → ℝ^3)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    vectorCurl (f+g) = vectorCurl f + vectorCurl g := by
  funext x
  rw [vectorCurl_eq_matrix _ x ((hf x).add (hg x)), fderiv_add (hf x) (hg x), map_add,
    ← vectorCurl_eq_matrix f x (hf x), ← vectorCurl_eq_matrix g x (hg x)]
  rfl

/-- Curl commutes with scalar multiplication on differentiable fields. -/
theorem vectorCurl_smul (c : ℝ) (f : ℝ^3 → ℝ^3) (hf : Differentiable ℝ f) :
    vectorCurl (c • f) = c • vectorCurl f := by
  funext x
  rw [vectorCurl_eq_matrix _ x ((hf x).const_smul c), fderiv_const_smul (hf x) c,
    map_smul, ← vectorCurl_eq_matrix f x (hf x)]
  rfl

/-- For a cutoff `χ` and a vector test `f`, the field `curl(χ f)` lies in L². -/
theorem testCurl_memLp (χ : Cutoff) (f : Test) :
    MemLp (vectorCurl (fun x ↦ χ.field x • (f : ℝ^3 → ℝ^3) x)) 2 volume :=
  vectorCurl_memLp _ (χ.smooth.smul f.smooth) (f.compact.smul_left (f := χ.field))

/-- The curl of the cutoff times a compact vector test, in ordinary L². -/
def testCurl (χ : Cutoff) (f : Test) : L2 := (testCurl_memLp χ f).toLp _

/-- `testCurl χ f` is almost everywhere equal to the pointwise curl of `χ f`. -/
theorem testCurl_ae (χ : Cutoff) (f : Test) :
    testCurl χ f =ᵐ[volume] vectorCurl (fun x ↦ χ.field x • (f : ℝ^3 → ℝ^3) x) :=
  (testCurl_memLp χ f).coeFn_toLp

/-- `testCurl χ` is additive in the test. -/
theorem testCurl_add (χ : Cutoff) (f g : Test) :
    testCurl χ (f+g) = testCurl χ f + testCurl χ g := by
  apply Lp.ext
  filter_upwards [testCurl_ae χ (f+g), testCurl_ae χ f, testCurl_ae χ g,
    Lp.coeFn_add (testCurl χ f) (testCurl χ g)] with x hfg hf hg ha
  simp only [Pi.add_apply] at ha
  rw [hfg, ha, hf, hg]
  have hadd : (fun y ↦ χ.field y • (↑(f+g) : ℝ^3 → ℝ^3) y) =
      (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y) +
        (fun y ↦ χ.field y • (g : ℝ^3 → ℝ^3) y) := by
    funext y
    exact smul_add _ _ _
  have hdf : Differentiable ℝ (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y) :=
    (χ.smooth.smul f.smooth).differentiable (by simp)
  have hdg : Differentiable ℝ (fun y ↦ χ.field y • (g : ℝ^3 → ℝ^3) y) :=
    (χ.smooth.smul g.smooth).differentiable (by simp)
  rw [hadd]
  exact congrFun (vectorCurl_add _ _ hdf hdg) x

/-- `testCurl χ` is homogeneous in the test. -/
theorem testCurl_smul (χ : Cutoff) (c : ℝ) (f : Test) :
    testCurl χ (c • f) = c • testCurl χ f := by
  apply Lp.ext
  filter_upwards [testCurl_ae χ (c • f), testCurl_ae χ f,
    Lp.coeFn_smul c (testCurl χ f)] with x hcf hf hs
  simp only [Pi.smul_apply] at hs
  rw [hcf, hs, hf]
  have hsmul : (fun y ↦ χ.field y • (↑(c • f) : ℝ^3 → ℝ^3) y) =
      c • (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y) := by
    funext y
    exact smul_comm (χ.field y) c ((f : ℝ^3 → ℝ^3) y)
  have hdf : Differentiable ℝ (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y) :=
    (χ.smooth.smul f.smooth).differentiable (by simp)
  rw [hsmul]
  exact congrFun (vectorCurl_smul c _ hdf) x

/-- The linear cutoff-curl operation on vector tests. -/
def testCurlLinear (χ : Cutoff) : Test →ₗ[ℝ] L2 where
  toFun := testCurl χ
  map_add' := testCurl_add χ
  map_smul' := testCurl_smul χ

/-- The constant `3 C_curl (‖χ‖_∞ + ‖∇χ‖₃)` of the pairing estimate (3.22), which bounds `f ↦ curl(χ
f)` from the homogeneous space to L². -/
@[expose] def cutoffBound (χ : Cutoff) : ℝ :=
  3 * cutoffCurlConstant *
    (lpNorm χ.field ∞ volume + lpNorm (∇ χ.field) 3 volume)

/-- The cutoff bound is nonnegative. -/
private theorem cutoffBound_nonneg (χ : Cutoff) : 0 ≤ cutoffBound χ := by
  unfold cutoffBound
  exact mul_nonneg (mul_nonneg (by norm_num) cutoffCurlConstant_pos.le)
    (add_nonneg lpNorm_nonneg lpNorm_nonneg)

/-- The pairing estimate (3.22) at test level: `‖curl(χ f)‖₂ ≤ cutoffBound χ · ‖∇f‖₂`. -/
private theorem testCurl_bound (χ : Cutoff) (f : Test) :
    ‖testCurlLinear χ f‖ ≤ cutoffBound χ * ‖homogeneousGradient f‖ := by
  change ‖testCurl χ f‖ ≤ _
  rw [testCurl, Lp.norm_toLp, toReal_eLpNorm]
  calc
    _ ≤ cutoffCurlConstant *
        (lpNorm χ.field ∞ volume + lpNorm (∇ χ.field) 3 volume) *
          lpNorm (fderiv ℝ (f : ℝ^3 → ℝ^3)) 2 volume :=
      cutoff_curl_bound χ.field f χ.smooth χ.compact f.smooth f.compact
    _ ≤ cutoffCurlConstant *
        (lpNorm χ.field ∞ volume + lpNorm (∇ χ.field) 3 volume) *
          (3 * ‖testGradient f‖) :=
      mul_le_mul_of_nonneg_left (lpNorm_fderiv_le_gradient f)
        (mul_nonneg cutoffCurlConstant_pos.le (add_nonneg lpNorm_nonneg lpNorm_nonneg))
    _ = cutoffBound χ * ‖homogeneousGradient f‖ := by
      change _ = cutoffBound χ * ‖testGradient f‖
      unfold cutoffBound
      ring

/-- The bounded extension of cutoff-curl to the homogeneous Hilbert space. -/
@[expose] def cutoffCurl (χ : Cutoff) : homogeneousSpace →L[ℝ] L2 :=
  (testCurlLinear χ).extendOfNorm homogeneousGradient

/-- On a test gradient, the extended cutoff curl is the test-level curl `curl(χ f)`. -/
theorem cutoffCurl_on_test (χ : Cutoff) (f : Test) :
    cutoffCurl χ (homogeneousGradient f) = testCurl χ f :=
  LinearMap.extendOfNorm_eq homogeneousGradient_dense ⟨cutoffBound χ, testCurl_bound χ⟩ f

/-- The extended cutoff curl has operator norm at most `cutoffBound χ`. -/
theorem cutoffCurl_norm_le (χ : Cutoff) : ‖cutoffCurl χ‖ ≤ cutoffBound χ :=
  LinearMap.opNorm_extendOfNorm_le homogeneousGradient_dense (cutoffBound_nonneg χ)
      (testCurl_bound χ)

/-- The weak potential `N^{1/2} χ curl`, defined as the Hilbert adjoint of `cutoffCurl χ`. -/
@[expose] def weakPotential (χ : Cutoff) : L2 →L[ℝ] homogeneousSpace := (cutoffCurl χ).adjoint

/-- Pairing the weak potential of `z` with a test gradient `∇f` gives `∫ ⟨z, curl(χ f)⟩`. -/
theorem weakPotential_pairing (χ : Cutoff) (z : L2) (f : Test) :
    ⟪weakPotential χ z, homogeneousGradient f⟫_ℝ =
      ∫ x, ⟪z x, vectorCurl (fun y ↦ χ.field y • (f : ℝ^3 → ℝ^3) y) x⟫_ℝ := by
  rw [weakPotential, ContinuousLinearMap.adjoint_inner_left, cutoffCurl_on_test,
      MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testCurl_ae χ f] with x hx
  rw [hx]

/-- The boundary operator `A = curl χ N χ curl` of (3.20), built as `cutoffCurl χ ∘ weakPotential
χ`. -/
@[expose] def boundaryOperator (χ : Cutoff) : L2 →L[ℝ] L2 := (cutoffCurl χ).comp (weakPotential χ)

/-- `⟨A z, w⟩ = ⟨weakPotential χ z, weakPotential χ w⟩`, the identity `⟨A v, v⟩ = ‖N^{1/2} χ
curl v‖²` after (3.20) in bilinear form. -/
private theorem boundaryOperator_pairing (χ : Cutoff) (z w : L2) :
    ⟪boundaryOperator χ z, w⟫_ℝ = ⟪weakPotential χ z, weakPotential χ w⟫_ℝ := by
  change ⟪cutoffCurl χ (weakPotential χ z), w⟫_ℝ = _
  exact (ContinuousLinearMap.adjoint_inner_right (cutoffCurl χ) (weakPotential χ z) w).symm

/-- The boundary operator is nonnegative: `0 ≤ ⟨A z, z⟩`. -/
theorem boundaryOperator_positive (χ : Cutoff) (z : L2) :
    0 ≤ ⟪boundaryOperator χ z, z⟫_ℝ := by
  rw [boundaryOperator_pairing]
  exact real_inner_self_nonneg

/-- The boundary energy is a square: `⟨A z, z⟩ = ‖weakPotential χ z‖²`. -/
theorem boundaryOperator_energy (χ : Cutoff) (z : L2) :
    ⟪boundaryOperator χ z, z⟫_ℝ = ‖weakPotential χ z‖ ^ 2 := by
  rw [boundaryOperator_pairing, real_inner_self_eq_norm_sq]

/-- The test-level cutoff curl is solenoidal. -/
private theorem testCurl_solenoidal (χ : Cutoff) (f : Test) :
    testCurl χ f ∈ solenoidalSpace := by
  have hs : ContDiff ℝ ∞ (fun x ↦ χ.field x • (f : ℝ^3 → ℝ^3) x) := χ.smooth.smul f.smooth
  exact curl_mem_solenoidal _ ((contDiff_piLp 2).mp hs) (testCurl_memLp χ f)

/-- The extended cutoff curl takes values in the solenoidal fields. -/
private theorem cutoffCurl_solenoidal (χ : Cutoff) (u : homogeneousSpace) :
    cutoffCurl χ u ∈ solenoidalSpace := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact EulerMeanSolenoidal.gradientSpace.isClosed_orthogonal.preimage (cutoffCurl χ).continuous
  · intro f
    rw [cutoffCurl_on_test]
    exact testCurl_solenoidal χ f

/-- The boundary operator takes values in the divergence-free fields, because its outer factor
is a curl. -/
theorem boundaryOperator_solenoidal (χ : Cutoff) (z : L2) :
    boundaryOperator χ z ∈ solenoidalSpace :=
  cutoffCurl_solenoidal χ (weakPotential χ z)

/-- Fields supported in the cutoff's closed support, defined by L² restriction. -/
def supportedSpace (χ : Cutoff) : Submodule ℝ L2 :=
  (LpToLpRestrictCLM ℝ^3 ℝ^3 ℝ volume 2 (tsupport χ.field)ᶜ).ker

/-- The fields supported in `tsupport χ` form a closed subspace of L². -/
private theorem supportedSpace_closed (χ : Cutoff) : IsClosed (supportedSpace χ : Set L2) :=
  (LpToLpRestrictCLM ℝ^3 ℝ^3 ℝ volume 2 (tsupport χ.field)ᶜ).isClosed_ker

/-- Membership in `supportedSpace χ` means vanishing almost everywhere off `tsupport χ`. -/
theorem mem_supportedSpace_iff (χ : Cutoff) (z : L2) :
    z ∈ supportedSpace χ ↔
      (z : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (tsupport χ.field)ᶜ] 0 := by
  change LpToLpRestrictCLM ℝ^3 ℝ^3 ℝ volume 2 (tsupport χ.field)ᶜ z = 0 ↔ _
  constructor
  · intro h
    have ha := LpToLpRestrictCLM_coeFn (μ := (volume : Measure ℝ^3)) (p := 2)
      ℝ (tsupport χ.field)ᶜ z
    rw [h] at ha
    exact ha.symm.trans (Lp.coeFn_zero ℝ^3 2 _)
  · intro h
    apply Lp.ext
    exact (LpToLpRestrictCLM_coeFn ℝ (tsupport χ.field)ᶜ z).trans
      (h.trans (Lp.coeFn_zero ℝ^3 2 _).symm)

/-- The test-level cutoff curl `curl(χ f)` is supported in `tsupport χ`. -/
private theorem testCurl_supported (χ : Cutoff) (f : Test) : testCurl χ f ∈ supportedSpace χ := by
  rw [mem_supportedSpace_iff]
  have hs : tsupport (vectorCurl (fun x ↦ χ.field x • (f : ℝ^3 → ℝ^3) x)) ⊆
      tsupport χ.field := by
    apply tsupport_curl_subset _ _ (isClosed_tsupport χ.field)
    intro i
    exact tsupport_mul_subset_left
  filter_upwards [ae_restrict_of_ae (testCurl_ae χ f),
    ae_restrict_mem (isClosed_tsupport χ.field).measurableSet.compl] with x hx hm
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport (fun h ↦ hm (hs h))

/-- The extended cutoff curl takes values in the fields supported in `tsupport χ`. -/
private theorem cutoffCurl_supported (χ : Cutoff) (u : homogeneousSpace) :
    cutoffCurl χ u ∈ supportedSpace χ := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact (supportedSpace_closed χ).preimage (cutoffCurl χ).continuous
  · intro f
    rw [cutoffCurl_on_test]
    exact testCurl_supported χ f

/-- The boundary operator takes values in the fields supported in `tsupport χ`. -/
private theorem boundaryOperator_supported (χ : Cutoff) (z : L2) :
    boundaryOperator χ z ∈ supportedSpace χ :=
  cutoffCurl_supported χ (weakPotential χ z)

/-- The output of the boundary operator vanishes almost everywhere off `tsupport χ`. -/
theorem boundaryOperator_zero_off_support (χ : Cutoff) (z : L2) :
    (boundaryOperator χ z : ℝ^3 → ℝ^3) =ᵐ[volume.restrict (tsupport χ.field)ᶜ] 0 :=
  (mem_supportedSpace_iff χ _).mp (boundaryOperator_supported χ z)

end EulerMeanBoundary
