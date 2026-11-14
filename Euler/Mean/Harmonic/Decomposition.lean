/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Solenoidal.CurlIntegration

/-!
# Harmonic decomposition of the mean initial value

The local mass estimate (3.23) splits `z(0)` into the curl field `w = curl χ N χ curl z` produced by
the localized weak Newtonian potential and the remainder `z - w`. The remainder is distributionally
harmonic on the region where the cutoff equals one. The computation uses `curl curl = ∇ div - Δ` on
tests and the vanishing of gradients against solenoidal fields.

## Main definitions

* `WeakHarmonicOn`: distributional harmonicity of an L² vector field on a set.

## Main results

* `weakHarmonicOn_sub_potentialCurl`: `z - w` is weakly harmonic where the cutoff equals one.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanCutoffCurl Euler.MeanGradientTest EulerMeanBoundary Euler.MeanCurlTensor
  EulerMeanVectorIdentities Euler.MeanCurlIntegration
open scoped ContDiff Gradient

/-- Distributional harmonicity of an ordinary L² vector field on a set. -/
@[expose] def WeakHarmonicOn (U : Set ℝ^3) (u : EulerMeanSolenoidal.L2) : Prop :=
  ∀ φ : ℝ^3 → ℝ^3, HasCompactSupport φ → ContDiff ℝ ∞ φ →
    tsupport φ ⊆ U → (∫ x, ⟪u x, Δ φ x⟫_ℝ) = 0

/-- The L² pairing with a test field is the integral of the pointwise inner product. -/
theorem l2_test_pairing (u : L2) (f : Test) :
    ⟪u, testValue f⟫_ℝ = ∫ x, ⟪u x, (f : ℝ^3 → ℝ^3) x⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testValue_ae f] with x hx
  rw [hx]

/-- The L² field `∇ div f` of a vector test `f`. -/
def divergenceGradient (f : Test) : L2 :=
  EulerMeanSolenoidal.testGradient (divergence (f : ℝ^3 → ℝ^3))
    (divergence_compact f f.smooth f.compact) (divergence_smooth f f.smooth)

/-- `divergenceGradient f` is almost everywhere `∇(div f)`. -/
private theorem divergenceGradient_ae (f : Test) :
    divergenceGradient f =ᵐ[volume] ∇ (divergence (f : ℝ^3 → ℝ^3)) :=
  EulerMeanSolenoidal.testGradient_ae _ _ _

/-- `∇ div f` lies in the gradient space. -/
private theorem divergenceGradient_mem (f : Test) : divergenceGradient f ∈ gradientSpace :=
  testGradient_mem _ _ _

/-- The identity `curl curl f = ∇ div f - Δ f` for vector tests. -/
private theorem testValue_curlTest_curlTest (f : Test) :
    testValue (curlTest (curlTest f)) = divergenceGradient f - testValue (laplacianTest f) := by
  apply Lp.ext
  filter_upwards [testValue_ae (curlTest (curlTest f)), divergenceGradient_ae f,
    testValue_ae (laplacianTest f), Lp.coeFn_sub (divergenceGradient f)
        (testValue (laplacianTest f))]
    with x hcc hg hl hs
  rw [hcc, hs]
  change vectorCurl (vectorCurl (f : ℝ^3 → ℝ^3)) x =
    divergenceGradient f x - testValue (laplacianTest f) x
  rw [hg, hl, vectorCurl_vectorCurl f f.smooth]
  rfl

/-- Against a solenoidal field, `curl curl f` pairs like `-Δ f`. -/
theorem solenoidal_curlcurl_pairing (z : L2) (hz : z ∈ solenoidalSpace) (f : Test) :
    ⟪z, testValue (curlTest (curlTest f))⟫_ℝ = -⟪z, testValue (laplacianTest f)⟫_ℝ := by
  rw [testValue_curlTest_curlTest, inner_sub_right]
  have hg : ⟪z, divergenceGradient f⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hz (divergenceGradient f) (divergenceGradient_mem f)
  rw [hg, zero_sub]

/-- Where the cutoff equals one on the support of `f`, `χ curl f = curl f`. -/
private theorem cutoff_curlTest_eq (χ : Cutoff) (U : Set ℝ^3)
    (hχ : ∀ x ∈ U, χ.field x = 1) (f : Test) (hf : tsupport (f : ℝ^3 → ℝ^3) ⊆ U) :
    (fun x ↦ χ.field x • (curlTest f : ℝ^3 → ℝ^3) x) = vectorCurl (f : ℝ^3 → ℝ^3) := by
  funext x
  by_cases hx : x ∈ U
  · change χ.field x • vectorCurl (f : ℝ^3 → ℝ^3) x = _
    rw [hχ x hx, one_smul]
  · have hs : x ∉ tsupport (vectorCurl (f : ℝ^3 → ℝ^3)) :=
      fun h ↦ hx (hf (vectorCurl_support f h))
    change χ.field x • vectorCurl (f : ℝ^3 → ℝ^3) x = _
    rw [image_eq_zero_of_notMem_tsupport hs, smul_zero]

/-- For solenoidal `z`, the remainder `z - potentialCurl χ z` is weakly harmonic on any set where `χ
= 1`. -/
theorem weakHarmonicOn_sub_potentialCurl (χ : Cutoff) (U : Set ℝ^3) (z : L2)
    (hz : z ∈ solenoidalSpace) (hχ : ∀ x ∈ U, χ.field x = 1) :
    WeakHarmonicOn U (z - potentialCurl χ z) := by
  intro φ hc hs hsupport
  let f : Test := ⟨φ, hs, hc⟩
  have h₁ : ⟪weakPotential χ z, homogeneousGradient (curlTest f)⟫_ℝ =
      ⟪z, testValue (curlTest (curlTest f))⟫_ℝ := by
    rw [weakPotential_pairing, cutoff_curlTest_eq χ U hχ f hsupport, l2_test_pairing]
    rfl
  have h₂ := homogeneous_curl_pairing (weakPotential χ z) f
  have h₃ := solenoidal_curlcurl_pairing z hz f
  have hi : ⟪z - potentialCurl χ z, testValue (laplacianTest f)⟫_ℝ = 0 := by
    rw [inner_sub_left]
    change ⟪z, testValue (laplacianTest f)⟫_ℝ -
      ⟪curlTensor (weakPotential χ z : GradientTensor), testValue (laplacianTest f)⟫_ℝ = 0
    linarith
  exact (l2_test_pairing (z - potentialCurl χ z) (laplacianTest f)).symm.trans hi

end EulerMeanHarmonic
