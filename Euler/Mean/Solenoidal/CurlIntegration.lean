/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import PDE.FDeriv.PartialDeriv.Support

public import Euler.Mean.Solenoidal.VectorIdentities
import Euler.Mean.Solenoidal.WeakCurl
import PDE.Analysis.Integration.InnerProductByParts

/-!
# Integration by parts for curls

Classical integration by parts for vector tests on ℝ³, and its extension from test gradients to
the homogeneous gradient space. The curl tensor of a test gradient is the curl of the test, and
the gradient pairing with `curl g` is minus the pairing of the curl tensor with `Δ g`. Smoothness
of partial derivatives is LeanPDE's `contDiff_top_partialDeriv`.

## Main definitions

* `testValue`: a vector test as an L² field.

## Main results

* `integral_curl_selfadjoint`: the curl is symmetric on tests.
* `test_gradient_curl_pairing`: `⟪∇f, ∇ curl g⟫ = -⟪curl f, Δ g⟫`.
* `homogeneous_curl_pairing`: the same identity on the homogeneous gradient space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanCurlIntegration

open MeasureTheory InnerProductSpace Laplacian EulerVectorCalculus EulerMeanSolenoidal
  EulerMeanCutoffCurl Euler.MeanGradientTest EulerMeanVectorIdentities Euler.MeanCurlTensor
open scoped ContDiff
open PDE

/-- The coordinate partial derivative of a vector test, as a test. -/
private def partialTest (f : Test) (i : Fin 3) : Test :=
  ⟨(∂[i] (f : ℝ^3 → ℝ^3)), contDiff_top_partialDeriv f.smooth,
    f.compact.partialDeriv i⟩

/-- Vector tests are in L². -/
theorem test_memLp (f : Test) : MemLp (f : ℝ^3 → ℝ^3) 2 volume :=
  f.smooth.continuous.memLp_of_hasCompactSupport f.compact

/-- A vector test as an L² field. -/
@[expose] def testValue (f : Test) : L2 := (test_memLp f).toLp (f : ℝ^3 → ℝ^3)

/-- The L² class of a test agrees almost everywhere with the test. -/
theorem testValue_ae (f : Test) : testValue f =ᵐ[volume] (f : ℝ^3 → ℝ^3) :=
  (test_memLp f).coeFn_toLp

/-- The pointwise inner product of two tests is integrable. -/
private theorem test_inner_integrable (f g : Test) :
    Integrable (fun x ↦ ⟪(f : ℝ^3 → ℝ^3) x, (g : ℝ^3 → ℝ^3) x⟫_ℝ) :=
  (f.smooth.continuous.inner g.smooth.continuous).integrable_of_hasCompactSupport
    (f.compact.comp₂_left g.compact (inner_zero_left (0 : ℝ^3)))

/-- The L² pairing of two tests is the integral of their inner product. -/
private theorem test_inner_eq_integral (f g : Test) :
    ⟪testValue f, testValue g⟫_ℝ = ∫ x, ⟪(f : ℝ^3 → ℝ^3) x, (g : ℝ^3 → ℝ^3) x⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testValue_ae f, testValue_ae g] with x hf hg
  rw [hf, hg]

/-- Integration by parts along a coordinate for vector tests. -/
private theorem directional_integration_by_parts (f g : Test) (i : Fin 3) :
    (∫ x, ⟪∂[i] (f : ℝ^3 → ℝ^3) x, (g : ℝ^3 → ℝ^3) x⟫_ℝ) =
      -∫ x, ⟪(f : ℝ^3 → ℝ^3) x, ∂[i] (g : ℝ^3 → ℝ^3) x⟫_ℝ := by
  rw [PDE.Analysis.integral_inner_partialDeriv_eq_neg i (f.smooth.of_le (by simp))
    (g.smooth.of_le (by simp)) f.compact, neg_neg]

/-- `⟪∇f, ∇g⟫ = -∫ ⟪f, Δ g⟫` for vector tests. -/
private theorem testGradient_pairing (f g : Test) :
    ⟪Euler.MeanGradientTest.testGradient f, Euler.MeanGradientTest.testGradient g⟫_ℝ =
      -∫ x, ⟪(f : ℝ^3 → ℝ^3) x, Δ (g : ℝ^3 → ℝ^3) x⟫_ℝ := by
  rw [PiLp.inner_apply]
  calc
    _ = ∑ i : Fin 3, ∫ x,
        ⟪∂[i] (f : ℝ^3 → ℝ^3) x, ∂[i] (g : ℝ^3 → ℝ^3) x⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [testGradient_apply, testGradient_apply, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [derivativeColumn_ae f i, derivativeColumn_ae g i] with x hf hg
      rw [hf, hg]
      rfl
    _ = ∑ i : Fin 3, -∫ x,
        ⟪(f : ℝ^3 → ℝ^3) x, ∂[i] ∂[i] (g : ℝ^3 → ℝ^3) x⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      exact directional_integration_by_parts f (partialTest g i) i
    _ = _ := by
      rw [vector_laplacian_eq_sum (g : ℝ^3 → ℝ^3) g.smooth]
      simp_rw [inner_sum]
      have hsum := integral_finsetSum Finset.univ
        (fun (i : Fin 3) _ ↦ test_inner_integrable f (partialTest (partialTest g i) i))
      change (∫ x, ∑ i : Fin 3, ⟪(f : ℝ^3 → ℝ^3) x,
        ∂[i] ∂[i] (g : ℝ^3 → ℝ^3) x⟫_ℝ) = _ at hsum
      rw [hsum]
      simp only [Finset.sum_neg_distrib]
      rfl

/-- Linearity of the integral for a sum of three differences. -/
private theorem integral_three_sub (a b c d e f : ℝ^3 → ℝ)
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c)
    (hd : Integrable d) (he : Integrable e) (hf : Integrable f) :
    (∫ x, (a x - b x) + (c x - d x) + (e x - f x)) =
      ((∫ x, a x) - ∫ x, b x) + ((∫ x, c x) - ∫ x, d x) +
        ((∫ x, e x) - ∫ x, f x) := by
  have h₁ := integral_add ((ha.sub hb).add (hc.sub hd)) (he.sub hf)
  have h₂ := integral_add (ha.sub hb) (hc.sub hd)
  simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂
  rw [h₁, h₂, integral_sub ha hb, integral_sub hc hd, integral_sub he hf]

/-- The curl is symmetric on vector tests: `∫ ⟪curl f, g⟫ = ∫ ⟪f, curl g⟫`. -/
private theorem integral_curl_selfadjoint (f g : Test) :
    (∫ x, ⟪vectorCurl (f : ℝ^3 → ℝ^3) x, (g : ℝ^3 → ℝ^3) x⟫_ℝ) =
      ∫ x, ⟪(f : ℝ^3 → ℝ^3) x, vectorCurl (g : ℝ^3 → ℝ^3) x⟫_ℝ := by
  let fc (a : Fin 3) (x : ℝ^3) := (f : ℝ^3 → ℝ^3) x a
  let gc (a : Fin 3) (x : ℝ^3) := (g : ℝ^3 → ℝ^3) x a
  have hfs (a : Fin 3) : ContDiff ℝ ∞ (fc a) := (contDiff_piLp 2).mp f.smooth a
  have hgs (a : Fin 3) : ContDiff ℝ ∞ (gc a) := (contDiff_piLp 2).mp g.smooth a
  have hfc (a : Fin 3) : HasCompactSupport (fc a) :=
    f.compact.comp_left (g := fun v : ℝ^3 ↦ v a) rfl
  have hgc (a : Fin 3) : HasCompactSupport (gc a) :=
    g.compact.comp_left (g := fun v : ℝ^3 ↦ v a) rfl
  have hl (a b i : Fin 3) : Integrable (fun x ↦ ∂[i] (fc a) x * gc b x) :=
    ((contDiff_top_partialDeriv (i := i) (hfs a)).continuous.mul
      (hgs b).continuous).integrable_of_hasCompactSupport
      ((hfc a).partialDeriv i).mul_right
  have hr (a b i : Fin 3) : Integrable (fun x ↦ fc a x * ∂[i] (gc b) x) :=
    ((hfs a).continuous.mul
      (contDiff_top_partialDeriv (i := i) (hgs b)).continuous).integrable_of_hasCompactSupport
      (hfc a).mul_right
  have hleft (x : ℝ^3) : ⟪vectorCurl (f : ℝ^3 → ℝ^3) x, (g : ℝ^3 → ℝ^3) x⟫_ℝ =
      (∂[1] (fc 2) x * gc 0 x - ∂[2] (fc 1) x * gc 0 x) +
      (∂[2] (fc 0) x * gc 1 x - ∂[0] (fc 2) x * gc 1 x) +
      (∂[0] (fc 1) x * gc 2 x - ∂[1] (fc 0) x * gc 2 x) := by
    simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, vectorCurl, curl_apply]
    change (∂[1] (fc 2) x - ∂[2] (fc 1) x) * gc 0 x +
      (∂[2] (fc 0) x - ∂[0] (fc 2) x) * gc 1 x +
      (∂[0] (fc 1) x - ∂[1] (fc 0) x) * gc 2 x = _
    ring
  have hright (x : ℝ^3) : ⟪(f : ℝ^3 → ℝ^3) x, vectorCurl (g : ℝ^3 → ℝ^3) x⟫_ℝ =
      (fc 0 x * ∂[1] (gc 2) x - fc 0 x * ∂[2] (gc 1) x) +
      (fc 1 x * ∂[2] (gc 0) x - fc 1 x * ∂[0] (gc 2) x) +
      (fc 2 x * ∂[0] (gc 1) x - fc 2 x * ∂[1] (gc 0) x) := by
    simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, vectorCurl, curl_apply]
    change fc 0 x * (∂[1] (gc 2) x - ∂[2] (gc 1) x) +
      fc 1 x * (∂[2] (gc 0) x - ∂[0] (gc 2) x) +
      fc 2 x * (∂[0] (gc 1) x - ∂[1] (gc 0) x) = _
    ring
  simp_rw [hleft, hright]
  rw [integral_three_sub _ _ _ _ _ _ (hl 2 0 1) (hl 1 0 2) (hl 0 1 2)
      (hl 2 1 0) (hl 1 2 0) (hl 0 2 1),
    integral_three_sub _ _ _ _ _ _ (hr 0 2 1) (hr 0 1 2) (hr 1 0 2)
      (hr 1 2 0) (hr 2 1 0) (hr 2 0 1)]
  simp_rw [Euler.MeanPressure.scalar_test_ibp _ _ (hfs _) (hgs _) (hgc _)]
  ring

/-- The curl tensor of a test gradient is the curl of the test. -/
private theorem curlTensor_test_eq (f : Test) :
    curlTensor (Euler.MeanGradientTest.testGradient f) = testValue (curlTest f) := by
  apply Lp.ext
  exact (curlTensor_test_ae f).trans (testValue_ae (curlTest f)).symm

/-- `⟪∇f, ∇ curl g⟫ = -⟪curl f, Δ g⟫` for vector tests. -/
private theorem test_gradient_curl_pairing (f g : Test) :
    ⟪Euler.MeanGradientTest.testGradient f, Euler.MeanGradientTest.testGradient (curlTest g)⟫_ℝ =
      -⟪curlTensor (Euler.MeanGradientTest.testGradient f), testValue (laplacianTest g)⟫_ℝ := by
  rw [testGradient_pairing, curlTensor_test_eq, test_inner_eq_integral]
  change -(∫ x, ⟪(f : ℝ^3 → ℝ^3) x, Δ (vectorCurl (g : ℝ^3 → ℝ^3)) x⟫_ℝ) =
    -∫ x, ⟪vectorCurl (f : ℝ^3 → ℝ^3) x, Δ (g : ℝ^3 → ℝ^3) x⟫_ℝ
  rw [laplacian_vectorCurl (g : ℝ^3 → ℝ^3) g.smooth]
  exact congrArg Neg.neg (integral_curl_selfadjoint f (laplacianTest g)).symm

/-- `⟪u, ∇ curl g⟫ = -⟪curl u, Δ g⟫` for every `u` in the homogeneous gradient space. -/
theorem homogeneous_curl_pairing (u : homogeneousSpace) (g : Test) :
    ⟪u, homogeneousGradient (curlTest g)⟫_ℝ =
      -⟪curlTensor (u : GradientTensor), testValue (laplacianTest g)⟫_ℝ := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const)
      (((curlTensor.continuous.comp continuous_subtype_val).inner continuous_const).neg)
  · intro f
    exact test_gradient_curl_pairing f g

end Euler.MeanCurlIntegration
