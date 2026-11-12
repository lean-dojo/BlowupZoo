/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Scalar.ElementaryBounds

public import Euler.Mean.Solenoidal.Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDE.FDeriv.PartialDeriv.Support

/-!
# Gradient fields have zero weak curl

Fields in the closed gradient space have vanishing distributional curl:
`∫ (p_i ∂_j ψ - p_j ∂_i ψ) = 0` for every test scalar `ψ`. The proof pairs `p` with the skew
tests `∂_j ψ eᵢ - ∂_i ψ e_j`, which are solenoidal. For smooth representatives this gives
pointwise symmetry of the derivative, the step to a scalar potential in
`Euler.Mean.Classical.Constraints`. Smoothness of partial derivatives and the symmetry of mixed
partials are LeanPDE's `contDiff_top_partialDeriv` and `partialDeriv_partialDeriv_comm`.

## Main definitions

* `skewTest`: the skew test `∂_j ψ eᵢ - ∂_i ψ e_j`.

## Main results

* `gradientSpace_weak_curl_zero`: fields in the gradient space have zero weak curl.
* `gradientSpace_classical_curl_zero`: their smooth representatives have symmetric derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanPressure

open PDE (partialDeriv)
open MeasureTheory InnerProductSpace EulerMeanSolenoidal PDE
open scoped ContDiff Gradient

/-- Move a coordinate derivative onto the compact test function. -/
theorem scalar_test_ibp (f ψ : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (i : Fin 3) :
    (∫ x, ∂[i] f x * ψ x) = -∫ x, f x * ∂[i] ψ x := by
  simpa only [mul_comm] using
    PDE.Analysis.integral_mul_partialDeriv_eq_neg i (hψ.of_le (by simp)) (hf.of_le (by simp)) hc

/-- The skew test field `∂_j ψ eᵢ - ∂_i ψ e_j`. -/
def skewTest (i j : Fin 3) (ψ : ℝ^3 → ℝ) (x : ℝ^3) : ℝ^3 :=
  ∂[j] ψ x • EuclideanSpace.single i 1 - ∂[i] ψ x • EuclideanSpace.single j 1

/-- Skew tests are smooth. -/
private theorem skewTest_smooth (i j : Fin 3) (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (skewTest i j ψ) :=
  ((contDiff_top_partialDeriv (i := j) hψ).smul contDiff_const).sub
    ((contDiff_top_partialDeriv (i := i) hψ).smul contDiff_const)

/-- Skew tests have compact support. -/
private theorem skewTest_compact (i j : Fin 3) (ψ : ℝ^3 → ℝ) (hc : HasCompactSupport ψ) :
    HasCompactSupport (skewTest i j ψ) :=
  (hc.partialDeriv j).smul_right.sub (hc.partialDeriv i).smul_right

/-- `⟪v, skewTest⟫ = vᵢ ∂_j ψ - v_j ∂_i ψ`. -/
private theorem skewTest_inner (i j : Fin 3) (ψ : ℝ^3 → ℝ) (x v : ℝ^3) :
    ⟪v, skewTest i j ψ x⟫_ℝ = v i * ∂[j] ψ x - v j * ∂[i] ψ x := by
  simp only [skewTest, inner_sub_right, inner_smul_right,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  ring

/-- Smooth gradients are orthogonal to skew tests. -/
private theorem gradient_skewTest_integral (i j : Fin 3) (φ ψ : ℝ^3 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, ⟪∇ φ x, skewTest i j ψ x⟫_ℝ) = 0 := by
  have hi (a b : Fin 3) : Integrable (fun x ↦ ∂[a] φ x * ∂[b] ψ x) :=
    ((contDiff_top_partialDeriv (i := a) hφ).continuous.mul
      (contDiff_top_partialDeriv (i := b) hψ).continuous).integrable_of_hasCompactSupport
      (hc.partialDeriv b).mul_left
  simp_rw [skewTest_inner, gradient_apply_eq_partialDeriv]
  rw [integral_sub (hi i j) (hi j i),
    scalar_test_ibp φ (∂[j] ψ) hφ (contDiff_top_partialDeriv (i := j) hψ)
      (hc.partialDeriv j) i,
    scalar_test_ibp φ (∂[i] ψ) hφ (contDiff_top_partialDeriv (i := i) hψ)
      (hc.partialDeriv i) j]
  simp_rw [partialDeriv_partialDeriv_comm i j (hψ.of_le (by simp))]
  exact sub_self _

/-- A skew test as an L² field. -/
def skewTestLp (i j : Fin 3) (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : L2 :=
  ((skewTest_smooth i j ψ hψ).continuous.memLp_of_hasCompactSupport
    (skewTest_compact i j ψ hc)).toLp (skewTest i j ψ)

/-- The L² skew test agrees almost everywhere with the skew test. -/
private theorem skewTestLp_ae (i j : Fin 3) (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : skewTestLp i j ψ hψ hc =ᵐ[volume] skewTest i j ψ :=
  MemLp.coeFn_toLp _

/-- Skew tests are solenoidal. -/
private theorem skewTestLp_solenoidal (i j : Fin 3) (ψ : ℝ^3 → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    skewTestLp i j ψ hψ hc ∈ solenoidalSpace := by
  apply (mem_solenoidal_iff _).2
  intro φ _ hφ
  calc
    (∫ x, ⟪∇ φ x, skewTestLp i j ψ hψ hc x⟫_ℝ) =
        ∫ x, ⟪∇ φ x, skewTest i j ψ x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [skewTestLp_ae i j ψ hψ hc] with x hx
      rw [hx]
    _ = 0 := gradient_skewTest_integral i j φ ψ hφ hψ hc

/-- Fields in the gradient space have zero distributional curl. -/
private theorem gradientSpace_weak_curl_zero (p : L2) (hp : p ∈ gradientSpace)
    (i j : Fin 3) (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, p x i * ∂[j] ψ x - p x j * ∂[i] ψ x) = 0 := by
  have h := pressure_pairing_zero hp (skewTestLp_solenoidal i j ψ hψ hc)
  rw [MeasureTheory.L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [skewTestLp_ae i j ψ hψ hc] with x hx
  rw [hx, skewTest_inner]

/-- A smooth representative of a field in the gradient space has symmetric derivative,
`∂ᵢ gⱼ = ∂ⱼ gᵢ`. -/
theorem gradientSpace_classical_curl_zero (p : L2) (hp : p ∈ gradientSpace)
    (g : ℝ^3 → ℝ^3) (hrep : p =ᵐ[volume] g) (hg : ContDiff ℝ ∞ g) :
    ∀ x i j, (fderiv ℝ g x (EuclideanSpace.single i 1)) j =
      (fderiv ℝ g x (EuclideanSpace.single j 1)) i := by
  intro x i j
  let gi : ℝ^3 → ℝ := fun y ↦ g y i
  let gj : ℝ^3 → ℝ := fun y ↦ g y j
  have hgi : ContDiff ℝ ∞ gi := (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).contDiff.comp hg
  have hgj : ContDiff ℝ ∞ gj := (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).contDiff.comp hg
  let q : ℝ^3 → ℝ := fun y ↦ ∂[j] gi y - ∂[i] gj y
  have hqa := contDiff_top_partialDeriv (i := j) hgi
  have hqb := contDiff_top_partialDeriv (i := i) hgj
  have hq : ContDiff ℝ ∞ q := hqa.sub hqb
  have hz : q =ᵐ[volume] 0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hq.continuous.locallyIntegrable (fun ψ hψ hc ↦ by
      have hw := gradientSpace_weak_curl_zero p hp i j ψ hψ hc
      have hw' : (∫ y, gi y * ∂[j] ψ y - gj y * ∂[i] ψ y) = 0 := by
        rw [← hw]
        apply integral_congr_ae
        filter_upwards [hrep] with y hy
        rw [hy]
      have hIa : Integrable (fun y ↦ gi y * ∂[j] ψ y) :=
        (hgi.continuous.mul
          (contDiff_top_partialDeriv (i := j) hψ).continuous).integrable_of_hasCompactSupport
          (hc.partialDeriv j).mul_left
      have hIb : Integrable (fun y ↦ gj y * ∂[i] ψ y) :=
        (hgj.continuous.mul
          (contDiff_top_partialDeriv (i := i) hψ).continuous).integrable_of_hasCompactSupport
          (hc.partialDeriv i).mul_left
      have hJa : Integrable (fun y ↦ ∂[j] gi y * ψ y) :=
        (hqa.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
      have hJb : Integrable (fun y ↦ ∂[i] gj y * ψ y) :=
        (hqb.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
      rw [integral_sub hIa hIb] at hw'
      have ha := scalar_test_ibp gi ψ hgi hψ hc j
      have hb := scalar_test_ibp gj ψ hgj hψ hc i
      change (∫ y, ψ y * (∂[j] gi y - ∂[i] gj y)) = 0
      simp_rw [mul_comm (ψ _), sub_mul]
      rw [integral_sub hJa hJb]
      linarith)
  have hzero := congrFun (MeasureTheory.Measure.eq_of_ae_eq hz hq.continuous continuous_const) x
  change ∂[j] gi x - ∂[i] gj x = 0 at hzero
  dsimp [partialDeriv, gi, gj] at hzero
  rw [PDE.Analysis.fderiv_coordinate (hg.differentiable (by simp)).differentiableAt,
    PDE.Analysis.fderiv_coordinate (hg.differentiable (by simp)).differentiableAt] at hzero
  exact (sub_eq_zero.mp hzero).symm

end Euler.MeanPressure
