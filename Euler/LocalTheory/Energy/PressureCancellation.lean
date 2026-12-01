/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Solenoidal.WeakCurl

import Euler.LocalTheory.Energy.L2Integration
public import Euler.Mean.Reconstruction.OrbitSmoothL2Field
import Euler.Mean.Classical.Constraints

/-!
# Smooth gradients lie in the gradient space

The pressure cancellation of §5.1 needs `∇p` to lie in the closed `L²` gradient space. This holds
for every smooth `L²` gradient, even when the potential `p` is not square integrable. The solenoidal
part of such a field is smooth, curl free and divergence free, hence harmonic. By the `L²`
integration by parts identity it is zero. The symmetry of mixed partials is LeanPDE's
`partialDeriv_partialDeriv_comm`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open PDE (partialDeriv)
open MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanVectorIdentities
  EulerMeanSolenoidal Euler.MeanSmoothRepresentative Euler.MeanPressure EulerMeanClassical
  EulerMeanCutoffCurl EulerVectorCalculus Laplacian
open scoped ContDiff ENNReal Gradient
open PDE (gradient_apply_eq_partialDeriv partialDeriv_apply partialDeriv_partialDeriv_comm)

/-- The solenoidal projection of a smooth `L²` field is smooth along translations. -/
theorem solenoidal_orbit (A : SmoothL2Field ℝ^3) :
    SmoothOrbit (solenoidalProjection A.toLp) := by
  have he : (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a (solenoidalProjection A.toLp)) =
      solenoidalProjection ∘ (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a A.toLp) :=
    funext (fun a ↦ solenoidalProjection_translation a A.toLp)
  change ContDiff ℝ ∞ _
  rw [he]
  exact solenoidalProjection.contDiff.comp A.translation_contDiff

/-- A field with symmetric derivative has zero curl. -/
private theorem curl_zero_of_symmetric (A : SmoothL2Field ℝ^3)
    (hA : ∀ x i j, (fderiv ℝ A.field x (EuclideanSpace.single i 1)) j =
      (fderiv ℝ A.field x (EuclideanSpace.single j 1)) i) :
    vectorCurl A.field = 0 := by
  funext x
  ext i
  change partialDeriv (i + 1) (fun y ↦ A.field y (i + 2)) x -
    partialDeriv (i + 2) (fun y ↦ A.field y (i + 1)) x = 0
  have hd := A.smooth.differentiable (by simp) x
  rw [← partialDeriv_apply _ _ hd, ← partialDeriv_apply _ _ hd]
  exact sub_eq_zero.mpr (hA x (i + 1) (i + 2))

/-- A smooth `L²` field with symmetric derivative lies in the gradient space. -/
private theorem gradient_mem_of_symmetric (A : SmoothL2Field ℝ^3)
    (hA : ∀ x i j, (fderiv ℝ A.field x (EuclideanSpace.single i 1)) j =
      (fderiv ℝ A.field x (EuclideanSpace.single j 1)) i) :
    A.toLp ∈ gradientSpace := by
  let B := smoothL2Field (solenoidalProjection A.toLp) (solenoidal_orbit A)
  have hB : B.toLp = solenoidalProjection A.toLp := smoothL2Field_toLp _ _
  have hrep : (solenoidalProjection A.toLp : ℝ^3 → ℝ^3)=ᵐ[volume] B.field := by
    rw [← hB]
    exact B.toLp_ae
  have hres : ((A.toLp - solenoidalProjection A.toLp : L2) : ℝ^3 → ℝ^3)=ᵐ[volume] A.field -
      B.field := by
    filter_upwards [Lp.coeFn_sub A.toLp (solenoidalProjection A.toLp), A.toLp_ae, hrep]
      with x hs ha hb
    simp only [hs, ha, hb, Pi.sub_apply]
  have hsym := gradientSpace_classical_curl_zero _ (sub_solenoidalProjection_mem_gradient A.toLp)
    (A.field - B.field) hres (A.smooth.sub B.smooth)
  have hBc : ∀ x i j, (fderiv ℝ B.field x (EuclideanSpace.single i 1)) j =
      (fderiv ℝ B.field x (EuclideanSpace.single j 1)) i := by
    intro x i j
    have hd := hsym x i j
    rw [fderiv_sub (A.smooth.differentiable (by simp) x)
        (B.smooth.differentiable (by simp) x)] at hd
    simp only [sub_apply, PiLp.sub_apply] at hd
    linarith [hA x i j]
  have hcurl := curl_zero_of_symmetric B hBc
  have hdiv : divergence B.field = 0 := funext
    (solenoidal_representative_divergence _ (solenoidalProjection_mem A.toLp) B.field B.smooth hrep)
  have hΔ : ∀ x, Δ B.field x = 0 := by
    intro x
    have h := congrFun (vectorCurl_vectorCurl B.field B.smooth) x
    rw [hcurl, hdiv] at h
    have hc : vectorCurl (0 : ℝ^3 → ℝ^3) x = 0 := by
      ext i
      simp [vectorCurl, curl, partialDeriv]
    have hg : ∇ (0 : ℝ^3 → ℝ) x = 0 := by simp [gradient]
    simp only [hc, hg, Pi.sub_apply, zero_sub] at h
    exact neg_eq_zero.mp h.symm
  have hz := field_zero_of_laplacian_zero B hΔ
  apply (solenoidalProjection_eq_zero_iff A.toLp).mp
  rw [← hB]
  apply Lp.ext
  filter_upwards [B.toLp_ae, Lp.coeFn_zero ℝ^3 2 (volume : Measure ℝ^3)] with x hb hzero
  rw [hb, hz, Pi.zero_apply, hzero]
  rfl

/-- A smooth `L²` gradient of a smooth potential lies in the gradient space. -/
theorem gradient_mem (A : SmoothL2Field ℝ^3) (p : ℝ^3 → ℝ)
    (hp : ContDiff ℝ ∞ p) (hgrad : ∀ x, A.field x = ∇ p x) :
    A.toLp ∈ gradientSpace := by
  apply gradient_mem_of_symmetric A
  intro x i j
  have hi : (fun y ↦ A.field y i) = ∂[i] p :=
    funext (fun y ↦ by rw [hgrad, gradient_apply_eq_partialDeriv])
  have hj : (fun y ↦ A.field y j) = ∂[j] p :=
    funext (fun y ↦ by rw [hgrad, gradient_apply_eq_partialDeriv])
  have h := partialDeriv_partialDeriv_comm i j (hp.of_le (by simp)) x
  have hd := A.smooth.differentiable (by simp) x
  rw [← hi, ← hj, ← partialDeriv_apply i j hd, ← partialDeriv_apply j i hd] at h
  exact h

/-- A differentiable potential of a smooth field is smooth. -/
theorem potential_smooth (A : SmoothL2Field ℝ^3) (p : ℝ^3 → ℝ)
    (hp : Differentiable ℝ p) (hgrad : ∀ x, A.field x = ∇ p x) :
    ContDiff ℝ ∞ p := by
  apply contDiff_infty_iff_fderiv.mpr
  refine ⟨hp, ?_⟩
  have he : fderiv ℝ p = (toDual ℝ ℝ^3) ∘ A.field := by
    funext x
    rw [Function.comp_apply, hgrad, toDual_gradient]
  rw [he]
  exact (toDual ℝ ℝ^3).contDiff.comp A.smooth

end EulerOrdinarySobolev
