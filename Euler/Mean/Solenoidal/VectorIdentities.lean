/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Harmonic.Regularity.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import PDE.Analysis.Calculus.DivergenceTrace

public import Euler.Mean.Solenoidal.CurlTensor
import PDE.FDeriv.PartialDeriv.Support
import PDE.Analysis.Calculus.Laplacian.Regularity
import PDE.FDeriv.Laplacian.Intrinsic

/-!
# Vector calculus identities

Smoothness and support facts for the vector Laplacian, the curl and the divergence of fields on
ℝ³, with the Laplacian of Mathlib. The vector Laplacian acts componentwise and equals the sum of
pure second partial derivatives. Curl and Laplacian of a test are tests. Smoothness of partial
derivatives, their difference rule and the symmetry of mixed partials come from LeanPDE's
`partialDeriv` lemmas.

## Main definitions

* `curlTest`: the curl of a test.
* `laplacianTest`: the Laplacian of a test.

## Main results

* `vectorCurl_vectorCurl`: `curl curl f = ∇ div f - Δ f`.
* `laplacian_vectorCurl`: the curl commutes with the Laplacian.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanVectorIdentities

open PDE (partialDeriv)
open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanCutoffCurl Euler.MeanGradientTest EulerMeanHarmonic
open scoped ContDiff Gradient
open PDE (contDiff_top_partialDeriv gradient_apply_eq_partialDeriv partialDeriv_partialDeriv_comm
    partialDeriv_sub partialDeriv_sum)

/-- The vector Laplacian acts componentwise. -/
theorem vector_laplacian_coordinate (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f)
    (x : ℝ^3) (i : Fin 3) :
    (Δ f x) i = Δ (fun y ↦ f y i) x :=
  ContDiffAt.laplacian_apply (hf.contDiffAt.of_le (by simp)) i

/-- The vector Laplacian is the sum of pure second partial derivatives. -/
theorem vector_laplacian_eq_sum (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) :
    Δ f = fun x ↦ ∑ i : Fin 3, ∂[i] ∂[i] f x :=
  funext fun _ ↦ (hf.contDiffAt.of_le (by simp)).coordinate_laplacian_eq_laplacian.symm

/-- The Laplacian preserves compact support. -/
private theorem vector_laplacian_compact (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : HasCompactSupport (Δ f) := by
  rw [vector_laplacian_eq_sum f hf]
  simp only [Fin.sum_univ_three]
  have hpart (i : Fin 3) : HasCompactSupport (∂[i] ∂[i] f) := (hc.partialDeriv i).partialDeriv i
  exact ((hpart 0).add (hpart 1)).add (hpart 2)

/-- The curl of a smooth field is smooth. -/
theorem vectorCurl_smooth (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (vectorCurl f) := contDiff_curl _ ((contDiff_piLp 2).mp hf)

/-- The curl is supported in the support of the field. -/
theorem vectorCurl_support (f : ℝ^3 → ℝ^3) : tsupport (vectorCurl f) ⊆ tsupport f :=
  tsupport_curl_subset _ _ (isClosed_tsupport f)
    (fun i ↦ tsupport_comp_subset (g := fun v : ℝ^3 ↦ v i) rfl f)

/-- The curl preserves compact support. -/
theorem vectorCurl_compact (f : ℝ^3 → ℝ^3) (hc : HasCompactSupport f) :
    HasCompactSupport (vectorCurl f) := hc.of_isClosed_subset
      (isClosed_tsupport _) (vectorCurl_support f)

/-- The curl of a vector test, as a test. -/
@[expose] def curlTest (f : Test) : Test :=
  ⟨vectorCurl (f : ℝ^3 → ℝ^3), vectorCurl_smooth f f.smooth, vectorCurl_compact f f.compact⟩

/-- The Laplacian of a vector test, as a test. -/
@[expose] def laplacianTest (f : Test) : Test :=
  ⟨Δ (f : ℝ^3 → ℝ^3), by exact f.smooth.laplacian (by simp),
    by exact vector_laplacian_compact f f.smooth f.compact⟩

/-- The divergence is the sum of the coordinate partial derivatives of the components. -/
theorem divergence_coordinate_sum (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) :
    divergence f = fun x ↦ ∑ i : Fin 3, ∂[i] (fun y ↦ f y i) x :=
  funext fun x ↦ (PDE.Analysis.divergence_eq_trace_fderiv (hf.differentiable (by simp) x)).symm

/-- The divergence of a smooth field is smooth. -/
theorem divergence_smooth (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (divergence f) := by
  rw [divergence_coordinate_sum f hf]
  exact ContDiff.sum (fun i _ ↦ contDiff_top_partialDeriv (i := i) ((contDiff_piLp 2).mp hf i))

/-- The identity `curl curl f = ∇ div f - Δ f` for smooth fields. -/
theorem vectorCurl_vectorCurl (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) :
    vectorCurl (vectorCurl f) = ∇ (divergence f) - Δ f := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun y ↦ f y i) := (contDiff_piLp 2).mp hf i
  have hsub (a b c d e : Fin 3) (x : ℝ^3) :
      ∂[e] (fun y ↦ ∂[b] (fun z ↦ f z a) y - ∂[d] (fun z ↦ f z c) y) x =
      ∂[e] ∂[b] (fun z ↦ f z a) x - ∂[e] ∂[d] (fun z ↦ f z c) x :=
    partialDeriv_sub ((contDiff_top_partialDeriv (hc a)).differentiable (by simp) x)
      ((contDiff_top_partialDeriv (hc c)).differentiable (by simp) x)
  have hcomm (a i j : Fin 3) (x : ℝ^3) :
      ∂[j] ∂[i] (fun z ↦ f z a) x = ∂[i] ∂[j] (fun z ↦ f z a) x :=
    partialDeriv_partialDeriv_comm j i ((hc a).of_le (by simp)) x
  funext x
  let d (a i j : Fin 3) := ∂[j] ∂[i] (fun z ↦ f z a) x
  ext i
  simp only [Pi.sub_apply, PiLp.sub_apply, gradient_apply_eq_partialDeriv,
    vector_laplacian_coordinate f hf,
    divergence_coordinate_sum f hf,
    partialDeriv_sum _ fun j _ ↦
      (contDiff_top_partialDeriv (i := j) (hc j)).differentiable (by simp) x,
    laplacian_eq_coordinate_sum _ (hc i), vectorCurl, curl_apply, hsub]
  fin_cases i
  · norm_num [Fin.sum_univ_three, Fin.add_def]
    change d 1 0 1 - d 0 1 1 - (d 0 2 2 - d 2 0 2) =
      d 0 0 0 + d 1 1 0 + d 2 2 0 - (d 0 0 0 + d 0 1 1 + d 0 2 2)
    have h₁ : d 1 0 1 = d 1 1 0 := hcomm 1 0 1 x
    have h₂ : d 2 0 2 = d 2 2 0 := hcomm 2 0 2 x
    linarith
  · norm_num [Fin.sum_univ_three, Fin.add_def]
    change d 2 1 2 - d 1 2 2 - (d 1 0 0 - d 0 1 0) =
      d 0 0 1 + d 1 1 1 + d 2 2 1 - (d 1 0 0 + d 1 1 1 + d 1 2 2)
    have h₁ : d 0 1 0 = d 0 0 1 := hcomm 0 1 0 x
    have h₂ : d 2 1 2 = d 2 2 1 := hcomm 2 1 2 x
    linarith
  · norm_num [Fin.sum_univ_three, Fin.add_def]
    change d 0 2 0 - d 2 0 0 - (d 2 1 1 - d 1 2 1) =
      d 0 0 2 + d 1 1 2 - (d 2 0 0 + d 2 1 1)
    have h₁ : d 0 2 0 = d 0 0 2 := hcomm 0 2 0 x
    have h₂ : d 1 2 1 = d 1 1 2 := hcomm 1 2 1 x
    linarith

/-- The divergence preserves compact support. -/
theorem divergence_compact (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : HasCompactSupport (divergence f) := by
  rw [divergence_coordinate_sum f hf]
  have hpart (i : Fin 3) : HasCompactSupport (∂[i] (fun y ↦ f y i)) :=
    (hc.comp_left (g := fun v : ℝ^3 ↦ v i) rfl).partialDeriv i
  simp only [Fin.sum_univ_three]
  change HasCompactSupport ((∂[0] (fun y ↦ f y 0)) +
    (∂[1] (fun y ↦ f y 1)) + (∂[2] (fun y ↦ f y 2)))
  exact ((hpart 0).add (hpart 1)).add (hpart 2)

/-- The curl commutes with the vector Laplacian. -/
theorem laplacian_vectorCurl (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) :
    Δ (vectorCurl f) = vectorCurl (Δ f) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun y ↦ f y i) := (contDiff_piLp 2).mp hf i
  have heq (i : Fin 3) : (fun y ↦ (Δ f y) i) = Δ (fun y ↦ f y i) :=
    funext fun y ↦ vector_laplacian_coordinate f hf y i
  funext x
  ext i
  rw [vector_laplacian_coordinate _ (vectorCurl_smooth f hf)]
  change Δ (partialDeriv (i+1) (fun y ↦ f y (i+2)) - partialDeriv (i+2) (fun y ↦ f y (i+1))) x =
    partialDeriv (i+1) (fun y ↦ (Δ f y) (i+2)) x - partialDeriv (i+2) (fun y ↦ (Δ f y) (i+1)) x
  rw [((contDiff_top_partialDeriv (i := (i+1)) (hc (i+2))).of_le (by simp)).contDiffAt.laplacian_sub
    ((contDiff_top_partialDeriv (i := (i+2)) (hc (i+1))).of_le (by simp)).contDiffAt]
  simp only [← InnerProductSpace.partialDeriv_laplacian _ ((hc _).of_le (by simp)), heq]

end EulerMeanVectorIdentities
