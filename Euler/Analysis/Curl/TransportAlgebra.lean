/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import PDE.Analysis.Calculus.Gradient

public import Euler.Mean.Solenoidal.VectorIdentities

/-!
# Curl of the Euler nonlinearity

For smooth fields on ℝ³, the curl of the convection term is `curl((u · ∇)u) = (u · ∇)ω - (ω · ∇)u +
(div u) ω` with `ω = curl u`, and the divergence term drops for divergence-free `u`. Gradients are
curl free, so the pressure disappears and the curl of the Euler right-hand side is the vorticity
transport and stretching term. This is the vorticity equation behind the vorticity assertion of
Theorem 1.1 in §6.3. Smoothness, symmetry of mixed partials, and the difference and product rules
for partial derivatives are LeanPDE's `partialDeriv` lemmas.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3 and Theorem 1.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace Euler.ComparatorCurlTransport

open PDE (partialDeriv)
open InnerProductSpace EulerSmoothLimit EulerVectorCalculus EulerMeanCutoffCurl
  EulerMeanVectorIdentities EulerMeanBoundary
open scoped ContDiff Gradient
open PDE (contDiff_top_partialDeriv fderiv_apply_eq_sum_smul_partialDeriv
    gradient_apply_eq_partialDeriv partialDeriv_apply partialDeriv_mul
    partialDeriv_partialDeriv_comm partialDeriv_sub partialDeriv_sum)

/-- Coordinate expansion `(Df(x) v)ᵢ = Σⱼ vⱼ ∂ⱼ fᵢ(x)`. -/
private theorem fderiv_apply_coordinate_sum (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f)
    (x v : ℝ^3) (i : Fin 3) :
    (fderiv ℝ f x v) i =
      ∑ j : Fin 3, v j * ∂[j] (fun y ↦ f y i) x := by
  rw [fderiv_apply_eq_sum_smul_partialDeriv]
  simp [partialDeriv_apply _ i (hf.differentiable (by simp) x)]

/-- Curl of the material convection term, including the compressible correction. -/
private theorem vectorCurl_convection (u : ℝ^3 → ℝ^3) (hu : ContDiff ℝ ∞ u) (x : ℝ^3) :
    vectorCurl (fun y ↦ fderiv ℝ u y (u y)) x =
      fderiv ℝ (vectorCurl u) x (u x) - fderiv ℝ u x (vectorCurl u x) +
        divergence u x • vectorCurl u x := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun y ↦ u y i) := (contDiff_piLp 2).mp hu i
  have hp (i j : Fin 3) : ContDiff ℝ ∞ (∂[j] (fun y ↦ u y i)) :=
    contDiff_top_partialDeriv (i := j) (hc i)
  have hconv (i : Fin 3) :
      (fun y ↦ (fderiv ℝ u y (u y)) i) =
        fun y ↦ ∑ j : Fin 3, u y j * ∂[j] (fun z ↦ u z i) y := by
    funext y
    exact fderiv_apply_coordinate_sum u hu y (u y) i
  have hconvpart (i k : Fin 3) :
      ∂[k] (fun y ↦ (fderiv ℝ u y (u y)) i) x = ∑ j : Fin 3,
          (∂[j] (fun y ↦ u y i) x * ∂[k] (fun y ↦ u y j) x +
          u x j * ∂[k] ∂[j] (fun y ↦ u y i) x) := by
    rw [hconv i, partialDeriv_sum _ (fun j _ ↦ ((hc j).mul (hp i j)).differentiable (by simp) x)]
    apply Finset.sum_congr rfl
    intro j _
    rw [partialDeriv_mul ((hc j).differentiable (by simp) x)
      ((hp i j).differentiable (by simp) x)]
    ring
  have hcurlpart (i k : Fin 3) :
      ∂[k] (fun y ↦ vectorCurl u y i) x =
        ∂[k] (partialDeriv (i + 1) (fun y ↦ u y (i + 2))) x -
        ∂[k] (partialDeriv (i + 2) (fun y ↦ u y (i + 1))) x := by
    simp only [vectorCurl, curl_apply]
    exact partialDeriv_sub ((hp _ _).differentiable (by simp) x)
      ((hp _ _).differentiable (by simp) x)
  have hcomm01 (a : Fin 3) :
      ∂[1] ∂[0] (fun y ↦ u y a) x = ∂[0] ∂[1] (fun y ↦ u y a) x :=
    partialDeriv_partialDeriv_comm 1 0 ((hc a).of_le (by simp)) x
  have hcomm02 (a : Fin 3) :
      ∂[2] ∂[0] (fun y ↦ u y a) x = ∂[0] ∂[2] (fun y ↦ u y a) x :=
    partialDeriv_partialDeriv_comm 2 0 ((hc a).of_le (by simp)) x
  have hcomm12 (a : Fin 3) :
      ∂[2] ∂[1] (fun y ↦ u y a) x = ∂[1] ∂[2] (fun y ↦ u y a) x :=
    partialDeriv_partialDeriv_comm 2 1 ((hc a).of_le (by simp)) x
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_apply_coordinate_sum (vectorCurl u) (vectorCurl_smooth u hu) x (u x) i,
    fderiv_apply_coordinate_sum u hu x (vectorCurl u x) i]
  simp only [hcurlpart, divergence_coordinate_sum u hu]
  conv_lhs => simp only [vectorCurl, curl_apply]
  rw [hconvpart, hconvpart]
  simp only [vectorCurl, curl_apply]
  fin_cases i <;>
    norm_num [Fin.sum_univ_three, Fin.add_def] <;>
    simp only [hcomm01, hcomm02, hcomm12] <;> ring!

/-- The form of curl transport used for incompressible Euler. -/
private theorem vectorCurl_convection_of_divergence_zero (u : ℝ^3 → ℝ^3)
    (hu : ContDiff ℝ ∞ u) (x : ℝ^3) (hdiv : divergence u x = 0) :
    vectorCurl (fun y ↦ fderiv ℝ u y (u y)) x =
      fderiv ℝ (vectorCurl u) x (u x) - fderiv ℝ u x (vectorCurl u x) := by
  simpa only [hdiv, zero_smul, add_zero] using vectorCurl_convection u hu x

/-- Ordinary gradients have zero ordinary curl. -/
private theorem vectorCurl_gradient_zero (p : ℝ^3 → ℝ) (hp : ContDiff ℝ ∞ p) (x : ℝ^3) :
    vectorCurl (∇ p) x = 0 := by
  ext i
  simp only [vectorCurl, curl_apply, gradient_apply_eq_partialDeriv, PiLp.zero_apply]
  exact sub_eq_zero.mpr (partialDeriv_partialDeriv_comm (i + 1) (i + 2) (hp.of_le (by simp)) x)

/-- The curl is odd: `curl(-f) = -curl f`. -/
private theorem vectorCurl_neg (f : ℝ^3 → ℝ^3) (hf : Differentiable ℝ f) :
    vectorCurl (-f) = -vectorCurl f := by
  simpa only [neg_one_smul] using vectorCurl_smul (-1) f hf

/-- The curl is additive on differentiable fields. -/
private theorem vectorCurl_sub (f g : ℝ^3 → ℝ^3)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    vectorCurl (f - g) = vectorCurl f - vectorCurl g := by
  rw [sub_eq_add_neg, vectorCurl_add f (-g) hf hg.neg, vectorCurl_neg g hg,
    sub_eq_add_neg]

/-- Taking curl removes pressure and gives the Euler vorticity right-hand side. -/
theorem vectorCurl_euler_rhs (u : ℝ^3 → ℝ^3) (p : ℝ^3 → ℝ)
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (x : ℝ^3)
    (hdiv : divergence u x = 0) :
    vectorCurl (fun y ↦ -fderiv ℝ u y (u y) - ∇ p y) x =
      fderiv ℝ u x (vectorCurl u x) - fderiv ℝ (vectorCurl u) x (u x) := by
  have hc : Differentiable ℝ (fun y ↦ fderiv ℝ u y (u y)) :=
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply hu).differentiable (by simp)
  have hpg : Differentiable ℝ (∇ p) :=
    (PDE.Analysis.contDiff_top_gradient hp).differentiable (by simp)
  change vectorCurl (-(fun y ↦ fderiv ℝ u y (u y)) - ∇ p) x = _
  rw [vectorCurl_sub _ _ hc.neg hpg, vectorCurl_neg _ hc]
  simp only [Pi.sub_apply, Pi.neg_apply, vectorCurl_gradient_zero p hp x,
    vectorCurl_convection_of_divergence_zero u hu x hdiv, sub_zero, neg_sub]

end Euler.ComparatorCurlTransport
