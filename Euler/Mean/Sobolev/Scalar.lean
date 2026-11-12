/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Embedding.Smooth
public import Euler.Mean.Harmonic.Regularity.Laplacian
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Scalar H² bounds on ℝ³

The interior harmonic estimate uses the scalar embedding `H² ⊂ L∞` on ℝ³ through the Fourier
transform. Pure second partial derivatives are written through the second Fréchet derivative, and
real L² norms are compared with complex ones, so the Fourier bound applies to the real functions
of the harmonic argument. The second derivative formula is LeanPDE's
`secondPartialDeriv_eq_iteratedFDeriv_apply`.

## Main results

* `scalar_pointwise_le_H2`: the pointwise `H²` bound for smooth compactly supported scalars.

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

open MeasureTheory InnerProductSpace Euler.Sobolev Euler.SmoothSobolev
open scoped ContDiff ENNReal SchwartzMap LineDeriv
open PDE

/-- The L² norm of a real function viewed as complex valued equals its real L² norm. -/
private theorem complex_eLpNorm_toReal (f : ℝ^3 → ℝ) (hf : AEStronglyMeasurable f volume) :
    (eLpNorm (fun x ↦ (f x : ℂ)) 2 volume).toReal = lpNorm f 2 volume := by
  have he : eLpNorm (fun x ↦ (f x : ℂ)) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf)
      hf (Filter.Eventually.of_forall fun x ↦ by simp)
  rw [he, toReal_eLpNorm]

/-- The embedding `H² ⊂ L∞` for a smooth compactly supported scalar on ℝ³: `|f x|` is bounded by
`‖f‖₂` and the L² norms of the pure second partial derivatives. -/
theorem scalar_pointwise_le_H2 (f : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : ℝ^3) :
    |f x| ≤ embeddingConstant 3 2 (by norm_num) *
      (lpNorm f 2 volume + (2 * Real.pi) ^ (-2 : ℤ) *
        ∑ i : Fin 3, lpNorm (∂[i] ∂[i] f) 2 volume) := by
  have hcF : HasCompactSupport (Complex.ofRealCLM ∘ f) :=
    hc.comp_left (g := Complex.ofRealCLM) (by simp)
  have hsF : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ f) := Complex.ofRealCLM.contDiff.comp hf
  let F : 𝓢(ℝ^3, ℂ) := hcF.toSchwartzMap hsF
  have hF (y : ℝ^3) : F y = (f y : ℂ) := rfl
  have hnorm : ‖F.toLp 2‖ = lpNorm f 2 volume := by
    rw [SchwartzMap.norm_toLp]
    change (eLpNorm (fun y ↦ (f y : ℂ)) 2 volume).toReal = _
    exact complex_eLpNorm_toReal f hf.continuous.aestronglyMeasurable
  have hder (i : Fin 3) (y : ℝ^3) :
      Euler.SobolevProducts.directional 3 2 (EuclideanSpace.single i 1) F y =
        (∂[i] ∂[i] f y : ℂ) := by
    rw [Euler.SobolevProducts.directional, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ 2 (Complex.ofRealCLM ∘ f) y
      (fun _ : Fin 2 ↦ EuclideanSpace.single i 1) = _
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
    rw [show (fun _ : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) = ![_, _] from
        funext fun j ↦ by fin_cases j <;> rfl,
      secondPartialDeriv_eq_iteratedFDeriv_apply i i (hf.contDiffAt.of_le (by simp))]
    rfl
  have hnormDer (i : Fin 3) :
      ‖(Euler.SobolevProducts.directional 3 2 (EuclideanSpace.single i 1) F).toLp 2‖ =
        lpNorm (∂[i] ∂[i] f) 2 volume := by
    rw [SchwartzMap.norm_toLp]
    have heq : (Euler.SobolevProducts.directional 3 2 (EuclideanSpace.single i 1) F : ℝ^3 → ℂ) =
        fun y ↦ (∂[i] ∂[i] f y : ℂ) := funext (hder i)
    rw [heq]
    exact complex_eLpNorm_toReal _
      (contDiff_top_partialDeriv (i := i)
        (contDiff_top_partialDeriv (i := i) hf)).continuous.aestronglyMeasurable
  have h := pointwise_le_L2_second_derivatives F x
  rw [hnorm, hF] at h
  simp_rw [hnormDer] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

/-- `‖f‖₂² = ∫ |f|²`. -/
theorem lpNorm_sq_eq_integral_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (f : ℝ^3 → V)
    (hf : MemLp f 2 volume) : (lpNorm f 2 volume) ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hn : ‖hf.toLp f‖ = lpNorm f 2 volume := by
    rw [Lp.norm_toLp, toReal_eLpNorm]
  rw [← hn, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

end EulerMeanHarmonic
