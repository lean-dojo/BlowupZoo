/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import Euler.Analysis.Calculus.Spatial.Vector
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PDE.Analysis.Normed.PiLp.CompareExp
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The cutoff curl estimate

The pairing estimate (3.22) of §3.3 reads `‖ψ curl z‖_{Ḣ⁻¹} ≤ C (‖ψ‖∞ + ‖∇ψ‖₃) ‖z‖₂`. Dually it is
the bound `‖curl(ψ φ)‖₂ ≤ C (‖ψ‖∞ + ‖∇ψ‖₃) ‖∇φ‖₂` on tests, which follows from the product rule,
Hölder's inequality and the homogeneous Sobolev inequality `‖φ‖₆ ≤ C_S ‖∇φ‖₂`. The constant
`C = 6(1 + C_S)` depends on neither the cutoff nor the support radii. All norms use Lebesgue measure
on ℝ³. The bound `‖v‖ ≤ ∑ᵢ ‖vᵢ‖` is LeanPDE's `PiLp.norm_le_sum_norm`.

## Main definitions

* `vectorCurl`: the curl of a vector field.
* `cutoffCurlConstant`: the constant of (3.22).

## Main results

* `lpNorm_le_sobolevConstant_mul`: the homogeneous Sobolev inequality.
* `cutoff_curl_bound`: the pairing estimate (3.22) on tests.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanCutoffCurl

open PDE (partialDeriv)
open MeasureTheory EulerVectorCalculus PDE
open scoped ContDiff ENNReal NNReal Gradient

/-- The curl of a vector field on ℝ³, the coordinate curl applied pointwise. -/
@[expose] def vectorCurl (f : ℝ^3 → ℝ^3) : ℝ^3 → ℝ^3 :=
  curl (fun i x ↦ f x i)

/-- The constant `C_S` of the homogeneous Sobolev inequality `‖φ‖₆ ≤ C_S ‖Dφ‖₂` on ℝ³. -/
@[expose] def sobolevConstant : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℝ^3) 2

/-- The homogeneous Sobolev inequality `‖f‖₆ ≤ C_S ‖Df‖₂` for smooth compactly supported vector
fields on ℝ³. -/
private theorem lpNorm_le_sobolevConstant_mul (f : ℝ^3 → ℝ^3)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    lpNorm f 6 volume ≤ (sobolevConstant : ℝ) * lpNorm (fderiv ℝ f) 2 volume := by
  have hd : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).continuous
  have hdm : MemLp (fderiv ℝ f) 2 volume := hd.memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure ℝ^3)
    (hf.of_le (by simp) : ContDiff ℝ 1 f) hfc (p := 2) (p' := 6)
    (by norm_num) (by simp) (by norm_num)
  have hr := ENNReal.toReal_mono (by finiteness [hdm.eLpNorm_ne_top]) h
  simpa [ENNReal.toReal_mul, ENNReal.coe_toReal,
    toReal_eLpNorm, sobolevConstant] using hr

/-- Pointwise bound `|curl f(x)| ≤ 6 ‖Df(x)‖`. -/
private theorem norm_vectorCurl_le (f : ℝ^3 → ℝ^3) (x : ℝ^3)
    (hf : DifferentiableAt ℝ f x) :
    ‖vectorCurl f x‖ ≤ 6 * ‖fderiv ℝ f x‖ := by
  have hc (i j : Fin 3) :
      ‖∂[j] (fun y ↦ f y i) x‖ ≤ ‖fderiv ℝ f x‖ := by
    rw [← partialDeriv_apply j i hf]
    exact (PiLp.norm_apply_le _ i).trans (norm_partialDeriv_le_norm_fderiv j f x)
  calc
    ‖vectorCurl f x‖ ≤ ∑ i : Fin 3, ‖vectorCurl f x i‖ := PiLp.norm_le_sum_norm _
    _ ≤ ∑ _i : Fin 3, (2 * ‖fderiv ℝ f x‖) := by
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sub_le _ _).trans (by linarith [hc (i+2) (i+1), hc (i+1) (i+2)])
    _ = 6 * ‖fderiv ℝ f x‖ := by simp; ring

/-- Pointwise product-rule bound `|curl(ψ φ)| ≤ 6 (|ψ| ‖Dφ‖ + ‖Dψ‖ |φ|)`. -/
private theorem norm_cutoff_curl_le (ψ : ℝ^3 → ℝ) (φ : ℝ^3 → ℝ^3) (x : ℝ^3)
    (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) :
    ‖vectorCurl (fun y ↦ ψ y • φ y) x‖ ≤
      6 * (‖ψ x‖ * ‖fderiv ℝ φ x‖ + ‖fderiv ℝ ψ x‖ * ‖φ x‖) := by
  refine (norm_vectorCurl_le _ x (hψ.smul hφ)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [fderiv_smul hψ hφ]
  simpa only [norm_smul, ContinuousLinearMap.norm_smulRight_apply] using
    norm_add_le (ψ x • fderiv ℝ φ x) ((fderiv ℝ ψ x).smulRight (φ x))

/-- Hölder's inequality for the product of the pointwise norms, in real-valued Lp norms. -/
theorem lpNorm_norm_mul_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ^3 → E} {g : ℝ^3 → F} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    lpNorm (fun x ↦ ‖f x‖ * ‖g x‖) r volume ≤ lpNorm f p volume * lpNorm g q volume := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := r)
    (fun (a : E) (b : F) ↦ ‖a‖ * ‖b‖) 1 (by fun_prop)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp)
  have hr := ENNReal.toReal_mono (by finiteness [hf.eLpNorm_ne_top, hg.eLpNorm_ne_top]) h
  simpa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_one, one_mul,
    toReal_eLpNorm] using hr

/-- Smooth compactly supported vector fields have square-integrable curl. -/
theorem vectorCurl_memLp (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : MemLp (vectorCurl f) 2 volume := by
  have hd : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).continuous
  have hdm : MemLp (fderiv ℝ f) 2 volume := hd.memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have hc : ContDiff ℝ ∞ (vectorCurl f) :=
    contDiff_curl _ ((contDiff_piLp 2).mp hf)
  exact hdm.of_le_mul hc.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦
      norm_vectorCurl_le f x ((hf.differentiable (by simp)).differentiableAt))

/-- L² bound `‖curl(ψ φ)‖₂ ≤ 6 (‖ψ‖∞ + C_S ‖Dψ‖₃) ‖Dφ‖₂`, from Hölder and the Sobolev inequality. -/
private theorem cutoff_curl_lpNorm_le (ψ : ℝ^3 → ℝ) (φ : ℝ^3 → ℝ^3)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    lpNorm (vectorCurl (fun x ↦ ψ x • φ x)) 2 volume ≤
      6 * (lpNorm ψ ∞ volume + (sobolevConstant : ℝ) * lpNorm (fderiv ℝ ψ) 3 volume) *
        lpNorm (fderiv ℝ φ) 2 volume := by
  let : ENNReal.HolderTriple 3 6 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add, ENNReal.toReal_inv]⟩
  have hψm : MemLp ψ ∞ volume := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hφm : MemLp φ 6 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hψd : MemLp (fderiv ℝ ψ) 3 volume :=
    (hψ.fderiv_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport (hψc.fderiv ℝ)
  have hφd : MemLp (fderiv ℝ φ) 2 volume :=
    (hφ.fderiv_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport (hφc.fderiv ℝ)
  let a : ℝ^3 → ℝ := fun x ↦ ‖ψ x‖ * ‖fderiv ℝ φ x‖
  let b : ℝ^3 → ℝ := fun x ↦ ‖fderiv ℝ ψ x‖ * ‖φ x‖
  have ha : MemLp a 2 volume := hψm.norm.fun_mul hφd.norm
  have hb : MemLp b 2 volume := hψd.norm.fun_mul hφm.norm
  have hg : MemLp (fun x ↦ 6 * (a x + b x)) 2 volume := (ha.add hb).const_mul 6
  calc
    lpNorm (vectorCurl (fun x ↦ ψ x • φ x)) 2 volume ≤
        lpNorm (fun x ↦ 6 * (a x + b x)) 2 volume :=
      lpNorm_mono_real hg (fun x ↦ norm_cutoff_curl_le ψ φ x
        ((hψ.differentiable (by simp)).differentiableAt)
        ((hφ.differentiable (by simp)).differentiableAt))
    _ = 6 * lpNorm (a + b) 2 volume := by
      simpa [Pi.add_apply] using lpNorm_fun_natCast_mul 6 (a + b) 2 volume
    _ ≤ 6 * (lpNorm a 2 volume + lpNorm b 2 volume) :=
      mul_le_mul_of_nonneg_left (lpNorm_add_le ha (by norm_num)) (by norm_num)
    _ ≤ 6 * (lpNorm ψ ∞ volume * lpNorm (fderiv ℝ φ) 2 volume +
        lpNorm (fderiv ℝ ψ) 3 volume * lpNorm φ 6 volume) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (lpNorm_norm_mul_le hψm hφd) (lpNorm_norm_mul_le hψd hφm)) (by norm_num)
    _ ≤ 6 * (lpNorm ψ ∞ volume * lpNorm (fderiv ℝ φ) 2 volume +
        lpNorm (fderiv ℝ ψ) 3 volume *
          ((sobolevConstant : ℝ) * lpNorm (fderiv ℝ φ) 2 volume)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (lpNorm_le_sobolevConstant_mul φ hφ hφc) lpNorm_nonneg)
    _ = 6 * (lpNorm ψ ∞ volume + (sobolevConstant : ℝ) * lpNorm (fderiv ℝ ψ) 3 volume) *
        lpNorm (fderiv ℝ φ) 2 volume := by ring

/-- The norm of a scalar gradient equals the norm of its Fréchet derivative. -/
private theorem norm_gradient_eq_fderiv (ψ : ℝ^3 → ℝ) (x : ℝ^3) :
    ‖∇ ψ x‖ = ‖fderiv ℝ ψ x‖ :=
  (InnerProductSpace.toDual ℝ ℝ^3).symm.norm_map _

/-- The L³ norm of the gradient of a smooth scalar function equals the L³ norm of its Fréchet
derivative. -/
theorem lpNorm_gradient_eq_fderiv (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    lpNorm (∇ ψ) 3 volume = lpNorm (fderiv ℝ ψ) 3 volume := by
  have hd : Continuous (fderiv ℝ ψ) := (hψ.fderiv_right (m := ∞) (by simp)).continuous
  have hg : Continuous (∇ ψ) := (InnerProductSpace.toDual ℝ ℝ^3).symm.continuous.comp hd
  rw [← lpNorm_norm hg.aestronglyMeasurable, ← lpNorm_norm hd.aestronglyMeasurable]
  congr 1
  funext x
  exact norm_gradient_eq_fderiv ψ x

/-- The constant `C = 6 (1 + C_S)` of the pairing estimate (3.22), which depends only on the
dimension. -/
def cutoffCurlConstant : ℝ := 6 * (1 + (sobolevConstant : ℝ))

/-- The cutoff curl constant is positive. -/
theorem cutoffCurlConstant_pos : 0 < cutoffCurlConstant := by cas

/-- The pairing estimate (3.22) on tests: `‖curl(ψ φ)‖₂ ≤ C (‖ψ‖∞ + ‖∇ψ‖₃) ‖Dφ‖₂`. -/
theorem cutoff_curl_bound (ψ : ℝ^3 → ℝ) (φ : ℝ^3 → ℝ^3)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    lpNorm (vectorCurl (fun x ↦ ψ x • φ x)) 2 volume ≤
      cutoffCurlConstant * (lpNorm ψ ∞ volume + lpNorm (∇ ψ) 3 volume) *
        lpNorm (fderiv ℝ φ) 2 volume := by
  rw [lpNorm_gradient_eq_fderiv ψ hψ]
  refine (cutoff_curl_lpNorm_le ψ φ hψ hψc hφ hφc).trans ?_
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  have ha : 0 ≤ lpNorm ψ ∞ volume := lpNorm_nonneg
  have hb : 0 ≤ lpNorm (fderiv ℝ ψ) 3 volume := lpNorm_nonneg
  have hc : 0 ≤ (sobolevConstant : ℝ) := NNReal.coe_nonneg _
  unfold cutoffCurlConstant
  nlinarith [mul_nonneg hc ha]

end EulerMeanCutoffCurl
