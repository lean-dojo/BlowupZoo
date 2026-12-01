/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsPointwiseProduct
import PDE.Analysis.Complex.Exponential
import PDE.Analysis.Complex.Numbers

/-!
# Harmonic expansion of the gradient and the vorticity of a once differentiable profile

If a model profile is a finite sum of harmonics in time and in the angle about the axis, so are its
gradient and its vorticity, even when it has only one continuous derivative.
`Breakdown.CoerciveWeak.Internal.OnceExpansion.gradW_expansion_once` writes the rotated gradient at
`(σ + τ, R_φ y)` as the gradient of the mean field plus phases times the modes of the gradient. It
assumes a periodic profile with bounded gradient and a symmetric set of harmonics.
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsStretch` uses it, and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsTransport` uses the same expansion for the
vorticity.

## Motivation

Admissible weights ask that the model profile is a finite sum of harmonics in time and in the
angle about the axis. The vorticity estimate needs the same expansion for the gradient and
the vorticity of the model along time shifts and rotations. With a profile that has two
derivatives this was done before; here the profile is only once continuously differentiable.
The module serves the vorticity estimate in the coercive estimate of an extended certificate
(question `unforced`).

## The idea

A mode of `W` is an integral over a time shift `τ` in a period and a rotation angle `φ`.
When `W` is continuously differentiable in `(σ, y)` with bounded gradient, one may
differentiate under the integral: the mode is differentiable in `y`, and its derivative is
the mode of the gradient. Differentiating the finite expansion of `W` term by term, and
using that the expansion at the shifted and rotated point multiplies the mode `α` by the
phase `e^{i (2π α₁ τ + α₂ φ)}`, gives the expansion of the rotated gradient
`R_{-φ} ∇W(σ + τ, R_φ y) R_φ`. The curl of the gradient gives the expansion of the
vorticity. The mode zero is the gradient, or the vorticity, of the mean field.

## Main results

* **all** `Breakdown.CoerciveWeak.Internal.OnceExpansion.gradW_expansion_once`: let `W` be
  continuously differentiable in `(σ, y)`, periodic, with bounded gradient, equal to the real
  part of its mode zero plus the real parts of its modes in a finite set `s` with `-s = s`.
  Then the rotated gradient at `(σ + τ, R_φ y)` is the gradient of the mean field at `y` plus
  the sum over `α` in `s` of the phase times the mode `α` of the gradient at `(σ, y)`.
* **all** `Breakdown.CoerciveWeak.Internal.OnceExpansion.vortW_expansion_once`: under the same
  hypotheses, the same expansion for the rotated vorticity, with the curl of the modes of the
  gradient.
* **all** `Breakdown.CoerciveWeak.Internal.OnceExpansion.grad_expansion_once`: the expansion
  of the rotated gradient in real form, without the symmetry of `s`.
* **all** `Breakdown.CoerciveWeak.Internal.OnceExpansion.modeVel_hasFDerivAt_of_once`: each
  component of a mode of `W` is differentiable in `y`, and its derivative in the direction
  `eⱼ` is the corresponding entry of the mode of the gradient.
* **all** `Breakdown.CoerciveWeak.Internal.OnceExpansion.meanField_fderiv_apply_once`: the
  gradient of the mean field is the real part of the mode zero of the gradient.

And 6 further lemmas on the integrand of a mode.

## Relations

The module uses the pointwise products of
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsPointwiseProduct`. Its expansions are used by
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsOrbitSecondDeriv`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsTransport` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsStretch`.

## What stays open

Nothing beyond the hypotheses. That the model is a finite sum of harmonics is a condition of
admissible weights, which a certificate supplies.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.OnceExpansion

open Filter Coercive Coercive.Internal.MuSmooth Coercive.Internal.ModeRotation Coercive.ModeDerivative.Internal
  Coercive.CurlWeight.Internal.TestModes Coercive.Internal.SmoothPieceEpsCore

/-- For `W` continuously differentiable in `(σ, y)` with bounded gradient, each component of a mode
of `W` is differentiable in `y`. The derivative of `fun x => modeVel ι W σ x l` at `y` in the
direction `eⱼ` is `modeGrad ι (gradField W) σ y (l, j)`, the entry `(l, j)` of the mode of the
gradient. -/
theorem modeVel_hasFDerivAt_of_once {W : ℝ → Space → Space} (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    {B : ℝ} (hB : ∀ s y, ‖fderiv ℝ (W s) y‖ ≤ B) (ι : ℤ × ℤ) (σ : ℝ) (l : Fin 3) (y : Space) :
    ∃ L : Space →L[ℝ] ℂ, HasFDerivAt (fun x => modeVel ι W σ x l) L y ∧
      ∀ j, L (unitVector j) = modeGrad ι (gradField W) σ y (l, j) := by
  have hbound : ∀ᵐ p ∂boxMeasure, ∀ x ∈ (Set.univ : Set Space),
      ‖modeTestIntegrandDeriv W ι σ l x p‖ ≤ B :=
    Filter.Eventually.of_forall fun p x _ => (norm_modeTestIntegrandDeriv_le ι σ l x p).trans (hB _ _)
  refine ⟨(1 / (2 * Real.pi) : ℂ) • ∫ p, modeTestIntegrandDeriv W ι σ l y p ∂boxMeasure, ?_, ?_⟩
  · have hfun : (fun x => modeVel ι W σ x l) =
        fun x => (1 / (2 * Real.pi) : ℂ) * ∫ p, modeTestIntegrand W ι σ l x p ∂boxMeasure := by
      funext x
      exact Coercive.CurlWeight.Internal.TestModes.modeVel_eq_box_of hW ι σ l x
    rw [hfun]
    have hI := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := boxMeasure) (x₀ := y)
      (F := fun x p => modeTestIntegrand W ι σ l x p) (F' := fun x p => modeTestIntegrandDeriv W ι σ l x p)
      (bound := fun _ => B) Filter.univ_mem
      (Filter.Eventually.of_forall fun x => (Coercive.CurlWeight.Internal.TestModes.continuous_integrand_of hW ι σ l x).aestronglyMeasurable)
      (Coercive.Internal.ModeRotation.integrable_box_of_continuous (Coercive.CurlWeight.Internal.TestModes.continuous_integrand_of hW ι σ l y))
      (Coercive.CurlWeight.Internal.TestModes.continuous_integrandDeriv_of hW ι σ l y).aestronglyMeasurable hbound
      (Coercive.Internal.ModeRotation.integrable_box_of_continuous continuous_const)
      (Filter.Eventually.of_forall fun p x _ => Coercive.CurlWeight.Internal.TestModes.hasFDerivAt_integrand_of hW ι σ l x p)
    exact hI.const_mul _
  · intro j
    have hint := Coercive.Internal.ModeRotation.integrable_box_of_continuous (Coercive.CurlWeight.Internal.TestModes.continuous_integrandDeriv_of hW ι σ l y)
    rw [smul_apply, ContinuousLinearMap.integral_apply hint, smul_eq_mul]
    unfold modeGrad
    rw [modeAverage_eq]
    congr 1
    rw [iter_eq_prod (fun τ φ => expFactor ι τ φ * ((axialRot (-φ) (gradField W (σ + τ) (axialRot φ y)
      (axialRot φ (unitVector (l, j).2))) (l, j).1 : ℝ) : ℂ))]
    · congr 1
      funext p
      simp [modeTestIntegrandDeriv, rotConj_apply, gradField]
    · refine (hint.apply_continuousLinearMap (unitVector j)).congr (Filter.Eventually.of_forall fun p => ?_)
      simp [modeTestIntegrandDeriv, rotConj_apply, gradField]


theorem slice_differentiable_of_once {W : ℝ → Space → Space} (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    (s : ℝ) : Differentiable ℝ (W s) :=
  ((hW.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) : Differentiable ℝ (fun y => W s y))

/-- The rotated gradient of `W` at `(σ + τ, R_φ y)` is a sum of real parts of phases times modes of
the gradient at `(σ, y)`. Its entry `(i, j)` is `(modeGrad (0, 0) (gradField W) σ y (i, j)).re` plus
the sum over `α` in `s` of the real part of `exp(i (2π α.1 τ + α.2 φ)) * modeGrad α (gradField W) σ
y (i, j)`. Here `W` is continuously differentiable in `(σ, y)`, periodic, with bounded gradient, and
equal to the real part of its mode zero plus the real parts of its modes in the finite set `s`,
which need not satisfy `-s = s`. -/
theorem grad_expansion_once {W : ℝ → Space → Space} (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    {B : ℝ} (hB : ∀ s y, ‖fderiv ℝ (W s) y‖ ≤ B) (hWp : IsTimePeriodic W) (s : Finset (ℤ × ℤ))
    (hh : ∀ σ y i, W σ y i = (modeVel (0, 0) W σ y i).re + ∑ α ∈ s, (modeVel α W σ y i).re)
    (σ τ φ : ℝ) (y : Space) (i j : Fin 3) :
    axialRot (-φ) (fderiv ℝ (W (σ + τ)) (axialRot φ y) (axialRot φ (unitVector j))) i
      = (modeGrad (0, 0) (gradField W) σ y (i, j)).re
        + ∑ α ∈ s, (Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I)
          * modeGrad α (gradField W) σ y (i, j)).re := by
  have hRot := axialRotationHolds_proof
  set Rp : Space →L[ℝ] Space := ((rotIso hRot φ).toContinuousLinearEquiv : Space →L[ℝ] Space)
  set Rm : Space →L[ℝ] Space := ((rotIso hRot φ).symm.toContinuousLinearEquiv : Space →L[ℝ] Space)
  have hRp : ∀ x, Rp x = axialRot φ x := fun x => rotIso_apply hRot φ x
  have hRm : ∀ x, Rm x = axialRot (-φ) x := fun x => rotIso_symm_apply hRot φ x
  set c : ℤ × ℤ → ℂ := fun α => Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I)
  have hf : HasFDerivAt (fun x => axialRot (-φ) (W (σ + τ) (axialRot φ x)) i)
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (Rm.comp ((fderiv ℝ (W (σ + τ)) (Rp y)).comp Rp))) y := by
    have h1 : HasFDerivAt (fun x => W (σ + τ) (Rp x)) ((fderiv ℝ (W (σ + τ)) (Rp y)).comp Rp) y :=
      ((slice_differentiable_of_once hW (σ + τ)) (Rp y)).hasFDerivAt.comp y Rp.hasFDerivAt
    have h2 := (Rm.hasFDerivAt (x := W (σ + τ) (Rp y))).comp y h1
    have h3 := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp y h2
    have hfun : (fun x => axialRot (-φ) (W (σ + τ) (axialRot φ x)) i)
        = (⇑(EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘ ⇑Rm ∘ fun x => W (σ + τ) (Rp x)) := by
      funext x
      simp only [Function.comp, hRp, hRm]
      rfl
    rw [hfun]
    exact h3
  choose L hL hLe using fun α => modeVel_hasFDerivAt_of_once hW hB α σ i y
  have hg : HasFDerivAt (fun x => (modeVel (0, 0) W σ x i).re
        + ∑ α ∈ s, (c α * modeVel α W σ x i).re)
      (Complex.reCLM.comp (L (0, 0)) + ∑ α ∈ s, Complex.reCLM.comp (c α • L α)) y := by
    refine (Complex.reCLM.hasFDerivAt.comp y (hL (0, 0))).add ?_
    refine HasFDerivAt.fun_sum fun α _ => ?_
    exact Complex.reCLM.hasFDerivAt.comp y ((hL α).const_mul (c α))
  have heq : (fun x => axialRot (-φ) (W (σ + τ) (axialRot φ x)) i)
      = fun x => (modeVel (0, 0) W σ x i).re + ∑ α ∈ s, (c α * modeVel α W σ x i).re :=
    funext fun x => rot_field_expansion hW.continuous hWp s hh σ τ φ x i
  rw [heq] at hf
  have hu := congrArg (fun T : Space →L[ℝ] ℝ => T (unitVector j)) (hf.unique hg)
  simp only [ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, Complex.reCLM_apply, smul_eq_mul, hLe] at hu
  rw [← hu]
  simp only [hRp, hRm]
  rfl

/-- The gradient of the mean field of `W` is the real part of the mode zero of the gradient of `W`.
That is, `fderiv ℝ (meanField W) y (unitVector j) i = (modeGrad (0, 0) (gradField W) σ y (i, j)).re`
for every `σ`. Here `W` is continuously differentiable in `(σ, y)`, periodic, with bounded gradient.
-/
theorem meanField_fderiv_apply_once {W : ℝ → Space → Space} (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    {B : ℝ} (hB : ∀ s y, ‖fderiv ℝ (W s) y‖ ≤ B) (hWp : IsTimePeriodic W) (σ : ℝ) (y : Space) (i j : Fin 3) :
    fderiv ℝ (meanField W) y (unitVector j) i = (modeGrad (0, 0) (gradField W) σ y (i, j)).re := by
  have hm : meanField W = fun x => ∑ k : Fin 3, (modeVel (0, 0) W σ x k).re • unitVector k := by
    funext x
    unfold meanField
    simp_rw [modeVel_mean_shift hWp σ x]
  choose L hL hLe using fun k => modeVel_hasFDerivAt_of_once hW hB (0, 0) σ k y
  have hd : HasFDerivAt (meanField W)
      (∑ k : Fin 3, (Complex.reCLM.comp (L k)).smulRight (unitVector k)) y := by
    rw [hm]
    exact HasFDerivAt.fun_sum fun k _ => (Complex.reCLM.hasFDerivAt.comp y (hL k)).smul_const (unitVector k)
  rw [hd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hLe]
  exact sum_unit_apply (fun k => (modeGrad (0, 0) (gradField W) σ y (k, j)).re) i

/-- The rotated gradient of `W` at `(σ + τ, R_φ y)` is the gradient of the mean field at `y` plus a
sum of phases times modes of the gradient at `(σ, y)`. The sum runs over `α` in a finite set `s`
with `-s = s`, the phase is `exp(i (2π α.1 τ + α.2 φ))` and the mode is
`modeGrad α (gradField W) σ y`. Here `W` is continuously differentiable in `(σ, y)`, periodic, with
bounded gradient, and equal to the real part of its mode zero plus the real parts of its modes in
`s`. -/
theorem gradW_expansion_once {W : ℝ → Space → Space} (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    {B : ℝ} (hB : ∀ s y, ‖fderiv ℝ (W s) y‖ ≤ B) (hWp : IsTimePeriodic W) (s : Finset (ℤ × ℤ))
    (hs : ∀ α ∈ s, -α ∈ s)
    (hh : ∀ σ y i, W σ y i = (modeVel (0, 0) W σ y i).re + ∑ α ∈ s, (modeVel α W σ y i).re)
    (σ τ φ : ℝ) (y : Space) (i j : Fin 3) :
    ((axialRot (-φ) (fderiv ℝ (W (σ + τ)) (axialRot φ y) (axialRot φ (unitVector j))) i : ℝ) : ℂ)
      = ((fderiv ℝ (meanField W) y (unitVector j) i : ℝ) : ℂ)
        + ∑ α ∈ s, Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I)
          * modeGrad α (gradField W) σ y (i, j) := by
  rw [grad_expansion_once hW hB hWp s hh σ τ φ y i j, Complex.ofReal_add]
  congr 1
  · rw [meanField_fderiv_apply_once hW hB hWp σ y i j]
  · exact ofReal_sum_re_eq_sum_of_conj s hs _ fun α => by rw [exp_neg_index_eq_conj_exp, modeGrad_neg, map_mul]

/-- The rotated vorticity of `W` at `(σ + τ, R_φ y)` is the curl of the mean field at `y` plus a sum
of phases times curls of modes of the gradient at `(σ, y)`. The sum runs over `α` in a finite set
`s` with `-s = s`, the phase is `exp(i (2π α.1 τ + α.2 φ))` and the curl is
`curlOfGrad (modeGrad α (gradField W) σ y)`. Here `W` is continuously differentiable in `(σ, y)`,
periodic, with bounded gradient, and equal to the real part of its mode zero plus the real parts of
its modes in `s`. -/
theorem vortW_expansion_once {W : ℝ → Space → Space} (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2))
    {B : ℝ} (hB : ∀ s y, ‖fderiv ℝ (W s) y‖ ≤ B) (hWp : IsTimePeriodic W) (s : Finset (ℤ × ℤ))
    (hs : ∀ α ∈ s, -α ∈ s)
    (hh : ∀ σ y i, W σ y i = (modeVel (0, 0) W σ y i).re + ∑ α ∈ s, (modeVel α W σ y i).re)
    (σ τ φ : ℝ) (y : Space) (j : Fin 3) :
    ((axialRot (-φ) (vortField W (σ + τ) (axialRot φ y)) j : ℝ) : ℂ)
      = ((curlVec (fderiv ℝ (meanField W) y) j : ℝ) : ℂ)
        + ∑ α ∈ s, Complex.exp (((2 * Real.pi * α.1 * τ + α.2 * φ : ℝ) : ℂ) * Complex.I)
          * curlOfGrad (modeGrad α (gradField W) σ y) j := by
  unfold vortField
  rw [← curlVec_conj φ _ j, curlVec_apply]
  push_cast
  simp_rw [gradW_expansion_once hW hB hWp s hs hh σ τ φ y]
  unfold curlOfGrad
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  simp only [Fin.sum_univ_three, Finset.sum_add_distrib]
  simp only [mul_left_comm]
  push_cast
  rfl


end Internal.OnceExpansion

end CoerciveWeak

end Breakdown
