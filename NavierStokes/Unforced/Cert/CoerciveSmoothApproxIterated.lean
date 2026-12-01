/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothApproxDerivative
public import NavierStokes.Unforced.Cert.CoerciveSmoothApproxPeriodBound

/-!
# Bounds for the higher derivatives of a convolution

Derivatives of a convolution `ψ * f` fall on the kernel, so the derivative of order `k` at a point
is bounded by a convolution of norms.
`Breakdown.Coercive.Internal.SmoothApprox.norm_iteratedFDeriv_convolution_le` is the bound
`‖Dᵏ(ψ * f)(x)‖ ≤ ∫ ‖Dᵏψ(t)‖ ‖f(x − t)‖ dt`, for a locally integrable `f` on `ℝ × ℝ³`, a smooth `ψ`
of compact support and a bilinear pairing of norm at most one.
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxClass` and
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxClassTransport` use it for the `L²` bounds of a
mollified perturbation.

## Motivation

A smooth perturbation needs all space derivatives of the mollified field, of its time
derivative and of its transport part to be square integrable over a period. This module
bounds the derivative of order `k` of a convolution at a point by a convolution of norms,
which the `L²` bound over a period then controls. It serves the smooth approximation in the
coercive estimate of a certificate (question `unforced`). The chains coercive and cell reach
it.

## The idea

Derivatives of `ψ * f` fall on the kernel `ψ`. By induction on `k`, for a smooth kernel of
compact support and a bilinear pairing of norm at most one,
`‖Dᵏ(ψ * f)(x)‖ ≤ ∫ ‖Dᵏψ(t)‖ ‖f(x − t)‖ dt`. The derivative of order `k` of a time slice
`y ↦ h(σ, y)` is the full derivative of `h` applied to space directions, so its norm is not
larger. The module also gives the derivative of a mollified field as one linear map: it is
the convolution of the kernel with the weak gradient.

## Main results

* **general lemma** `Breakdown.Coercive.Internal.SmoothApprox.norm_iteratedFDeriv_convolution_le`:
  for a locally integrable `f` on `ℝ × ℝ³`, every `k`, every smooth `ψ` of compact support and every
  continuous bilinear pairing `L` with `‖L‖ ≤ 1`, `‖Dᵏ(ψ * f)(x)‖ ≤ ∫ ‖Dᵏψ(t)‖ ‖f(x − t)‖ dt` at
  every `x`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothApprox.norm_iteratedFDeriv_slice_le`: for a
  smooth `h` on `ℝ × ℝ³`, `‖Dᵏ(y ↦ h(σ, y))(y)‖ ≤ ‖Dᵏh(σ, y)‖`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothApprox.mollify_fderiv_clm`: if `f` and `F`
  are locally integrable and `F(s)` is the weak gradient of `f(s)` for almost every `s`, then the
  derivative of `mollify n f σ` is `y ↦ (κ_n * F)(σ, y)`.

## Relations

The module uses `Breakdown.Coercive.Internal.SmoothApprox.mollify_partial` of
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxDerivative`. The two bounds are used in
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxClass` and
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxClassTransport`. The derivative formula is
used in `NavierStokes.Unforced.Cert.CoerciveSmoothApproxLimits` and in
`NavierStokes.Unforced.CertCell.ActuatorPairingGradientDensity`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology Convolution
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothApprox

/-- For a locally integrable `f` on `ℝ × ℝ³` and a smooth `ψ` of compact support,
`‖Dᵏ(ψ * f)(x)‖ ≤ ∫ ‖Dᵏψ(t)‖ ‖f(x − t)‖ dt` at every `x`, for every `k`. The convolution is taken
with a continuous bilinear pairing `L` with `‖L‖ ≤ 1`. -/
theorem norm_iteratedFDeriv_convolution_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Space → E} (hf : LocallyIntegrable f volume) (k : ℕ) :
    ∀ {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
      [NormedSpace ℝ F'] [CompleteSpace F'] (ψ : ℝ × Space → E')
      (L : E' →L[ℝ] E →L[ℝ] F'), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ‖L‖ ≤ 1 → ∀ x,
      ‖iteratedFDeriv ℝ k (ψ ⋆[L, volume] f) x‖ ≤ ∫ t, ‖iteratedFDeriv ℝ k ψ t‖ * ‖f (x - t)‖ := by
  have := prodVolume_addInvariant
  induction k with
  | zero =>
    intro E' F' _ _ _ _ _ ψ L hψ hc hL x
    rw [norm_iteratedFDeriv_zero, convolution_def]
    have hex := (hc.norm.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hψ.continuous.norm hf) x
    refine norm_integral_le_of_norm_le (hex.norm.congr (Eventually.of_forall fun t => by
      simp [norm_smul])) (Eventually.of_forall fun t => ?_)
    rw [norm_iteratedFDeriv_zero]
    calc ‖L (ψ t) (f (x - t))‖ ≤ ‖L (ψ t)‖ * ‖f (x - t)‖ := (L (ψ t)).le_opNorm _
      _ ≤ ‖L‖ * ‖ψ t‖ * ‖f (x - t)‖ := by gcongr; exact L.le_opNorm _
      _ ≤ 1 * ‖ψ t‖ * ‖f (x - t)‖ := by gcongr
      _ = ‖ψ t‖ * ‖f (x - t)‖ := by ring
  | succ k ih =>
    intro E' F' _ _ _ _ _ ψ L hψ hc hL x
    have hd : fderiv ℝ (ψ ⋆[L, volume] f) = fderiv ℝ ψ ⋆[L.precompL (ℝ × Space), volume] f := by
      funext z
      exact (hc.hasFDerivAt_convolution_left L (hψ.of_le (by exact_mod_cast le_top)) hf z).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    refine (ih (fderiv ℝ ψ) (L.precompL (ℝ × Space)) (hψ.fderiv_right (by simp)) (hc.fderiv (𝕜 := ℝ))
      ((ContinuousLinearMap.norm_precompL_le (ℝ × Space) L).trans hL) x).trans (le_of_eq ?_)
    simp only [norm_iteratedFDeriv_fderiv]

/-- For a smooth `h` on `ℝ × ℝ³`, `‖Dᵏ(y ↦ h(σ, y))(y)‖ ≤ ‖Dᵏh(σ, y)‖`. -/
theorem norm_iteratedFDeriv_slice_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ × Space → F} (hh : ContDiff ℝ ∞ h) (k : ℕ) (σ : ℝ) (y : Space) :
    ‖iteratedFDeriv ℝ k (fun y => h (σ, y)) y‖ ≤ ‖iteratedFDeriv ℝ k h (σ, y)‖ := by
  have e : (fun y : Space => h (σ, y)) =
      (fun z => h ((σ, 0) + z)) ∘ (ContinuousLinearMap.inr ℝ ℝ Space) := by
    funext y
    simp
  have hs : ContDiff ℝ ∞ (fun z : ℝ × Space => h ((σ, 0) + z)) :=
    hh.comp (contDiff_const.add contDiff_id)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hs y (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hinr : ‖ContinuousLinearMap.inr ℝ ℝ Space‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp
  have hp : ∏ _i : Fin k, ‖ContinuousLinearMap.inr ℝ ℝ Space‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hinr
  have hxy : ((σ, 0) : ℝ × Space) + (ContinuousLinearMap.inr ℝ ℝ Space) y = (σ, y) := by simp
  rw [hxy]
  calc ‖iteratedFDeriv ℝ k h (σ, y)‖ * ∏ _i : Fin k, ‖ContinuousLinearMap.inr ℝ ℝ Space‖
      ≤ ‖iteratedFDeriv ℝ k h (σ, y)‖ * 1 := by gcongr
    _ = ‖iteratedFDeriv ℝ k h (σ, y)‖ := mul_one _

/-- The derivative in `y` of `mollify n f σ` is `y ↦ (κ_n * F)(σ, y)`, the mollification of the weak
gradient `F` of `f`. Here `f` and `F` are locally integrable on `ℝ × ℝ³`, `F(s)` is the weak
gradient of `f(s)` for almost every `s`, and `κ_n` is the kernel `kernel n`. -/
theorem mollify_fderiv_clm (n : ℕ) {f : ℝ → Space → Space} {F : ℝ → Space → (Space →L[ℝ] Space)}
    (hf : LocallyIntegrable (joint f) volume) (hF : LocallyIntegrable (joint F) volume)
    (hw : ∀ᵐ s, IsWeakGradient (f s) (F s)) (σ : ℝ) :
    fderiv ℝ (mollify n f σ) = fun y => (kernel n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] joint F) (σ, y) := by
  have := prodVolume_addInvariant
  funext y
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]
  have h1 := mollify_partial n hf hF hw i σ y
  simp only [unitVector] at h1
  rw [h1]
  have hex := ((kernel_hasCompactSupport n).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (kernel_contDiff n).continuous hF) (σ, y)
  rw [convolution_def, ContinuousLinearMap.integral_apply hex]
  simp [mollify, convolution_def, joint]

end Internal.SmoothApprox

end Coercive

end Breakdown
