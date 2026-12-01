/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs
public import NavierStokes.Unforced.Cert.ExtendedCoerciveStatement
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import NavierStokes.Unforced.Space.Calculus

/-!
# A bounded weak gradient gives a Lipschitz bound

A continuous field `u` on `ℝ³` whose weak gradient `g` satisfies `‖g‖ ≤ K` everywhere is Lipschitz
with constant `3 K`. This is
`Breakdown.CoerciveWeak.Internal.WeakGradientSlope.slopeBound_of_weakGradient`, proved in full
generality by mollifying `u` and passing to the limit. For a model `W` with a weak second derivative
and constant `D`, `Breakdown.CoerciveWeak.Internal.WeakGradientSlope.fderiv_slopeBound` deduces that
`y ↦ ∇W(σ, y)` is Lipschitz with constant `9 D` at every time `σ`.
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsAeSecondDeriv` uses it and the bound `3 D` for
each column.

## Motivation

The gradient of the model profile of an extended certificate has a weak derivative `HW` with
`‖HW‖ ≤ D`. The vorticity estimate needs that the gradient is Lipschitz in space, so that it
is differentiable almost everywhere. This module proves the Lipschitz bound. It serves the
vorticity estimate in the coercive estimate of an extended certificate (question
`unforced`).

## The idea

Let `u` be a continuous field on `ℝ³` with weak gradient `g` and `‖g‖ ≤ K` everywhere.
Mollify `u` with a normalized bump `ρ`. The derivative of `ρ * u` is `(∇ρ) * u`, and by the
definition of the weak gradient, used with the test function `t ↦ ρ(x - t)`, its column `i`
is `∫ ρ(x - t) g(t) eᵢ dt`, of norm at most `K`. A linear map on `ℝ³` whose three columns
have norm at most `K` has norm at most `3 K`. So `ρ * u` is Lipschitz with constant `3 K`.
Bumps with radii that tend to zero give `ρ * u → u` at every point, and the Lipschitz bound
passes to the limit. Applied to each column of `∇W(σ, ·)`, and then to all three columns,
this gives the constants `3 D` and `9 D`.

## Main results

* **general lemma** `Breakdown.CoerciveWeak.Internal.WeakGradientSlope.slopeBound_of_weakGradient`:
  a continuous field `u` on `ℝ³` with weak gradient `g` and `‖g‖ ≤ K` everywhere is Lipschitz with
  constant `3 K`.
* **all** `Breakdown.CoerciveWeak.Internal.WeakGradientSlope.fderiv_slopeBound`: for a model
  with weak second derivative and constant `D`, the map `y ↦ ∇W(σ, y)` is Lipschitz with
  constant `9 D` at every time `σ`.
* **all** `Breakdown.CoerciveWeak.Internal.WeakGradientSlope.column_slopeBound`: each column
  `y ↦ ∇W(σ, y) eⱼ` is Lipschitz with constant `3 D`.
* **general lemma** `Breakdown.CoerciveWeak.Internal.WeakGradientSlope.mollify_slopeBound`: the
  mollified field `ρ * u` is Lipschitz with constant `3 K`.
* **general lemma** `Breakdown.CoerciveWeak.Internal.WeakGradientSlope.mollify_column`: the column
  `i` of the derivative of `ρ * u` at `x` is `∫ ρ(x - t) g(t) eᵢ dt`.
* **general lemma** `Breakdown.CoerciveWeak.Internal.WeakGradientSlope.opNorm_le_of_columns`: a
  linear map on `ℝ³` whose columns have norm at most `K` has norm at most `3 K`.

And 4 further lemmas.

## Relations

The module uses the weak gradient `Breakdown.IsWeakGradient` of
`NavierStokes.Unforced.Defs` and `Breakdown.CoerciveWeak.IsWeakSecondDerivState`. The bounds
are used by `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsAeSecondDeriv`. The module
`NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplitIncrement` proves a Lipschitz bound
of the same kind, with the constant `D`, from a local bound of the weak gradient.

## What stays open

Nothing: the first lemma holds for every continuous field on `ℝ³` with a bounded weak
gradient.
-/

@[expose] public section

open scoped ContDiff Convolution
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.WeakGradientSlope

/-- A linear map on `ℝ³` whose columns have norm at most `K` has norm at most `3 K`. -/
theorem opNorm_le_of_columns (A : Space →L[ℝ] Space) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i, ‖A (unitVector i)‖ ≤ K) : ‖A‖ ≤ 3 * K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hw : w = ∑ i, w i • unitVector i := by
    simpa [unitVector] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm
  calc ‖A w‖ = ‖∑ i, w i • A (unitVector i)‖ := by
        conv_lhs => rw [hw]
        simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖w i • A (unitVector i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖w‖ * K := Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le w i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = 3 * K * ‖w‖ := by simp; ring

section Mollify

variable {u : Space → Space} {g : Space → (Space →L[ℝ] Space)} {K : ℝ}

theorem mollify_hasFDerivAt (ρ : ContDiffBump (0 : Space)) (hu : LocallyIntegrable u) (x : Space) :
    HasFDerivAt (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ((fderiv ℝ (ρ.normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL Space, volume] u) x) x :=
  (ρ.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left _
    (ρ.contDiff_normed (μ := volume)) hu x

/-- For a continuous `u` with weak gradient `g` and a normalized bump `ρ`, the column `i` of
`(∇ρ) * u` at `x` is `∫ ρ(x - t) g(t) eᵢ dt`. Here `(∇ρ) * u` is the derivative of the mollified
field `ρ * u`. -/
theorem mollify_column (ρ : ContDiffBump (0 : Space)) (hu : Continuous u) (hg : IsWeakGradient u g)
    (x : Space) (i : Fin 3) :
    ((fderiv ℝ (ρ.normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL Space, volume] u) x)
        (unitVector i) = ∫ t, ρ.normed volume (x - t) • g t (unitVector i) := by
  have hw := hg.2.2 _ (test_reflect ρ x) i
  have hc : Continuous (fun t => fderiv ℝ (ρ.normed volume) (x - t)) :=
    ((ρ.contDiff_normed (μ := volume) (n := 1)).continuous_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id)
  have hs : HasCompactSupport (fun t => fderiv ℝ (ρ.normed volume) (x - t)) :=
    ((ρ.hasCompactSupport_normed (μ := volume)).fderiv (𝕜 := ℝ)).comp_homeomorph (Homeomorph.subLeft x)
  have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL Space)
      (fderiv ℝ (ρ.normed volume) (x - t)) (u t)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (((ContinuousLinearMap.lsmul ℝ ℝ).precompL Space).continuous₂.comp (hc.prodMk hu))
    · refine hs.mono fun t ht => ?_
      contrapose ht
      rw [Function.notMem_support] at ht ⊢
      simp [ht]
  rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hint, hw, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply]
  rw [fderiv_reflect, neg_smul, neg_neg]

theorem mollify_column_norm_le (ρ : ContDiffBump (0 : Space)) (hgK : ∀ t, ‖g t‖ ≤ K) (x : Space)
    (i : Fin 3) : ‖∫ t, ρ.normed volume (x - t) • g t (unitVector i)‖ ≤ K := by
  have hint : Integrable (fun t => K * ρ.normed volume (x - t)) :=
    ((ρ.integrable_normed (μ := volume)).comp_sub_left x).const_mul K
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (ρ.nonneg_normed _)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h1 : ‖unitVector i‖ = 1 := by simp [unitVector]
    rw [h1, mul_one]
    exact hgK t
  · rw [integral_const_mul, integral_sub_left_eq_self (fun t => ρ.normed volume t) volume x,
      ρ.integral_normed, mul_one]

/-- For a continuous field `u` on `ℝ³` with weak gradient `g` and `‖g‖ ≤ K` everywhere, the
mollified field `ρ * u` is Lipschitz with constant `3 K`. Here `ρ` is a normalized bump and `K ≥ 0`.
-/
theorem mollify_slopeBound (ρ : ContDiffBump (0 : Space)) (hu : Continuous u) (hg : IsWeakGradient u g)
    (hK : 0 ≤ K) (hgK : ∀ t, ‖g t‖ ≤ K) :
    LipschitzWith (Real.toNNReal (3 * K)) (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) := by
  have hd := mollify_hasFDerivAt ρ hu.locallyIntegrable
  refine lipschitzWith_of_nnNorm_fderiv_le (fun x => (hd x).differentiableAt) fun x => ?_
  rw [(hd x).fderiv]
  have := opNorm_le_of_columns _ hK fun i => by
    rw [mollify_column ρ hu hg x i]
    exact mollify_column_norm_le ρ hgK x i
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
  exact this

/-- A continuous field `u` on `ℝ³` with weak gradient `g` and `‖g‖ ≤ K` everywhere is Lipschitz with
constant `3 K`. -/
theorem slopeBound_of_weakGradient (hu : Continuous u) (hg : IsWeakGradient u g) (hK : 0 ≤ K)
    (hgK : ∀ t, ‖g t‖ ≤ K) : LipschitzWith (Real.toNNReal (3 * K)) u := by
  let φ : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨1 / ((n : ℝ) + 1), 2 * (1 / ((n : ℝ) + 1)), by positivity, by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩
  have hφ : Filter.Tendsto (fun n => (φ n).rOut) Filter.atTop (nhds 0) := by
    simpa [φ] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hx := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hu x
  have hy := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hu y
  refine le_of_tendsto (hx.dist hy) (Filter.Eventually.of_forall fun n => ?_)
  exact (mollify_slopeBound (φ n) hu hg hK hgK).dist_le_mul x y

end Mollify

/-- For a model `W` with weak second derivative `HW` and constant `D`, each column `y ↦ ∇W(σ, y) eⱼ`
is Lipschitz with constant `3 D`. The hypothesis is `IsWeakSecondDerivState W HW D`, which bounds
`‖HW σ y‖` by `D/(1 + |y|)³`. -/
theorem column_slopeBound {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ}
    (hW : IsWeakSecondDerivState W HW D) (σ : ℝ) (j : Fin 3) :
    LipschitzWith (Real.toNNReal (3 * D)) (fun y => fderiv ℝ (W σ) y (unitVector j)) := by
  have hs : ContDiff ℝ 1 (W σ) := hW.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hc : Continuous (fun y => fderiv ℝ (W σ) y (unitVector j)) :=
    (hs.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hD0 : 0 ≤ D := by
    have h := le_trans (norm_nonneg _) (hW.decay 0 0).1
    simpa using h
  refine slopeBound_of_weakGradient hc (hW.secondDeriv_weak σ j) hD0 fun y => ?_
  refine (ContinuousLinearMap.le_opNorm _ (unitVector j)).trans ?_
  have h1 : ‖unitVector j‖ = 1 := by simp [unitVector]
  rw [ContinuousLinearMap.opNorm_flip, h1, mul_one]
  refine (hW.decay σ y).2.2.trans (div_le_self hD0 ?_)
  exact one_le_pow₀ (by linarith [norm_nonneg y])

/-- For a model with weak second derivative and constant `D`, the map `y ↦ ∇W(σ, y)` is Lipschitz
with constant `9 D` at every time `σ`. -/
theorem fderiv_slopeBound {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ}
    (hW : IsWeakSecondDerivState W HW D) (σ : ℝ) :
    LipschitzWith (Real.toNNReal (3 * (3 * D))) (fderiv ℝ (W σ)) := by
  have hD0 : 0 ≤ D := by
    have h := le_trans (norm_nonneg _) (hW.decay 0 0).1
    simpa using h
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hxy : 0 ≤ 3 * D * dist x y := by positivity
  refine (opNorm_le_of_columns _ hxy fun j => ?_).trans (le_of_eq (by ring))
  have := (column_slopeBound hW σ j).dist_le_mul x y
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm] at this
  simpa using this

end Internal.WeakGradientSlope

end CoerciveWeak

end Breakdown
