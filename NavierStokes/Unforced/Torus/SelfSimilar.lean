/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.StatementsApprox
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.Calculus.FDeriv
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The self-similar solution built from a profile solves the Navier–Stokes equations

By the chain rule, `∂ₜu + (u·∇)u - Δu + ∇p` for `u = (T - t)^(-1/2) W(s, (x - center)/√(T - t))` and
its pressure is `(T - t)^(-3/2)` times the residual of the profile equations. This gives
`Breakdown.Periodic.selfSimilarSolves`: for every profile and `T > 0`, `selfSimilar W T` with
`selfSimilarPressure q T` is smooth, divergence free and a solution with viscosity one for `t < T`.
`NavierStokes.Unforced.Torus.Main` passes it to `Breakdown.Periodic.approxFieldProperties` and
`Breakdown.Periodic.approxResidualBound`.

## Motivation

A profile solves the equations in self-similar variables. Does the field
`(T - t)^(-1/2) W(s, (x - c)/√(T - t))` with `s = -log((T - t)/T)` solve the Navier–Stokes
equations with viscosity one for `t < T`? This module checks it by the chain rule, the
proposition `Breakdown.Periodic.SelfSimilarSolves`. It serves the construction of the
approximate solution in the torus chain (question `unforced`).

## The idea

Write `r = (T - t)^(-1/2)` and `y = r (x - c)`. For a field `f`, the scaled field
`z ↦ r f(r (z - c))` has the divergence `r² (div f)(y)`, the advection term
`r³ ((f·∇)f)(y)` and the Laplacian `r³ (Δf)(y)`. The scaled pressure `r² q(r (z - c))` has the
gradient `r³ (∇q)(y)`. The time derivative of the self-similar field is
`r³ (∂ₛW + ½ W + ½ (y·∇)W)(s, y)`, because `ds/dt = r²` and `dr/dt = ½ r³`. So the
Navier–Stokes expression of the self-similar pair is `r³` times the residual of the profile
equations at `(s, y)`, which is zero.

## Main results

* **all** `Breakdown.Periodic.selfSimilarSolves`: for every profile `W`, `q` and every
  `T > 0`, the field `selfSimilar W T` and the pressure `selfSimilarPressure q T` are smooth
  on `t < T`, the field is divergence free, and `∂ₜu + (u·∇)u - Δu + ∇p = 0` at every `t < T`
  and every `x`.
* **general lemma** `Breakdown.Periodic.SelfSimilar.Internal.divergence_scaledField`,
  `Breakdown.Periodic.SelfSimilar.Internal.advection_scaledField`,
  `Breakdown.Periodic.SelfSimilar.Internal.sumSecondPartials_scaledField`,
  `Breakdown.Periodic.SelfSimilar.Internal.gradient_scaledPressure`: the four scaling rules.
* **all** `Breakdown.Periodic.SelfSimilar.Internal.deriv_selfSimilar`: the time derivative of
  the self-similar field for a differentiable `W`, `T > 0` and `t < T`.
* **general lemma** `Breakdown.Periodic.SelfSimilar.Internal.hasDerivAt_similarityTime`,
  `PDE.Analysis.hasDerivAt_sub_rpow_neg_half` (in `PDE.Analysis.Calculus.Deriv`): the derivatives of
  `s` and of `r` in `t`.
* **all** `Breakdown.Periodic.SelfSimilar.Internal.contDiffOn_selfSimilar`,
  `Breakdown.Periodic.SelfSimilar.Internal.contDiffOn_selfSimilarPressure`: for smooth `W`
  and `q` the self-similar field and pressure are smooth on `t < T`.
* and 12 further lemmas.

## Relations

The definitions and the proposition are in `NavierStokes.Unforced.Torus.StatementsApprox`;
the profile is `Breakdown.IsSimilarityProfile`. `NavierStokes.Unforced.Torus.Main` passes the
result to `Breakdown.Periodic.approxFieldProperties` and
`Breakdown.Periodic.approxResidualBound`. The fractional analogue
`NavierStokes.Unforced.Frac.TorusSelfSimilar` reuses three of the internal lemmas.

## What stays open

Nothing inside the module: the statement holds for every profile and every `T > 0`. That a
profile exists is a hypothesis of the chain.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace SelfSimilar.Internal

theorem hasFDerivAt_scaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space → F)
    (a : ℝ) (c x : Space) (hf : DifferentiableAt ℝ f (a • (x - c))) :
    HasFDerivAt (fun z : Space => f (a • (z - c)))
      ((fderiv ℝ f (a • (x - c))).comp (a • ContinuousLinearMap.id ℝ Space)) x := by
  have h1 : HasFDerivAt (fun z : Space => a • (z - c)) (a • ContinuousLinearMap.id ℝ Space) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul a
  exact hf.hasFDerivAt.comp x h1

theorem fderiv_scaledField_apply (f : Space → Space) (r : ℝ) (x v : Space)
    (hf : Differentiable ℝ f) :
    fderiv ℝ (fun z : Space => r • f (r • (z - center))) x v
      = (r * r) • fderiv ℝ f (r • (x - center)) v := by
  have h : HasFDerivAt (fun z : Space => r • f (r • (z - center)))
      (r • (fderiv ℝ f (r • (x - center))).comp (r • ContinuousLinearMap.id ℝ Space)) x :=
    (hasFDerivAt_scaled f r center x (hf _)).const_smul r
  rw [h.fderiv]
  simp [smul_smul]

theorem fderiv_scaledPressure_apply (f : Space → ℝ) (a r : ℝ) (x v : Space)
    (hf : Differentiable ℝ f) :
    fderiv ℝ (fun z : Space => a * f (r • (z - center))) x v
      = (a * r) * fderiv ℝ f (r • (x - center)) v := by
  have h : HasFDerivAt (fun z : Space => a * f (r • (z - center)))
      (a • (fderiv ℝ f (r • (x - center))).comp (r • ContinuousLinearMap.id ℝ Space)) x :=
    (hasFDerivAt_scaled f r center x (hf _)).const_mul a
  rw [h.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
    smul_eq_mul, mul_assoc]

theorem iteratedFDeriv_two_scaledField (f : Space → Space) (r : ℝ) (x : Space) (m : Fin 2 → Space)
    (hf : ContDiff ℝ ∞ f) :
    iteratedFDeriv ℝ 2 (fun z : Space => r • f (r • (z - center))) x (fun i => m i)
      = (r * r ^ 2) • iteratedFDeriv ℝ 2 f (r • (x - center)) m := by
  have h2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) f := contDiff_infty.1 hf 2
  set L : Space →L[ℝ] Space := r • ContinuousLinearMap.id ℝ Space with hL
  have hcomp : (fun z : Space => f (r • (z - center))) = fun z => (f ∘ L) (z - center) := by
    funext z
    simp [hL]
  have hinner : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (fun z : Space => f (r • (z - center))) x := by
    rw [hcomp]
    exact ((h2.comp L.contDiff).comp (contDiff_id.sub contDiff_const)).contDiffAt
  rw [iteratedFDeriv_const_smul_apply' hinner, hcomp, iteratedFDeriv_comp_sub,
    L.iteratedFDeriv_comp_right h2 _ le_rfl, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hm : (fun i : Fin 2 => L (m i)) = fun i => r • m i := by
    funext i
    simp [hL]
  rw [hm, ContinuousMultilinearMap.map_smul_univ, Fin.prod_const, smul_smul]
  simp [hL]

theorem divergence_scaledField (f : Space → Space) (r : ℝ) (x : Space)
    (hf : Differentiable ℝ f) :
    divergenceAt (fun z : Space => r • f (r • (z - center))) x
      = (r * r) * divergenceAt f (r • (x - center)) := by
  unfold divergenceAt
  simp_rw [fderiv_scaledField_apply f r x _ hf]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]

theorem advection_scaledField (f : Space → Space) (r : ℝ) (x : Space)
    (hf : Differentiable ℝ f) :
    advectionAt (fun z : Space => r • f (r • (z - center))) x
      = (r * r * r) • advectionAt f (r • (x - center)) := by
  unfold advectionAt
  rw [fderiv_scaledField_apply f r x _ hf, map_smul, smul_smul]

theorem sumSecondPartials_scaledField (f : Space → Space) (r : ℝ) (x : Space)
    (hf : ContDiff ℝ ∞ f) :
    sumSecondPartialsAt (fun z : Space => r • f (r • (z - center))) x
      = (r * r ^ 2) • sumSecondPartialsAt f (r • (x - center)) := by
  unfold sumSecondPartialsAt
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := iteratedFDeriv_two_scaledField f r x ![unitVector i, unitVector i] hf
  simpa using this

theorem gradient_scaledPressure (f : Space → ℝ) (a r : ℝ) (x : Space)
    (hf : Differentiable ℝ f) :
    gradientAt (fun z : Space => a * f (r • (z - center))) x
      = (a * r) • gradientAt f (r • (x - center)) := by
  unfold gradientAt
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_scaledPressure_apply f a r x _ hf, smul_smul]

theorem hasDerivAt_similarityTime (T t : ℝ) (hT : 0 < T) (ht : t < T) :
    HasDerivAt (fun τ => similarityTime T τ) (T - t)⁻¹ t := by
  have hp : 0 < T - t := sub_pos.2 ht
  have h1 : HasDerivAt (fun τ : ℝ => (T - τ) / T) ((0 - 1) / T) t :=
    ((hasDerivAt_const t T).sub (hasDerivAt_id' t)).div_const T
  have h2 : HasDerivAt (fun τ => similarityTime T τ) (-(((0 - 1) / T) / ((T - t) / T))) t :=
    (h1.log (div_pos hp hT).ne').neg
  convert h2 using 1
  field_simp
  ring

theorem fderiv_space_slice (W : ℝ → Space → Space)
    (hF : Differentiable ℝ (fun z : ℝ × Space => W z.1 z.2)) (s : ℝ) (y v : Space) :
    fderiv ℝ (W s) y v = fderiv ℝ (fun z : ℝ × Space => W z.1 z.2) (s, y) (0, v) := by
  have h := (hF (s, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)
  have h' : HasFDerivAt (W s)
      ((fderiv ℝ (fun z : ℝ × Space => W z.1 z.2) (s, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ Space)) y := h
  rw [h'.fderiv]
  simp

/-- The time derivative of the self-similar field `selfSimilar W T` at `(t, x)`, for `W`
differentiable in `(σ, y)`, `T > 0` and `t < T`. It is `r ((T - t)⁻¹ ∂ₛW(s, y) + ½ r³ DW(s, y)(x -
center)) + ½ r³ W(s, y)`, with `r = (T - t)^(-1/2)`, `y = r (x - center)` and
`s = similarityTime T t`. This equals `r³ (∂ₛW + ½ W + ½ (y·∇)W)(s, y)`. -/
theorem deriv_selfSimilar (W : ℝ → Space → Space)
    (hF : Differentiable ℝ (fun z : ℝ × Space => W z.1 z.2)) (T t : ℝ) (hT : 0 < T) (ht : t < T)
    (x : Space) :
    deriv (fun τ => selfSimilar W T τ x) t =
      (T - t) ^ (-(1 / 2 : ℝ)) • ((T - t)⁻¹ • deriv (fun σ => W σ ((T - t) ^ (-(1 / 2 : ℝ)) • (x - center))) (similarityTime T t)
        + ((1 / 2 : ℝ) * ((T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)))) •
          fderiv ℝ (W (similarityTime T t)) ((T - t) ^ (-(1 / 2 : ℝ)) • (x - center)) (x - center))
      + ((1 / 2 : ℝ) * ((T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)))) •
          W (similarityTime T t) ((T - t) ^ (-(1 / 2 : ℝ)) • (x - center)) := by
  have hγ : HasDerivAt
      (fun τ => (similarityTime T τ, (T - τ) ^ (-(1 / 2 : ℝ)) • (x - center)))
      ((T - t)⁻¹, ((1 / 2 : ℝ) * ((T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)))) • (x - center)) t :=
    (hasDerivAt_similarityTime T t hT ht).prodMk
      ((hasDerivAt_sub_rpow_neg_half T t ht).smul_const (x - center))
  have hW := (hF _).hasFDerivAt.comp_hasDerivAt t hγ
  have h := (hasDerivAt_sub_rpow_neg_half T t ht).smul hW
  have h' : HasDerivAt (fun τ => selfSimilar W T τ x)
      ((T - t) ^ (-(1 / 2 : ℝ)) • fderiv ℝ (fun z : ℝ × Space => W z.1 z.2)
          (similarityTime T t, (T - t) ^ (-(1 / 2 : ℝ)) • (x - center))
          ((T - t)⁻¹, ((1 / 2 : ℝ) * ((T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)))) • (x - center))
        + ((1 / 2 : ℝ) * ((T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)))) •
          W (similarityTime T t) ((T - t) ^ (-(1 / 2 : ℝ)) • (x - center))) t := h
  rw [h'.deriv]
  have hsplit : (((T - t)⁻¹ : ℝ), ((1 / 2 : ℝ) * ((T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)))) • (x - center))
      = (T - t)⁻¹ • ((1 : ℝ), (0 : Space))
        + ((0 : ℝ), ((1 / 2 : ℝ) * ((T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)))) • (x - center)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, ← deriv_time_eq hF, ← fderiv_space_slice W hF, map_smul]

theorem contDiffAt_scaleFactor (T : ℝ) (z : ℝ × Space) (hz : z.1 < T) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => (T - z.1) ^ (-(1 / 2 : ℝ))) z :=
  (contDiffAt_const.sub contDiffAt_fst).rpow_const_of_ne (sub_pos.2 hz).ne'

theorem contDiffAt_similarityTime (T : ℝ) (hT : 0 < T) (z : ℝ × Space) (hz : z.1 < T) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => similarityTime T z.1) z := by
  have h : ContDiffAt ℝ ∞ (fun z : ℝ × Space => (T - z.1) / T) z :=
    (contDiffAt_const.sub contDiffAt_fst).div_const T
  exact (h.log (div_pos (sub_pos.2 hz) hT).ne').neg

theorem contDiffAt_scaledPoint (T : ℝ) (z : ℝ × Space) (hz : z.1 < T) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => (T - z.1) ^ (-(1 / 2 : ℝ)) • (z.2 - center)) z :=
  (contDiffAt_scaleFactor T z hz).smul (contDiffAt_snd.sub contDiffAt_const)

theorem contDiffOn_selfSimilar (W : ℝ → Space → Space) (T : ℝ) (hT : 0 < T)
    (h : ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => selfSimilar W T z.1 z.2) (Iio T ×ˢ univ) := by
  intro z hz
  have hz1 : z.1 < T := hz.1
  have hW : ContDiffAt ℝ ∞ (fun z : ℝ × Space =>
      W (similarityTime T z.1) ((T - z.1) ^ (-(1 / 2 : ℝ)) • (z.2 - center))) z :=
    h.contDiffAt.comp z ((contDiffAt_similarityTime T hT z hz1).prodMk
      (contDiffAt_scaledPoint T z hz1))
  exact ((contDiffAt_scaleFactor T z hz1).smul hW).contDiffWithinAt

theorem contDiffOn_selfSimilarPressure (q : ℝ → Space → ℝ) (T : ℝ) (hT : 0 < T)
    (h : ContDiff ℝ ∞ (fun z : ℝ × Space => q z.1 z.2)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => selfSimilarPressure q T z.1 z.2) (Iio T ×ˢ univ) := by
  intro z hz
  have hz1 : z.1 < T := hz.1
  have hq : ContDiffAt ℝ ∞ (fun z : ℝ × Space =>
      q (similarityTime T z.1) ((T - z.1) ^ (-(1 / 2 : ℝ)) • (z.2 - center))) z :=
    h.contDiffAt.comp z ((contDiffAt_similarityTime T hT z hz1).prodMk
      (contDiffAt_scaledPoint T z hz1))
  have hinv : ContDiffAt ℝ ∞ (fun z : ℝ × Space => (T - z.1)⁻¹) z :=
    (contDiffAt_const.sub contDiffAt_fst).inv (sub_pos.2 hz1).ne'
  exact (hinv.mul hq).contDiffWithinAt

end SelfSimilar.Internal

open SelfSimilar.Internal in
/-- The self-similar pair of a profile solves the Navier–Stokes equations with viscosity one for
`t < T`. This is `SelfSimilarSolves`: for every profile and `T > 0`, `selfSimilar W T` and
`selfSimilarPressure q T` are smooth on `t < T`, the field is divergence free, and
`∂ₜu + (u·∇)u - Δu + ∇p = 0` there. With `r = (T - t)^(-1/2)`, the proof rewrites each term with the
scaling rules `Breakdown.Periodic.SelfSimilar.Internal.deriv_selfSimilar`,
`Breakdown.Periodic.SelfSimilar.Internal.advection_scaledField`,
`Breakdown.Periodic.SelfSimilar.Internal.sumSecondPartials_scaledField` and
`Breakdown.Periodic.SelfSimilar.Internal.gradient_scaledPressure`, so the left side is `r³` times
the residual of the profile equations at `(s, r (x - center))`, which is zero. -/
theorem selfSimilarSolves : SelfSimilarSolves := by
  intro W q C T hP hT
  have hF : Differentiable ℝ (fun z : ℝ × Space => W z.1 z.2) :=
    differentiable_of_smooth hP.smooth
  have hWs : ∀ s, ContDiff ℝ ∞ (W s) := contDiff_slice hP.smooth
  have hWd : ∀ s, Differentiable ℝ (W s) := fun s => differentiable_of_smooth (hWs s)
  have hqd : ∀ s, Differentiable ℝ (q s) := fun s =>
    differentiable_of_smooth (contDiff_slice hP.smooth_pressure s)
  refine ⟨contDiffOn_selfSimilar W T hT hP.smooth,
    contDiffOn_selfSimilarPressure q T hT hP.smooth_pressure, fun t ht x => ⟨?_, ?_⟩⟩
  · have h := divergence_scaledField (W (similarityTime T t)) ((T - t) ^ (-(1 / 2 : ℝ))) x (hWd _)
    rw [hP.div, mul_zero] at h
    exact h
  · have hA := advection_scaledField (W (similarityTime T t)) ((T - t) ^ (-(1 / 2 : ℝ))) x (hWd _)
    have hL := sumSecondPartials_scaledField (W (similarityTime T t)) ((T - t) ^ (-(1 / 2 : ℝ))) x (hWs _)
    have hG := gradient_scaledPressure (q (similarityTime T t)) (T - t)⁻¹ ((T - t) ^ (-(1 / 2 : ℝ))) x (hqd _)
    have hres := hP.residual (similarityTime T t) ((T - t) ^ (-(1 / 2 : ℝ)) • (x - center))
    unfold SimilarityResidual at hres
    rw [map_smul] at hres
    change deriv (fun τ => selfSimilar W T τ x) t
        + advectionAt (fun z : Space => (T - t) ^ (-(1 / 2 : ℝ)) • W (similarityTime T t) ((T - t) ^ (-(1 / 2 : ℝ)) • (z - center))) x
        - sumSecondPartialsAt (fun z : Space => (T - t) ^ (-(1 / 2 : ℝ)) • W (similarityTime T t) ((T - t) ^ (-(1 / 2 : ℝ)) • (z - center))) x
        + gradientAt (fun z : Space => (T - t)⁻¹ * q (similarityTime T t) ((T - t) ^ (-(1 / 2 : ℝ)) • (z - center))) x
        = 0
    rw [deriv_selfSimilar W hF T t hT ht x, hA, hL, hG, ← sub_rpow_neg_half_mul_self T t ht]
    linear_combination (norm := module) ((T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ)) * (T - t) ^ (-(1 / 2 : ℝ))) • hres

end Breakdown.Periodic
