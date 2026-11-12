/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

public import AffineCore.Design.Statement.TwoScale

/-!
# Lemma 2.3, part I1: the time derivative in natural coordinates

A layer is written in natural coordinates `(t, s, a)` with phase `s = N ⟪ζ, x⟫` and envelope
variable `a = M⁻¹ x`, through `CascadeClasses.natural`. Part I1 of Lemma 2.3 says how the time
derivative passes through this change of variables when the flow map solves `M' = D M` and its
inverse solves `(M⁻¹)' = -M⁻¹ D` with `ζ = M⁻ᵀ p`: the time derivative of the lifted function at a
fixed point `x` is the lift of `∂_T Φ` minus the advection of the lift by the linear field `D x`.

The helpers in the namespace `MaterialDerivLiftStatement` compute the spatial derivative of a lift
(`fderiv_natural_apply`) and its time derivative along the curve of natural coordinates
(`hasDerivWithinAt_natural`). Parts I2, I5, X0 and Xi and Proposition 2.7 reuse them.
-/

public section

namespace AffineCore.TwoScale

open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

open BoussinesqBlowup

namespace MaterialDerivLiftStatement

/-- The map `y ↦ (t, N ⟪ζ, y⟫, M⁻¹ y)` from the plane to natural coordinates has the derivative
`v ↦ (0, N ⟪ζ, v⟫, M⁻¹ v)` at every point. -/
theorem hasFDerivAt_lift (N : ℝ) (ζ : R2) (Minv : Mat2) (t : ℝ) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ ((t, N * inner ℝ ζ y, Minv y) : ℝ × ℝ × R2))
      ((0 : R2 →L[ℝ] ℝ).prod ((N • innerSL ℝ ζ).prod Minv)) x := by
  refine (hasFDerivAt_const t x).prodMk (HasFDerivAt.prodMk ?_ Minv.hasFDerivAt)
  exact (N • innerSL ℝ ζ : R2 →L[ℝ] ℝ).hasFDerivAt

/-- A tangent vector `(0, c, v)` of natural coordinates is `c` times the phase direction
`CascadeClasses.Ltr.s.vec` plus the sum of `v k` times the envelope directions `dirA (e k)`. -/
theorem triple_decomp (c : ℝ) (v : R2) :
    (((0 : ℝ), c, v) : ℝ × ℝ × R2) = c • CascadeClasses.Ltr.s.vec + ∑ k : Fin 2,
      v k • dirA (e k) := by
  rw [Fin.sum_univ_two]
  simp only [CascadeClasses.Ltr.vec, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, smul_zero,
      Fin.isValue, dirA, Prod.mk_add_mk, add_zero, zero_add, Prod.ext_iff, true_and]
  exact eq_smul_e_add_smul_e v

/-- A tangent vector `(1, c, v)` splits as the time direction `CascadeClasses.Ltr.t.vec` plus
`c • CascadeClasses.Ltr.s.vec` plus the envelope directions weighted by the coordinates of `v`. -/
theorem triple_decomp_one (c : ℝ) (v : R2) :
    (((1 : ℝ), c, v) : ℝ × ℝ × R2) = CascadeClasses.Ltr.t.vec + c • CascadeClasses.Ltr.s.vec +
      ∑ k : Fin 2, v k • dirA (e k) := by
  rw [Fin.sum_univ_two]
  simp only [CascadeClasses.Ltr.vec, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, smul_zero,
      Prod.mk_add_mk, add_zero, zero_add, Fin.isValue, dirA, Prod.ext_iff, true_and]
  exact eq_smul_e_add_smul_e v

/-- Chain rule for a lift at a fixed time: for `Φ` of class `C^1` on an open set `U` containing the
natural point of `x`, the derivative of `y ↦ Φ (t, N ⟪ζ, y⟫, M⁻¹ y)` in direction `v` is
`N ⟪ζ, v⟫ ∂_S Φ + ∑ₖ (M⁻¹ v)ₖ ∂_{A k} Φ` evaluated at that point. -/
theorem fderiv_natural_apply (N : ℝ) (ζ : R2) (Minv : Mat2) (U : Set (ℝ × ℝ × R2))
    (Φ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x v : R2)
    (hU : IsOpen U) (hz : (t, N * inner ℝ ζ x, Minv x) ∈ U) (hΦ : ContDiffOn ℝ 1 Φ U) :
    fderiv ℝ (fun y ↦ natural N (fun _ ↦ ζ) (fun _ ↦ Minv) Φ (t, y)) x v
      = N * inner ℝ ζ v * dS Φ (t, N * inner ℝ ζ x, Minv x)
        + ∑ k : Fin 2, (Minv v) k * dA k Φ (t, N * inner ℝ ζ x, Minv x) := by
  have hd : DifferentiableAt ℝ Φ (t, N * inner ℝ ζ x, Minv x) :=
    (hΦ.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hc := hd.hasFDerivAt.comp x (hasFDerivAt_lift N ζ Minv t x)
  have hfun : (fun y ↦ natural N (fun _ ↦ ζ) (fun _ ↦ Minv) Φ (t, y))
      = Φ ∘ (fun y : R2 ↦ ((t, N * inner ℝ ζ y, Minv y) : ℝ × ℝ × R2)) := rfl
  rw [hfun, hc.fderiv, ContinuousLinearMap.comp_apply]
  have hL : ((0 : R2 →L[ℝ] ℝ).prod ((N • innerSL ℝ ζ).prod Minv)) v
      = (((0 : ℝ), N * inner ℝ ζ v, Minv v) : ℝ × ℝ × R2) := by rfl
  rw [hL, triple_decomp, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, dS, dA, dd]

/-- Along a time interval, if `M⁻¹` has derivative `M'` within `I` at `t`, the curve of natural
coordinates `τ ↦ (τ, N ⟪M⁻ᵀ p, x⟫, M⁻¹ τ x)` of a fixed point `x` has derivative
`(1, N ⟪p, M' x⟫, M' x)`. -/
theorem hasDerivWithinAt_curve (I : Set ℝ) (Minv : ℝ → Mat2) (M' : Mat2) (p : R2) (N : ℝ)
    (t : ℝ) (x : R2) (h : HasDerivWithinAt Minv M' I t) :
    HasDerivWithinAt
      (fun τ ↦ ((τ, N * inner ℝ (covec (Minv τ) p) x, Minv τ x) : ℝ × ℝ × R2))
      (((1 : ℝ), N * inner ℝ p (M' x), M' x) : ℝ × ℝ × R2) I t := by
  have hM : HasDerivWithinAt (fun τ ↦ Minv τ x) (M' x) I t :=
    (ContinuousLinearMap.apply ℝ R2 x).hasFDerivAt.comp_hasDerivWithinAt t h
  have hs : HasDerivWithinAt (fun τ ↦ N * inner ℝ p (Minv τ x)) (N * inner ℝ p (M' x)) I t :=
    ((innerSL ℝ p).hasFDerivAt.comp_hasDerivWithinAt t hM).const_mul N
  have hfun : (fun τ ↦ ((τ, N * inner ℝ (covec (Minv τ) p) x, Minv τ x) : ℝ × ℝ × R2))
      = fun τ ↦ ((τ, N * inner ℝ p (Minv τ x), Minv τ x) : ℝ × ℝ × R2) := by
    funext τ
    simp only [covec, Mat2.transpose, ContinuousLinearMap.adjoint_inner_left]
  rw [hfun]
  exact (hasDerivWithinAt_id t I).prodMk (hs.prodMk hM)

/-- Time chain rule for a lift at a fixed point `x`: the derivative within `I` at `t` of
`τ ↦ Φ (τ, N ⟪M⁻ᵀ(τ) p, x⟫, M⁻¹(τ) x)` is `∂_T Φ + N ⟪p, M' x⟫ ∂_S Φ + ∑ₖ (M' x)ₖ ∂_{A k} Φ`, for
`Φ` of class `C^1` near the natural point. -/
theorem hasDerivWithinAt_natural (I : Set ℝ) (Minv : ℝ → Mat2) (M' : Mat2) (p : R2) (N : ℝ)
    (U : Set (ℝ × ℝ × R2)) (Φ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2)
    (h : HasDerivWithinAt Minv M' I t) (hU : IsOpen U)
    (hz : (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) ∈ U) (hΦ : ContDiffOn ℝ 1 Φ U) :
    HasDerivWithinAt (fun τ ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Φ (τ, x))
      (dT Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + N * inner ℝ p (M' x) * dS Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + ∑ k : Fin 2, (M' x) k * dA k Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)) I t := by
  have hd : DifferentiableAt ℝ Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) :=
    (hΦ.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hc := hd.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_curve I Minv M' p N t x h)
  have hfun : (fun τ ↦ natural N (fun τ ↦ covec (Minv τ) p) Minv Φ (τ, x))
      = Φ ∘ (fun τ ↦ ((τ, N * inner ℝ (covec (Minv τ) p) x, Minv τ x) : ℝ × ℝ × R2)) := rfl
  rw [hfun]
  refine hc.congr_deriv ?_
  rw [triple_decomp_one, map_add, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, dT, dS, dA, dd]

end MaterialDerivLiftStatement

/-- Lemma 2.3 (I1). With `(M⁻¹)' = -M⁻¹ D`, the time derivative of the lift of `Φ` at a fixed point
is the lift of `∂_T Φ` minus `D x · ∇` of the lift, so the material derivative along the linear flow
`D x` becomes the plain `∂_T` in natural coordinates. -/
theorem MaterialDerivLiftStatement.proof : MaterialDerivLiftStatement := by
  intro I M Minv D p N U Φ t x _ _ _ _ _ hMinv hU hz hΦ
  refine (TwoScale.MaterialDerivLiftStatement.hasDerivWithinAt_natural I Minv (-(Minv t ∘L D)) p N U
      Φ t x hMinv hU hz
    hΦ).congr_deriv ?_
  have hsp := TwoScale.MaterialDerivLiftStatement.fderiv_natural_apply N (covec (Minv t) p)
      (Minv t) U Φ t x (D x)
    hU hz hΦ
  rw [_root_.BoussinesqBlowup.advect_eq_fderiv]
  simp only [natural] at hsp ⊢
  rw [hsp]
  have hadj : inner ℝ (covec (Minv t) p) (D x) = inner ℝ p (Minv t (D x)) := by
    simp only [covec, Mat2.transpose, ContinuousLinearMap.adjoint_inner_left]
  rw [hadj]
  simp only [neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    inner_neg_right, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

end AffineCore.TwoScale
