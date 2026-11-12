/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Geometry.Manifold.IsManifold.Basic
import PDE.FDeriv.PartialDeriv.Support

public import AffineCore.Design.Statement.Planar
public import AffineCore.Design.Statement.Readout
import PDE.DistributionTheory.TestFunction.IntegrationByParts
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Calculus for the base of Proposition 7.1

Helpers of `AffineCore.Assembly.BaseFacts`, which proves the parts of the
manuscript's Proposition 7.1 about the base fields (book chapter 17, "Swapping the sine for a
profile" and "A rigid rotation on the core"). The base temperature has the profile form
`thetaZeroOf c N F χ ê = c F (N ⟨ê, x⟩) χ(x)`, turned by the stirring direction
`ê_0 = unitAt (-ψ)`, and the base stream function is `ψ' H` with `H = |x|²/2` near the core.

The main facts are corotation (`thetaZeroOf_corotation`): for radial `χ`, the profile form turned at
rate `ψ'` is transported exactly by the rigid rotation `ψ' perp x`, so its time derivative plus its
advection vanishes. On the core `H` has gradient `x`, rotated gradient `perp x` and Laplacian `2`.
The rest are derivative, smoothness, oddness and support facts about the profile form and the datum
`thetaIn`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Laplacian
open scoped ContDiff

namespace AffineCore.Assembly

open BoussinesqBlowup Planar

namespace BaseCalculus

open PDE

/-- The point `x` rotated counterclockwise by the angle `s`. -/
private def prop71_rotPath (x : R2) (s : ℝ) : R2 :=
  (x 0 * Real.cos s - x 1 * Real.sin s) • e 0 + (x 0 * Real.sin s + x 1 * Real.cos s) • e 1

/-- Rotation by zero is the identity. -/
private theorem prop71_rotPath_zero (x : R2) : prop71_rotPath x 0 = x := by
  rw [prop71_rotPath, Real.cos_zero, Real.sin_zero]
  simp only [mul_one, mul_zero, sub_zero, zero_add]
  exact (eq_smul_e_add_smul_e x).symm

/-- Coordinates of the rotated point: `(x_0 cos s - x_1 sin s, x_0 sin s + x_1 cos s)`. -/
private theorem prop71_rotPath_coord (x : R2) (s : ℝ) :
    prop71_rotPath x s 0 = x 0 * Real.cos s - x 1 * Real.sin s ∧
      prop71_rotPath x s 1 = x 0 * Real.sin s + x 1 * Real.cos s := by
  constructor <;> simp [prop71_rotPath, Mat2.e_apply]

/-- Rotation preserves length. -/
private theorem prop71_norm_rotPath (x : R2) (s : ℝ) : ‖prop71_rotPath x s‖ = ‖x‖ := by
  have h1 : ‖prop71_rotPath x s‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [normSq_coord, normSq_coord, (prop71_rotPath_coord x s).1,
        (prop71_rotPath_coord x s).2]
    nlinarith [Real.sin_sq_add_cos_sq s]
  rw [← Real.sqrt_sq (norm_nonneg (prop71_rotPath x s)), ← Real.sqrt_sq (norm_nonneg x), h1]

/-- The rotation path has velocity `perp x` at `s = 0`. -/
private theorem prop71_hasDerivAt_rotPath (x : R2) :
    HasDerivAt (prop71_rotPath x) (Mat2.perp x) 0 := by
  have h0 : HasDerivAt (fun s ↦ x 0 * Real.cos s - x 1 * Real.sin s)
      (x 0 * -Real.sin 0 - x 1 * Real.cos 0) 0 :=
    ((Real.hasDerivAt_cos 0).const_mul (x 0)).sub ((Real.hasDerivAt_sin 0).const_mul (x 1))
  have h1 : HasDerivAt (fun s ↦ x 0 * Real.sin s + x 1 * Real.cos s)
      (x 0 * Real.cos 0 + x 1 * -Real.sin 0) 0 :=
    ((Real.hasDerivAt_sin 0).const_mul (x 0)).add ((Real.hasDerivAt_cos 0).const_mul (x 1))
  have h : HasDerivAt (prop71_rotPath x)
      ((x 0 * -Real.sin 0 - x 1 * Real.cos 0) • (e 0 : R2)
        + (x 0 * Real.cos 0 + x 1 * -Real.sin 0) • (e 1 : R2)) 0 :=
    (h0.smul_const (e 0 : R2)).add (h1.smul_const (e 1 : R2))
  refine h.congr_deriv ?_
  simp only [Real.sin_zero, Real.cos_zero, mul_zero, neg_zero, mul_one,
      zero_sub, add_zero, Mat2.perp]

/-- A differentiable radial function has zero angular derivative: `-x_1 ∂_0 χ + x_0 ∂_1 χ = 0`. -/
theorem tangential_deriv_eq_zero_of_radial {χ : R2 → ℝ} (hrad : IsRadial χ) {x : R2}
    (hχ : DifferentiableAt ℝ χ x) : -(x 1) * pd 0 χ x + x 0 * pd 1 χ x = 0 := by
  have hconst : ∀ s, χ (prop71_rotPath x s) = χ x := fun s ↦ hrad _ _ (prop71_norm_rotPath x s)
  have hcomp : HasDerivAt (fun s ↦ χ (prop71_rotPath x s)) (fderiv ℝ χ x (Mat2.perp x)) 0 := by
    have h := prop71_hasDerivAt_rotPath x
    have hx : prop71_rotPath x 0 = x := prop71_rotPath_zero x
    rw [← hx] at hχ
    have := hχ.hasFDerivAt.comp_hasDerivAt 0 h
    rwa [hx] at this
  have hzero : HasDerivAt (fun s ↦ χ (prop71_rotPath x s)) 0 0 := by
    have : (fun s ↦ χ (prop71_rotPath x s)) = fun _ ↦ χ x := funext hconst
    rw [this]
    exact hasDerivAt_const 0 (χ x)
  have heq := hcomp.unique hzero
  have hlin : fderiv ℝ χ x (Mat2.perp x) = -(x 1) * pd 0 χ x + x 0 * pd 1 χ x := by
    simp only [Mat2.perp, map_add, map_smul, smul_eq_mul, pd]
  rw [← hlin, heq]

/-- The unit vector `unitAt (-ψ)` turns at rate `ψ'`: its derivative is `ψ' perp (unitAt (-ψ))`. -/
private theorem prop71_hasDerivWithinAt_unitAt_neg {ψ : ℝ → ℝ} {ψ' : ℝ} {S : Set ℝ} {t : ℝ}
    (hψ : HasDerivWithinAt ψ ψ' S t) :
    HasDerivWithinAt (fun τ ↦ Mat2.unitAt (-ψ τ)) (ψ' • Mat2.perp (Mat2.unitAt (-ψ t))) S t := by
  change HasDerivWithinAt (fun τ ↦
      Real.sin (-ψ τ) • (e 0 : R2) + Real.cos (-ψ τ) • (e 1 : R2)) _ S t
  have hs : HasDerivWithinAt (fun τ ↦ Real.sin (-ψ τ)) (Real.cos (-ψ t) * (-ψ')) S t :=
    (Real.hasDerivAt_sin _).comp_hasDerivWithinAt t hψ.neg
  have hc : HasDerivWithinAt (fun τ ↦ Real.cos (-ψ τ)) (-Real.sin (-ψ t) * (-ψ')) S t :=
    (Real.hasDerivAt_cos _).comp_hasDerivWithinAt t hψ.neg
  have h : HasDerivWithinAt (fun τ ↦ Real.sin (-ψ τ) • (e 0 : R2) + Real.cos (-ψ τ) • (e 1 : R2))
      ((Real.cos (-ψ t) * -ψ') • (e 0 : R2) + (-Real.sin (-ψ t) * -ψ') • (e 1 : R2)) S t :=
    (hs.smul_const (e 0 : R2)).add (hc.smul_const (e 1 : R2))
  refine h.congr_deriv ?_
  rw [Mat2.perp, (Mat2.unitAt_coord _).1, (Mat2.unitAt_coord _).2, smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- The partial derivative of a coordinate function is a Kronecker delta. -/
private theorem prop71_pd_coord (i j : Fin 2) (x : R2) : pd j (fun y : R2 ↦ y i) x = if i =
    j then 1 else 0 := by
  have h : HasFDerivAt (fun y : R2 ↦ y i) (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt
  rw [pd, h.fderiv]
  simp [Mat2.e_apply]

/-- `∂_j (|y|²/2) = y_j`. -/
private theorem prop71_pd_halfNormSq (j : Fin 2) (x : R2) :
    pd j (fun y : R2 ↦ ‖y‖ ^ 2 / 2) x = x j := by
  have h : HasFDerivAt (fun y : R2 ↦ ‖y‖ ^ 2 / 2) ((2 : ℝ)⁻¹ • (2 • innerSL ℝ x)) x := by
    have := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (2 : ℝ)⁻¹
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [div_eq_inv_mul]
  rw [pd, h.fderiv]
  have hi : (innerSL ℝ x) (e j) = x j := by
    rw [innerSL_apply_apply]
    unfold e
    rw [EuclideanSpace.inner_single_right]
    simp
  simp only [FunLike.coe_smul, Pi.smul_apply, hi, smul_eq_mul]
  ring

/-- Where `H = |y|²/2` on a ball of radius `ρ`, `∂_j H x = x_j` inside it. -/
theorem pd_eq_coord_of_quadratic {H : R2 → ℝ} {ρ : ℝ} (hH : ∀ y : R2, ‖y‖ < ρ → H y = ‖y‖ ^ 2 / 2)
    {x : R2} (hx : ‖x‖ < ρ) (j : Fin 2) : pd j H x = x j := by
  have hev : H =ᶠ[𝓝 x] fun y : R2 ↦ ‖y‖ ^ 2 / 2 := by
    have ho : IsOpen {y : R2 | ‖y‖ < ρ} := isOpen_lt continuous_norm continuous_const
    filter_upwards [ho.mem_nhds hx] with y hy
    exact hH y hy
  rw [pd, hev.fderiv_eq, ← pd, prop71_pd_halfNormSq]

/-- Where `H = |y|²/2` on a ball, its rotated gradient is `perp x`: the stirring is a rigid
rotation. -/
theorem perpGrad_eq_perp_of_quadratic {H : R2 → ℝ} {ρ : ℝ}
    (hH : ∀ y : R2, ‖y‖ < ρ → H y = ‖y‖ ^ 2 / 2)
    {x : R2} (hx : ‖x‖ < ρ) : perpGrad H x = Mat2.perp x := by
  rw [perpGrad, Mat2.perp, pd_eq_coord_of_quadratic hH hx 0, pd_eq_coord_of_quadratic hH hx 1]

/-- Where a smooth `H` equals `|y|²/2` on a ball, its Laplacian there is `2`, so the base vorticity
is `2 ψ'`. -/
theorem laplacian_eq_two_of_quadratic {H : R2 → ℝ} (hHs : ContDiff ℝ ∞ H) {ρ : ℝ}
    (hH : ∀ y : R2, ‖y‖ < ρ → H y = ‖y‖ ^ 2 / 2) {x : R2} (hx : ‖x‖ < ρ) : Δ H x = 2 := by
  have ho : IsOpen {y : R2 | ‖y‖ < ρ} := isOpen_lt continuous_norm continuous_const
  have hev : ∀ j : Fin 2, pd j H =ᶠ[𝓝 x] fun y : R2 ↦ y j := fun j ↦ by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact pd_eq_coord_of_quadratic hH hy j
  rw [biotSavart_curl_aux H hHs x, pd, (hev 0).fderiv_eq, pd, (hev 1).fderiv_eq, ← pd, ← pd,
    prop71_pd_coord, prop71_pd_coord]
  norm_num

/-- The profile form of the base temperature: `c F (N ⟨ê, x⟩) χ(x)`. -/
@[expose] def thetaZeroOf (c N : ℝ) (F : ℝ → ℝ) (χ : R2 → ℝ) (eh : R2) (x : R2) : ℝ :=
  c * F (N * inner ℝ eh x) * χ x

/-- Fréchet derivative of the profile form by the product and chain rules. -/
theorem hasFDerivAt_thetaZeroOf {F : ℝ → ℝ} {χ : R2 → ℝ} (hF : Differentiable ℝ F)
    (hχ : Differentiable ℝ χ) (c N : ℝ) (eh x : R2) :
    HasFDerivAt (thetaZeroOf c N F χ eh)
      ((c * F (N * inner ℝ eh x)) • fderiv ℝ χ x
        + χ x • (c • (deriv F (N * inner ℝ eh x) • (N • (innerSL ℝ eh : R2 →L[ℝ] ℝ))))) x := by
  have h1 : HasFDerivAt (fun y : R2 ↦ N * inner ℝ eh y) (N • (innerSL ℝ eh : R2 →L[ℝ] ℝ)) x :=
    ((innerSL ℝ eh : R2 →L[ℝ] ℝ).hasFDerivAt).const_mul N
  have h2 : HasFDerivAt (fun y : R2 ↦ F (N * inner ℝ eh y))
      (deriv F (N * inner ℝ eh x) • (N • (innerSL ℝ eh : R2 →L[ℝ] ℝ))) x :=
    (hF _).hasDerivAt.comp_hasFDerivAt x h1
  have h3 : HasFDerivAt (fun y : R2 ↦ c * F (N * inner ℝ eh y))
      (c • (deriv F (N * inner ℝ eh x) • (N • (innerSL ℝ eh : R2 →L[ℝ] ℝ)))) x := h2.const_mul c
  exact h3.mul (hχ x).hasFDerivAt

/-- Partial derivatives of the profile form: `∂_i = c F(N⟨ê, x⟩) ∂_i χ + χ c F'(N⟨ê, x⟩) N ê_i`. -/
private theorem prop71_pd_thetaZeroOf {F : ℝ → ℝ} {χ : R2 → ℝ} (hF : Differentiable ℝ F)
    (hχ : Differentiable ℝ χ) (c N : ℝ) (eh x : R2) (i : Fin 2) :
    pd i (thetaZeroOf c N F χ eh) x
      = c * F (N * inner ℝ eh x) * pd i χ x + χ x * c * deriv F (N * inner ℝ eh x) * N * eh i := by
  rw [pd, (hasFDerivAt_thetaZeroOf hF hχ c N eh x).fderiv, pd]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, innerSL_apply_apply, inner_e_right]
  ring

/-- Time derivative of the profile form when its direction turns as `ê = unitAt (-ψ)`. -/
theorem hasDerivWithinAt_thetaZeroOf {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    {ψ : ℝ → ℝ} {ψ' : ℝ}
    {s : Set ℝ} {t : ℝ} (hψ : HasDerivWithinAt ψ ψ' s t) (c N : ℝ) (χ : R2 → ℝ) (x : R2) :
    HasDerivWithinAt (fun τ ↦ thetaZeroOf c N F χ (Mat2.unitAt (-ψ τ)) x)
      (c * (deriv F (N * inner ℝ (Mat2.unitAt (-ψ t)) x)
        * (N * inner ℝ (ψ' • Mat2.perp (Mat2.unitAt (-ψ t))) x)) * χ x) s t := by
  have h0 := prop71_hasDerivWithinAt_unitAt_neg hψ
  have h1 : HasDerivWithinAt (fun τ ↦ inner ℝ (Mat2.unitAt (-ψ τ)) x)
      (inner ℝ (ψ' • Mat2.perp (Mat2.unitAt (-ψ t))) x) s t := by
    have := h0.inner ℝ (hasDerivWithinAt_const t s x)
    simpa using this
  have h2 : HasDerivWithinAt (fun τ ↦ N * inner ℝ (Mat2.unitAt (-ψ τ)) x)
      (N * inner ℝ (ψ' • Mat2.perp (Mat2.unitAt (-ψ t))) x) s t := h1.const_mul N
  have h3 : HasDerivWithinAt (fun τ ↦ F (N * inner ℝ (Mat2.unitAt (-ψ τ)) x))
      (deriv F (N * inner ℝ (Mat2.unitAt (-ψ t)) x)
        * (N * inner ℝ (ψ' • Mat2.perp (Mat2.unitAt (-ψ t))) x)) s t :=
    (hF _).hasDerivAt.comp_hasDerivWithinAt t h2
  exact (h3.const_mul c).mul_const (χ x)

/-- Corotation: for radial `χ`, the profile form with direction `unitAt (-ψ)` satisfies
`∂_t θ + (ψ' perp x) · ∇θ = 0`. A layered temperature carried by the rigid rotation needs no
force. -/
theorem thetaZeroOf_corotation {F : ℝ → ℝ} {χ : R2 → ℝ} (hF : Differentiable ℝ F)
    (hχ : Differentiable ℝ χ)
    (hrad : IsRadial χ) {ψ : ℝ → ℝ} {ψ' : ℝ} {s : Set ℝ} {t : ℝ} (hψ : HasDerivWithinAt ψ ψ' s t)
    (hs : UniqueDiffWithinAt ℝ s t) (c N : ℝ) (x : R2) :
    derivWithin (fun τ ↦ thetaZeroOf c N F χ (Mat2.unitAt (-ψ τ)) x) s t
      + advect (fun y ↦ ψ' • Mat2.perp y)
        (thetaZeroOf c N F χ (Mat2.unitAt (-ψ t))) x = 0 := by
  rw [(hasDerivWithinAt_thetaZeroOf hF hψ c N χ x).derivWithin hs, advect,
    prop71_pd_thetaZeroOf hF hχ, prop71_pd_thetaZeroOf hF hχ]
  have hr := tangential_deriv_eq_zero_of_radial hrad (hχ x)
  simp only [inner_coord, PiLp.smul_apply, smul_eq_mul, (Mat2.perp_coord _).1,
    (Mat2.perp_coord _).2]
  linear_combination (ψ' * c *
      F (N * (Mat2.unitAt (-ψ t) 0 * x 0 + Mat2.unitAt (-ψ t) 1 * x 1))) * hr

/-- The rotated gradient commutes with constant factors. -/
theorem perpGrad_const_mul {f : R2 → ℝ} {x : R2} (c : ℝ) :
    perpGrad (fun y ↦ c * f y) x = c • perpGrad f x := by
  rw [perpGrad, perpGrad, pd_const_mul, pd_const_mul, smul_add, smul_smul, smul_smul,
    ← mul_neg]

/-- The Laplacian commutes with constant factors. -/
theorem laplacian_const_mul {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : R2) :
    Δ (fun y ↦ c * f y) x = c * Δ f x :=
  InnerProductSpace.laplacian_smul c (hf.contDiffAt.of_le ENat.LEInfty.out)

/-- A smooth compactly supported function has partial derivatives with zero integral. -/
private theorem prop71_integral_pd_eq_zero {g : R2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g)
    (j : Fin 2) : ∫ x, pd j g x = 0 := by
  apply PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport <;>
      first | assumption | (apply ContDiff.of_le <;> first | assumption | simp)

/-- A smooth compactly supported function has Laplacian with zero integral. -/
theorem integral_laplacian_eq_zero_of_compact {g : R2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    ∫ x, Δ g x = 0 := by
  have h : (fun x ↦ Δ g x) = fun x ↦ pd 0 (pd 0 g) x + pd 1 (pd 1 g) x :=
    funext fun x ↦ biotSavart_curl_aux g hg x
  have hc' : ∀ j : Fin 2, HasCompactSupport (pd j g) := fun j ↦ HasCompactSupport.partialDeriv hc j
  have hi : ∀ j : Fin 2, Integrable (pd j (pd j g)) := fun j ↦
    (contDiff_top_partialDeriv (i := j)
      (contDiff_top_partialDeriv (i := j) hg)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.partialDeriv (hc' j) j)
  rw [h, integral_add (hi 0) (hi 1), prop71_integral_pd_eq_zero (g := pd 0 g)
    (contDiff_top_partialDeriv hg) (hc' 0), prop71_integral_pd_eq_zero (g := pd 1 g)
    (contDiff_top_partialDeriv hg) (hc' 1), add_zero]

/-- The base direction of the readout is `unitAt (-ψ)`. -/
theorem ehat_zero_eq_unitAt (S : SkeletonReadout) (t : ℝ) :
    S.ehat 0 t = Mat2.unitAt (-S.psi t) := by
  rfl

/-- For an admissible design the stream profile `H` has compact support. -/
theorem hasCompactSupport_H {P : DesignParams} (hA : P.Admissible) : HasCompactSupport P.H :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) P.RH) (isClosed_tsupport _)
    (hA.H_support.trans Metric.ball_subset_closedBall)

/-- `unitAt` is smooth. -/
theorem unitAt_contDiff : ContDiff ℝ ∞ Mat2.unitAt := by
  change ContDiff ℝ ∞ (fun φ ↦ Real.sin φ • (e 0 : R2) + Real.cos φ • (e 1 : R2))
  exact (Real.contDiff_sin.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)

/-- The profile form with direction `unitAt (-ψ(t))` is smooth in `(t, x)` on `S × R2` when `F`, `χ`
and `ψ` are. -/
theorem thetaZeroOf_contDiffOn {F : ℝ → ℝ} {χ : R2 → ℝ} (hF : ContDiff ℝ ∞ F)
    (hχ : ContDiff ℝ ∞ χ)
    {ψ : ℝ → ℝ} {S : Set ℝ} (hψ : ContDiffOn ℝ ∞ ψ S) (c N : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ thetaZeroOf c N F χ (Mat2.unitAt (-ψ z.1)) z.2)
      (S ×ˢ univ) := by
  unfold thetaZeroOf
  have hψ' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψ z.1) (S ×ˢ univ) :=
    hψ.comp contDiffOn_fst (fun z hz ↦ hz.1)
  have he : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Mat2.unitAt (-ψ z.1)) (S ×ˢ univ) :=
    unitAt_contDiff.comp_contDiffOn hψ'.neg
  have hin : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ inner ℝ (Mat2.unitAt (-ψ z.1)) z.2) (S ×ˢ univ) :=
    he.inner ℝ contDiffOn_snd
  exact (contDiffOn_const.mul (hF.comp_contDiffOn (contDiffOn_const.mul hin))).mul
    (hχ.comp_contDiffOn contDiffOn_snd)

/-- Near any `t ∈ [0, T)`, the sets `[0, ∞)` and `[0, T)` agree. -/
theorem Ici_eventuallyEq_Ico {T t : ℝ} (ht : t ∈ Ico 0 T) :
    (Ici (0 : ℝ) : Set ℝ) =ᶠ[𝓝 t] Ico 0 T := by
  filter_upwards [isOpen_Iio.mem_nhds ht.2] with τ hτ
  simp only [eq_iff_iff]
  exact ⟨fun h ↦ And.intro h hτ, fun h ↦ h.1⟩

/-- For an admissible design, `χ_0` vanishes outside the ball of radius `R_0`. -/
theorem chi0_eq_zero {P : DesignParams} (hA : P.Admissible) {y : R2} (hy : P.R0 ≤ ‖y‖) :
    P.chi0 y = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have := hA.chi0_support h
  rw [Metric.mem_ball, dist_zero_right] at this
  linarith

/-- Advection at `x` depends only on the velocity at `x`. -/
theorem advect_congr_point {u v : R2 → R2} {x : R2} (h : u x = v x) (g : R2 → ℝ) :
    advect u g x = advect v g x := by
  simp only [advect, h]

/-- The datum is the profile form with `c = -A_0 / N_0`, `N = N_0`, profile `sin`, cutoff `χ_0` and
direction `e_1`. -/
theorem thetaIn_eq_thetaZeroOf (P : DesignParams) :
    thetaIn P.A0 P.chi0 = thetaZeroOf (-(P.A0 / P.N0)) P.N0 Real.sin P.chi0 (e 1) := by
  funext x
  rw [thetaIn, thetaZeroOf, inner_e_left]
  rfl

/-- For odd `F` and radial `χ`, the profile form is odd in `x`. -/
theorem thetaZeroOf_odd {F : ℝ → ℝ} {χ : R2 → ℝ} (hF : ∀ s, F (-s) = -F s) (hχ : IsRadial χ)
    (c N : ℝ) (eh x : R2) : thetaZeroOf c N F χ eh (-x) =
      -thetaZeroOf c N F χ eh x := by
  simp only [thetaZeroOf, inner_neg_right, mul_neg, hF, hχ (-x) x (norm_neg x)]
  ring

/-- The profile form vanishes where the cutoff does. -/
theorem thetaZeroOf_eq_zero {F : ℝ → ℝ} {χ : R2 → ℝ} (c N : ℝ) (eh : R2) {x : R2}
    (hx : χ x = 0) :
    thetaZeroOf c N F χ eh x = 0 := by cas

/-- For an admissible design the datum `thetaIn` is differentiable everywhere. -/
theorem thetaIn_differentiableAt {P : DesignParams} (hA : P.Admissible) (x : R2) :
    DifferentiableAt ℝ (thetaIn P.A0 P.chi0) x := by
  rw [thetaIn_eq_thetaZeroOf]
  exact (hasFDerivAt_thetaZeroOf Real.differentiable_sin
    (hA.chi0_cutoff.1.differentiable (by simp)) _ _ _ x).differentiableAt

/-- For an admissible design, the datum frequency `N_0` is positive. -/
theorem N0_pos {P : DesignParams} (hA : P.Admissible) : 0 < P.N0 := by
  unfold DesignParams.N0 datumN0
  have h : 0 < Real.sqrt P.A0 / 2 := by
    have := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hA.one_le_A0)
    linarith
  exact_mod_cast Nat.ceil_pos.2 h

/-- For an admissible design, the profile vanishes at zero. -/
theorem F_zero {P : DesignParams} (hA : P.Admissible) : P.F 0 = 0 := by
  have := hA.F_linear 0 (by rw [abs_zero]; exact hA.s0_pos.le)
  exact this

/-- For an admissible design, the profile has slope one at zero. -/
theorem deriv_F_zero {P : DesignParams} (hA : P.Admissible) : deriv P.F 0 = 1 := by
  have hev : P.F =ᶠ[𝓝 0] fun s ↦ s := by
    have ho : IsOpen {s : ℝ | |s| < P.s0} := isOpen_lt continuous_abs continuous_const
    filter_upwards [ho.mem_nhds (show |(0 : ℝ)| < P.s0 by rw [abs_zero]; exact hA.s0_pos)] with s hs
    exact hA.F_linear s hs.le
  rw [hev.deriv_eq, deriv_id'']

/-- At the origin, with `F 0 = 0`, `F' 0 = 1` and `χ 0 = 1`, the profile form has derivative
`c N ⟨ê, ·⟩`: the base gradient there is `c N ê`. -/
theorem hasFDerivAt_thetaZeroOf_origin {F : ℝ → ℝ} {χ : R2 → ℝ} (hF : Differentiable ℝ F)
    (hχ : Differentiable ℝ χ) (hF0 : F 0 = 0) (hF1 : deriv F 0 = 1) (hχ0 : χ 0 = 1) (c N : ℝ)
    (eh : R2) : HasFDerivAt (thetaZeroOf c N F χ eh)
      ((c * N) • (innerSL ℝ eh : R2 →L[ℝ] ℝ)) 0 := by
  have h := hasFDerivAt_thetaZeroOf hF hχ c N eh 0
  rw [inner_zero_right, mul_zero, hF0, hF1, hχ0, mul_zero, zero_smul, zero_add, one_smul, one_smul,
    smul_smul] at h
  exact h

/-- `innerSL` is homogeneous in its vector. -/
theorem innerSL_smul (a : ℝ) (v : R2) :
    (innerSL ℝ (a • v) : R2 →L[ℝ] ℝ) = a • (innerSL ℝ v : R2 →L[ℝ] ℝ) := by norm_num

end BaseCalculus

end AffineCore.Assembly
