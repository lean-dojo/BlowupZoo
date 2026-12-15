/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.NearBounds
public import EulerBlowup.Boundary.Stability.ResidualFarTerms
public import PDE.Analysis.Calculus.Taylor.StarVanishing
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Analysis.Calculus.PowerBounds
import BoussinesqBlowup.Boundary.Stream.ProfileStream

/-!
# Factors of the expansion of the profile velocity near the origin

## Motivation

The expansion of the 3D velocity of the truncated profile near the wall point is a sum of
products. How large are the factors and their derivatives near the origin: the geometric
factors of the cylinder, the stream function of the Boussinesq profile and the correction
profile? (step 4 of the Euler outline, the comparison of Part I, Section 6.4.5; question
`bb-euler`)

## The idea

The second-order expansion of the 3D velocity of the truncated profile near the wall point
(`ProfileVelocityExpansion.lean`) is a sum of products of the error stream `Ê`, the profile
stream `ψ̄`, the inverse integrating factor `w = r^{-1/2}` and the cancellation
`g = (C_l/2) x₁ w³ - (w - 1)`. This file collects the point bounds of these factors on the half
disc `{x₁ > 0, |x| < 2}`:

* two integration lemmas: from the vertical axis (`abs_le_mul_of_axis_near`) and from the origin
  (`abs_le_mul_pow_of_tendsto`);
* functions of `x₁` (`PDE.HasPointBounds.comp_coord_one`), `w`, its powers and
  `g = (w - 1)² (w + 2)/2` with their derivatives;
* the profile stream: `|ψ̄| ≲ x₀x₁`, `|∂₀ψ̄| ≲ x₁`, `|∂₁ψ̄| ≲ x₀`, bounded second and third
  derivatives, `|∂₀²ψ̄|, |∂₁²ψ̄| ≲ x₀` (`exists_streamFunction_near_bounds`).

The cancellation is Part I (6.48): the horizontal geometric terms `-(w - 1) ∂₁Φ + (c/2) Φ w³`
of the 3D velocity combine into `∂₁Φ g + (c/2) w³ (Φ - x₁ ∂₁Φ)`, and `g` vanishes to second
order in `x₁`.

## Main results

* `wallCancellation` (definition): `g = (c/2) x₁ w³ - (w - 1)`; `wallCancellation_eq`:
  `g = (w - 1)² (w + 2)/2` where `r > 0`; `hasPointBounds_wallCancellation`: `|g| ≤ 8 c² x₁²`
  and `‖Dg‖ ≤ 24 c² |x₁|` for `|c x₁| ≤ 1/4`; `hasPointBounds_partialDeriv_wallCancellation`:
  `|∂ₖg| ≤ 24 c² |x₁|` and `‖D∂ₖg‖ ≤ 84 c²` (all scales and points with `|c x₁| ≤ 1/4`).
* `inverseFactor_bounds_of_abs_le`: `1/2 ≤ w ≤ 2` and `|w - 1| ≤ 2 |c x₁|` for `|c x₁| ≤ 1/4`;
  `hasPointBounds_inverseFactor_pow`, `partialDeriv_inverseFactor_pow`: the powers of `w`;
  `radius_bounds_of_abs_le`: `3/4 ≤ r ≤ 5/4`.
* `FrozenProfile.Spec.exists_streamFunction_near_bounds`: the bounds of the profile stream on
  the half disc stated above; `FrozenProfile.Spec.exists_streamFunction_factor_bounds`: the
  point bounds of `∂₁ψ̄`, `∂₀ψ̄`, `∂ₖ∂ⱼψ̄`, `f = ψ̄ - x₁ ∂₁ψ̄` and `∂ₖf` (all profiles with
  `P.Spec`).
* `exists_correctionProfile_near_bounds`: `|∂ₗ∂ₖκ| ≤ C |y|²` and `‖D∂ₗ∂ₖκ‖ ≤ C |y|` for
  `|y| ≤ 2`; `tendsto_correctionProfile_zero`: `κ` and its first derivatives tend to `0` at the
  origin (one function, the correction profile of Part I, Proposition 6.9).
* `abs_le_mul_of_axis_near`, `abs_le_mul_abs_of_axis_near`, `abs_le_mul_pow_of_tendsto`: the
  integration lemmas (all functions with the stated derivative bounds);
  `PDE.HasPointBounds.comp_coord_one`: functions of the second coordinate.

## Relations

The inverse factor `inverseFactor` and the radius are defined in
`Velocity/RescaledVelocity.lean` and `RescaledSystem.lean`, the correction profile
`correctionProfile` in `Localized/CorrectionProfile.lean`. The regularity and the symmetry of
the profile stream come from `P.Spec`.

`ProfileVelocityExpansion.lean` uses the bounds of `w`, `g` and of the stream factors.
`ProfileVelocityExpansionSource.lean`, `ProfileVelocityExpansionStream.lean` and
`ProfileVelocityExpansionHessian.lean` use the integration lemmas and the bounds of the
correction profile. `CouplingSourceVelocity.lean` uses `abs_le_mul_pow_of_tendsto`.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants `8`, `24` and `84` are
not sharp; the constants of the profile stream are not computed.
-/

@[expose] public noncomputable section

open PDE (iteratedPartialDeriv norm_fderiv_le_sum_norm_partialDeriv
  norm_le_mul_pow_succ_of_norm_fderiv_le partialDeriv_comp_coord partialDeriv_const
  partialDeriv_mul partialDeriv_partialDeriv_comm_at partialDeriv_sub)

open PDE (partialDeriv_congr_nhds partialDeriv_coord)

open PDE.Analysis (partialDeriv_coord_pow)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow PDE.Common
open scoped Topology

set_option linter.missingDocs true

/-! ### Functions of the second coordinate -/

/-- Point bounds of a function of the second coordinate from its derivative. -/
theorem _root_.PDE.HasPointBounds.comp_coord_one {F : ℝ → ℝ} {F' : ℝ} {x : ℝ^2} {v d : ℝ}
    (hF : HasDerivAt F F' (x 1)) (hv : |F (x 1)| ≤ v) (hd : |F'| ≤ d) :
    PDE.HasPointBounds (fun y : ℝ^2 ↦ F (y 1)) x v d where
  differentiableAt := hF.differentiableAt.comp x
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  abs_le := hv
  norm_fderiv_le := by
    refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
    rw [Fin.sum_univ_two, partialDeriv_comp_coord 0 1 hF.differentiableAt,
      partialDeriv_comp_coord 1 1 hF.differentiableAt, hF.deriv]
    simp [hd]

/-! ### Two integration lemmas near the origin -/

/-- **Integration from the vertical axis**: if `g` vanishes at the foot `(0, x₁)` of `x` and is
differentiable with `‖Dg‖ ≤ B` on the horizontal segment from the foot to `x`, then
`|g x| ≤ B x₀`. -/
theorem abs_le_mul_of_axis_near {g : ℝ^2 → ℝ} {B : ℝ} {x : ℝ^2} (hx0 : 0 ≤ x 0)
    (hd : ∀ y : ℝ^2, 0 ≤ y 0 → y 0 ≤ x 0 → y 1 = x 1 →
      DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ B)
    (haxis : g (x - x 0 • EuclideanSpace.single 0 (1 : ℝ)) = 0) : |g x| ≤ B * x 0 := by
  set z := x - x 0 • EuclideanSpace.single 0 (1 : ℝ) with hz
  obtain ⟨hz0, hz1, hxz⟩ := foot_apply x
  rw [← hz] at hz0 hz1 hxz
  have hseg : ∀ w ∈ segment ℝ z x, DifferentiableAt ℝ g w ∧ ‖fderiv ℝ g w‖ ≤ B := by
    intro w hw
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    refine hd _ ?_ ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz0]; positivity
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz0, mul_zero, zero_add]
      nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz1]
      rw [← add_mul, hab, one_mul]
  have hmv := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hseg w hw).1) (fun w hw ↦ (hseg w hw).2) (left_mem_segment ℝ z x)
    (right_mem_segment ℝ z x)
  rw [haxis, sub_zero, Real.norm_eq_abs, hxz, abs_of_nonneg hx0] at hmv
  exact hmv

/-- **Integration from the vertical axis, both sides**: if `g` vanishes at the foot `(0, x₁)` of
`x` and is differentiable with `‖Dg‖ ≤ B` on the horizontal segment between them, then
`|g x| ≤ B |x₀|`. -/
theorem abs_le_mul_abs_of_axis_near {g : ℝ^2 → ℝ} {B : ℝ} {x : ℝ^2}
    (hd : ∀ y : ℝ^2, |y 0| ≤ |x 0| → y 1 = x 1 →
      DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ B)
    (haxis : g (x - x 0 • EuclideanSpace.single 0 (1 : ℝ)) = 0) : |g x| ≤ B * |x 0| := by
  set z := x - x 0 • EuclideanSpace.single 0 (1 : ℝ) with hz
  obtain ⟨hz0, hz1, hxz⟩ := foot_apply x
  rw [← hz] at hz0 hz1 hxz
  have hseg : ∀ w ∈ segment ℝ z x, DifferentiableAt ℝ g w ∧ ‖fderiv ℝ g w‖ ≤ B := by
    intro w hw
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    refine hd _ ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz0, mul_zero, zero_add,
        abs_mul, abs_of_nonneg hb]
      nlinarith [abs_nonneg (x 0)]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz1]
      rw [← add_mul, hab, one_mul]
  have hmv := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hseg w hw).1) (fun w hw ↦ (hseg w hw).2) (left_mem_segment ℝ z x)
    (right_mem_segment ℝ z x)
  rw [haxis, sub_zero, Real.norm_eq_abs, hxz] at hmv
  exact hmv

/-- The half disc `{x₁ > 0, |x| < 2}` is open. -/
theorem isOpen_halfDisc : IsOpen {y : ℝ^2 | 0 < y 1 ∧ ‖y‖ < 2} :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).inter
    (isOpen_lt continuous_norm continuous_const)

/-- **Integration from the origin**: if `g → 0` at the origin from the open upper half-plane and
`‖Dg(y)‖ ≤ B |y|ᵐ` on the half disc `{y₁ > 0, |y| < 2}`, then `|g x| ≤ B |x|^{m+1}` there. -/
theorem abs_le_mul_pow_of_tendsto {g : ℝ^2 → ℝ} {B : ℝ} {m : ℕ} (hB : 0 ≤ B)
    (hd : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 →
      DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ B * ‖y‖ ^ m)
    (h0 : Tendsto g (𝓝[upperHalfPlane] 0) (𝓝 0)) {x : ℝ^2} (hx1 : 0 < x 1) (hx : ‖x‖ < 2) :
    |g x| ≤ B * ‖x‖ ^ (m + 1) := by
  set V : Set (ℝ^2) := {y | 0 < y 1 ∧ ‖y‖ < 2} with hV
  have hstar : ∀ y ∈ V, ∀ t ∈ Ioc (0 : ℝ) 1, (0 : ℝ^2) + t • (y - 0) ∈ V := by
    intro y hy t ht
    simp only [hV, Set.mem_ofPred_eq, zero_add, sub_zero, PiLp.smul_apply, smul_eq_mul, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht.1] at hy ⊢
    exact ⟨mul_pos ht.1 hy.1, (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy.2⟩
  have hsub : V ⊆ upperHalfPlane := fun y hy ↦ hy.1
  have h := norm_le_mul_pow_succ_of_norm_fderiv_le (p := 0) isOpen_halfDisc hstar
    (fun y hy ↦ (hd y hy.1 hy.2).1.differentiableWithinAt)
    (h0.mono_left (nhdsWithin_mono _ hsub)) hB (fun y hy ↦ by
      rw [sub_zero]; exact (hd y hy.1 hy.2).2) (show x ∈ V from ⟨hx1, hx⟩)
  rwa [Real.norm_eq_abs, sub_zero] at h

/-- A function smooth up to the boundary is bounded on the half discs. -/
theorem _root_.Boussinesq.IsSmoothToBoundary.exists_abs_le {f : ℝ^2 → ℝ}
    (hf : IsSmoothToBoundary 0 f) (R : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ upperHalfPlane, ‖y‖ ≤ R → |f y| ≤ B := by
  obtain ⟨F, hF, hfF⟩ := hf
  have hK : IsCompact ({y : ℝ^2 | 0 ≤ y 1} ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall 0 R).inter_left
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono inter_subset_left)
  refine ⟨max C 0, le_max_right _ _, fun y hy hyR ↦ ?_⟩
  rw [hfF hy, ← Real.norm_eq_abs]
  exact (hC y ⟨(le_of_lt (show 0 < y 1 from hy)), mem_closedBall_zero_iff.2 hyR⟩).trans
    (le_max_left _ _)

/-! ### The inverse integrating factor and the cancellation -/

section Factor

variable {c : ℝ}

/-- The derivative of the powers of `t ↦ (1 - c t)^{-1/2}`:
`((1 - c t)^{-n/2})' = n (c/2) (1 - c t)^{-(n+2)/2}`. -/
theorem hasDerivAt_inv_sqrt_pow (c : ℝ) {t : ℝ} (ht : 0 < 1 - c * t) (n : ℕ) :
    HasDerivAt (fun s ↦ ((Real.sqrt (1 - c * s))⁻¹) ^ n)
      (n * (c / 2) * ((Real.sqrt (1 - c * t))⁻¹) ^ (n + 2)) t := by
  have hq : 0 < Real.sqrt (1 - c * t) := Real.sqrt_pos.2 ht
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - c * s) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub 1
  have h2 := (h1.sqrt ht.ne').inv hq.ne'
  have h3 := h2.pow n
  convert h3 using 1
  have hq2 : Real.sqrt (1 - c * t) ^ 2 = 1 - c * t := Real.sq_sqrt ht.le
  rcases n with _ | n
  · simp
  · simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, Pi.inv_apply]
    field_simp
    have e : Real.sqrt (1 - c * t) ^ 3 * (Real.sqrt (1 - c * t))⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq.ne', one_pow]
    linear_combination (c * (Real.sqrt (1 - c * t))⁻¹ ^ n) * e

/-- The radius near the wall: `3/4 ≤ r ≤ 5/4` for `|c x₁| ≤ 1/4`. -/
theorem radius_bounds_of_abs_le {x : ℝ^2} (hx : |c * x 1| ≤ 1 / 4) :
    3 / 4 ≤ radius c x ∧ radius c x ≤ 5 / 4 := by
  have := abs_le.1 hx
  unfold radius
  constructor <;> linarith

/-- **The inverse integrating factor near the wall**: for `|c x₁| ≤ 1/4`,
`1/2 ≤ w ≤ 2` and `|w - 1| ≤ 2 |c x₁|`. -/
theorem inverseFactor_bounds_of_abs_le {x : ℝ^2} (hx : |c * x 1| ≤ 1 / 4) :
    1 / 2 ≤ inverseFactor c x ∧ inverseFactor c x ≤ 2 ∧
      |inverseFactor c x - 1| ≤ 2 * |c * x 1| := by
  obtain ⟨hr1, hr2⟩ := radius_bounds_of_abs_le hx
  have hr4 : 1 / 4 ≤ radius c x := by linarith
  refine ⟨?_, inverseFactor_le_two hr4, ?_⟩
  · unfold inverseFactor integratingFactor
    have hs : Real.sqrt (radius c x) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hs0 : 0 < Real.sqrt (radius c x) := Real.sqrt_pos.2 (by linarith)
    rw [le_inv_comm₀ (by norm_num) hs0]; linarith
  · have h := abs_inverseFactor_sub_one_le hr4
    have e : 1 - radius c x = c * x 1 := by unfold radius; ring
    rwa [e] at h

/-- The inverse integrating factor as a function of `x₁`. -/
theorem inverseFactor_eq_comp (c : ℝ) :
    inverseFactor c = fun y : ℝ^2 ↦ (Real.sqrt (1 - c * y 1))⁻¹ := rfl

/-- **Point bounds of the powers of `w`**: for `|c x₁| ≤ 1/4`, `wⁿ` has the bounds
`(2ⁿ, n |c| 2^{n+1})`. -/
theorem hasPointBounds_inverseFactor_pow {x : ℝ^2} (hx : |c * x 1| ≤ 1 / 4) (n : ℕ) :
    PDE.HasPointBounds (fun y ↦ inverseFactor c y ^ n) x (2 ^ n) (n * |c| * 2 ^ (n + 1)) := by
  obtain ⟨hw1, hw2, -⟩ := inverseFactor_bounds_of_abs_le hx
  obtain ⟨hr1, -⟩ := radius_bounds_of_abs_le hx
  have ht : 0 < 1 - c * x 1 := by unfold radius at hr1; linarith
  have hd := hasDerivAt_inv_sqrt_pow c ht n
  have hw : (Real.sqrt (1 - c * x 1))⁻¹ = inverseFactor c x := rfl
  have hw0 : 0 ≤ inverseFactor c x := by linarith
  refine PDE.HasPointBounds.comp_coord_one (F := fun s ↦ ((Real.sqrt (1 - c * s))⁻¹) ^ n)
    hd ?_ ?_
  · simp only [hw]
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ hw0 hw2 n
  · rw [hw, abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n),
      abs_of_nonneg (by positivity : 0 ≤ inverseFactor c x ^ (n + 2))]
    have hp : inverseFactor c x ^ (n + 2) ≤ 2 ^ (n + 2) := pow_le_pow_left₀ hw0 hw2 _
    have : (n : ℝ) * (|c| / 2) * inverseFactor c x ^ (n + 2) ≤ n * (|c| / 2) * 2 ^ (n + 2) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    calc _ ≤ (n : ℝ) * (|c| / 2) * 2 ^ (n + 2) := this
      _ = n * |c| * 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- The partial derivatives of the powers of `w`: `∂₀wⁿ = 0`, `∂₁wⁿ = n (c/2) w^{n+2}`. -/
theorem partialDeriv_inverseFactor_pow {x : ℝ^2} (hx : 0 < radius c x) (n : ℕ) (k : Fin 2) :
    (∂[k] (fun y ↦ inverseFactor c y ^ n)) x =
      if k = 1 then n * (c / 2) * inverseFactor c x ^ (n + 2) else 0 := by
  have ht : 0 < 1 - c * x 1 := hx
  have hd := hasDerivAt_inv_sqrt_pow c ht n
  rw [show (fun y ↦ inverseFactor c y ^ n) =
      fun y : ℝ^2 ↦ (fun s ↦ ((Real.sqrt (1 - c * s))⁻¹) ^ n) (y 1) from rfl,
    partialDeriv_comp_coord k 1 hd.differentiableAt, hd.deriv]
  fin_cases k <;> simp [inverseFactor_eq_comp]

/-- The cancellation `g = (c/2) x₁ w³ - (w - 1)`, Part I (6.48): the horizontal geometric terms
`-(w - 1) ∂₁Φ + (c/2) Φ w³` of the 3D velocity combine into `∂₁Φ g + (c/2) w³ (Φ - x₁ ∂₁Φ)`. -/
def wallCancellation (c : ℝ) (x : ℝ^2) : ℝ :=
  c / 2 * x 1 * inverseFactor c x ^ 3 - (inverseFactor c x - 1)

/-- `g = (w - 1)² (w + 2)/2` where `r > 0`, since `w² r = 1`. -/
theorem wallCancellation_eq {x : ℝ^2} (hx : 0 < radius c x) :
    wallCancellation c x = (inverseFactor c x - 1) ^ 2 * (inverseFactor c x + 2) / 2 := by
  have hq : 0 < Real.sqrt (radius c x) := Real.sqrt_pos.2 hx
  have hq2 : Real.sqrt (radius c x) ^ 2 = radius c x := Real.sq_sqrt hx.le
  unfold wallCancellation inverseFactor integratingFactor
  have hr : radius c x = 1 - c * x 1 := rfl
  have hcx : c * x 1 = 1 - Real.sqrt (radius c x) ^ 2 := by rw [hq2, hr]; ring
  field_simp
  rw [hcx]
  ring

/-- The one-variable profile of the cancellation. -/
private theorem wallCancellation_eq_comp (c : ℝ) :
    wallCancellation c = fun y : ℝ^2 ↦ (fun s ↦ c / 2 * s * ((Real.sqrt (1 - c * s))⁻¹) ^ 3 -
      ((Real.sqrt (1 - c * s))⁻¹ - 1)) (y 1) := rfl

/-- The derivative of the one-variable profile of the cancellation:
`g' = (3 c²/4) t w⁵`. -/
private theorem hasDerivAt_wallCancellation {t : ℝ} (ht : 0 < 1 - c * t) :
    HasDerivAt (fun s ↦ c / 2 * s * ((Real.sqrt (1 - c * s))⁻¹) ^ 3 -
      ((Real.sqrt (1 - c * s))⁻¹ - 1)) (3 * c ^ 2 / 4 * t * ((Real.sqrt (1 - c * t))⁻¹) ^ 5) t := by
  have h3 := hasDerivAt_inv_sqrt_pow c ht 3
  have h1 := hasDerivAt_inv_sqrt_pow c ht 1
  simp only [pow_one] at h1
  have hs : HasDerivAt (fun s : ℝ ↦ c / 2 * s) (c / 2) t := by
    simpa using (hasDerivAt_id t).const_mul (c / 2)
  have h := (hs.mul h3).sub (h1.sub_const 1)
  convert h using 1
  push_cast
  ring

/-- The derivative of `g'`: `g'' = (3c²/4) (w⁵ + (5c/2) t w⁷)`. -/
private theorem hasDerivAt_deriv_wallCancellation {t : ℝ} (ht : 0 < 1 - c * t) :
    HasDerivAt (fun s ↦ 3 * c ^ 2 / 4 * s * ((Real.sqrt (1 - c * s))⁻¹) ^ 5)
      (3 * c ^ 2 / 4 * (((Real.sqrt (1 - c * t))⁻¹) ^ 5 +
        5 * c / 2 * t * ((Real.sqrt (1 - c * t))⁻¹) ^ 7)) t := by
  have h5 := hasDerivAt_inv_sqrt_pow c ht 5
  have hs : HasDerivAt (fun s : ℝ ↦ 3 * c ^ 2 / 4 * s) (3 * c ^ 2 / 4) t := by
    simpa using (hasDerivAt_id t).const_mul (3 * c ^ 2 / 4)
  convert hs.mul h5 using 1
  push_cast
  ring

/-- `|(3c²/4) t a| ≤ 24 c² |t|` for `0 ≤ a ≤ 32`. -/
private theorem abs_three_quarters_mul_le {c t a : ℝ} (ha : a ≤ 32) (ha0 : 0 ≤ a) :
    |3 * c ^ 2 / 4 * t * a| ≤ 24 * c ^ 2 * |t| := by
  rw [abs_mul, abs_mul, abs_of_nonneg ha0,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * c ^ 2 / 4)]
  have h0 : 0 ≤ 3 * c ^ 2 / 4 * |t| := by positivity
  calc 3 * c ^ 2 / 4 * |t| * a ≤ 3 * c ^ 2 / 4 * |t| * 32 := mul_le_mul_of_nonneg_left ha h0
    _ = 24 * c ^ 2 * |t| := by ring

/-- **Point bounds of the cancellation** for `|c x₁| ≤ 1/4`:
`|g| ≤ 8 c² x₁²`, `‖Dg‖ ≤ 24 c² |x₁|`. -/
theorem hasPointBounds_wallCancellation {x : ℝ^2} (hx : |c * x 1| ≤ 1 / 4) :
    PDE.HasPointBounds (wallCancellation c) x (8 * c ^ 2 * x 1 ^ 2) (24 * c ^ 2 * |x 1|) := by
  obtain ⟨hw1, hw2, hw⟩ := inverseFactor_bounds_of_abs_le hx
  obtain ⟨hr1, -⟩ := radius_bounds_of_abs_le hx
  have hr : 0 < radius c x := by linarith
  have ht : 0 < 1 - c * x 1 := hr
  rw [wallCancellation_eq_comp]
  refine PDE.HasPointBounds.comp_coord_one (hasDerivAt_wallCancellation ht) ?_ ?_
  · have e := wallCancellation_eq hr
    rw [wallCancellation_eq_comp] at e
    simp only at e
    rw [e]
    have hw0 : 0 ≤ inverseFactor c x := by linarith
    have hsq : (inverseFactor c x - 1) ^ 2 ≤ (2 * |c * x 1|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith)]
    have e2 : (2 * |c * x 1|) ^ 2 = 4 * (c ^ 2 * x 1 ^ 2) := by
      rw [mul_pow, sq_abs, mul_pow]; ring
    rw [e2] at hsq
    have hc0 : 0 ≤ c ^ 2 * x 1 ^ 2 := by positivity
    nlinarith
  · have hW : (Real.sqrt (1 - c * x 1))⁻¹ = inverseFactor c x := rfl
    rw [hW]
    have hw5 : inverseFactor c x ^ 5 ≤ 32 := by
      calc inverseFactor c x ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) hw2 5
        _ = 32 := by norm_num
    exact abs_three_quarters_mul_le hw5 (by positivity)

/-- **Point bounds of the derivative of the cancellation** for `|c x₁| ≤ 1/4`:
`|∂ₖg| ≤ 24 c² |x₁|` and `‖D∂ₖg‖ ≤ 84 c²`. -/
theorem hasPointBounds_partialDeriv_wallCancellation {x : ℝ^2} (hx : |c * x 1| ≤ 1 / 4)
    (k : Fin 2) :
    PDE.HasPointBounds (∂[k] (wallCancellation c)) x (24 * c ^ 2 * |x 1|) (84 * c ^ 2) := by
  obtain ⟨hr1, -⟩ := radius_bounds_of_abs_le hx
  have hopen : ∀ᶠ y in 𝓝 x, |c * y 1| < 1 / 3 := by
    have hcont : Continuous fun y : ℝ^2 ↦ |c * y 1| := by fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (by linarith))
  -- `∂ₖg` is the function `[k = 1] (3c²/4) y₁ w⁵` near `x`
  have hev : ∂[k] (wallCancellation c) =ᶠ[𝓝 x] fun y : ℝ^2 ↦
      (if k = 1 then (1 : ℝ) else 0) *
        (fun s ↦ 3 * c ^ 2 / 4 * s * ((Real.sqrt (1 - c * s))⁻¹) ^ 5) (y 1) := by
    filter_upwards [hopen] with y hy
    have hty : 0 < 1 - c * y 1 := by have := abs_lt.1 hy; linarith
    rw [wallCancellation_eq_comp, partialDeriv_comp_coord k 1
      (hasDerivAt_wallCancellation hty).differentiableAt, (hasDerivAt_wallCancellation hty).deriv]
    simp
  refine PDE.HasPointBounds.congr ?_ hev.symm
  have ht : 0 < 1 - c * x 1 := by unfold radius at hr1; linarith
  obtain ⟨hw1, hw2, -⟩ := inverseFactor_bounds_of_abs_le hx
  have hW : (Real.sqrt (1 - c * x 1))⁻¹ = inverseFactor c x := rfl
  have hw0 : 0 ≤ inverseFactor c x := by linarith
  have h0 := (PDE.HasPointBounds.comp_coord_one (x := x)
    (hasDerivAt_deriv_wallCancellation ht) le_rfl le_rfl).const_mul (if k = 1 then (1 : ℝ) else 0)
  refine h0.mono ?_ ?_
  · have hk : |(if k = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    simp only [hW]
    have hw5 : inverseFactor c x ^ 5 ≤ 32 := by
      calc inverseFactor c x ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ hw0 hw2 5
        _ = 32 := by norm_num
    have hv : |3 * c ^ 2 / 4 * x 1 * inverseFactor c x ^ 5| ≤ 24 * c ^ 2 * |x 1| :=
      abs_three_quarters_mul_le hw5 (by positivity)
    calc _ ≤ 1 * |3 * c ^ 2 / 4 * x 1 * inverseFactor c x ^ 5| :=
          mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      _ ≤ 24 * c ^ 2 * |x 1| := by linarith
  · have hk : |(if k = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    simp only [hW]
    have hw5 : inverseFactor c x ^ 5 ≤ 32 := by
      calc inverseFactor c x ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ hw0 hw2 5
        _ = 32 := by norm_num
    have hw7 : inverseFactor c x ^ 7 ≤ 128 := by
      calc inverseFactor c x ^ 7 ≤ 2 ^ 7 := pow_le_pow_left₀ hw0 hw2 7
        _ = 128 := by norm_num
    have hct : |c * x 1| ≤ 1 / 4 := hx
    have hd : |3 * c ^ 2 / 4 * (inverseFactor c x ^ 5 + 5 * c / 2 * x 1 * inverseFactor c x ^ 7)|
        ≤ 84 * c ^ 2 := by
      have h1 : |inverseFactor c x ^ 5 + 5 * c / 2 * x 1 * inverseFactor c x ^ 7| ≤ 112 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ inverseFactor c x ^ 5)]
        have h7 : 0 ≤ inverseFactor c x ^ 7 := by positivity
        have : |5 * c / 2 * x 1 * inverseFactor c x ^ 7| ≤ 80 := by
          rw [show 5 * c / 2 * x 1 * inverseFactor c x ^ 7 =
            5 / 2 * ((c * x 1) * inverseFactor c x ^ 7) by ring, abs_mul, abs_mul,
            abs_of_nonneg h7]
          have : |c * x 1| * inverseFactor c x ^ 7 ≤ 1 / 4 * 128 :=
            mul_le_mul hct hw7 h7 (by norm_num)
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
          linarith
        linarith
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * c ^ 2 / 4)]
      calc 3 * c ^ 2 / 4 * |inverseFactor c x ^ 5 + 5 * c / 2 * x 1 * inverseFactor c x ^ 7|
          ≤ 3 * c ^ 2 / 4 * 112 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 84 * c ^ 2 := by ring
    calc _ ≤ 1 * |3 * c ^ 2 / 4 * (inverseFactor c x ^ 5 +
          5 * c / 2 * x 1 * inverseFactor c x ^ 7)| :=
          mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      _ ≤ 84 * c ^ 2 := by linarith

end Factor

/-! ### The profile stream near the origin -/

section Stream

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- The horizontal segment from the foot `(0, x₁)` to `x` stays in the half disc of `x`. -/
theorem norm_le_of_foot_segment {x y : ℝ^2} (hy0 : 0 ≤ y 0) (hyx : y 0 ≤ x 0) (hy1 : y 1 = x 1) :
    ‖y‖ ≤ ‖x‖ := by
  have hx0 : 0 ≤ x 0 := hy0.trans hyx
  have h1 := EuclideanSpace.norm_sq_fin_two y
  have h2 := EuclideanSpace.norm_sq_fin_two x
  have : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h1, h2, hy1]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this

/-- The horizontal segment between the foot `(0, x₁)` and `x` stays in the disc of `x`. -/
private theorem norm_le_of_abs_le {x y : ℝ^2} (hyx : |y 0| ≤ |x 0|) (hy1 : y 1 = x 1) :
    ‖y‖ ≤ ‖x‖ := by
  have h1 := EuclideanSpace.norm_sq_fin_two y
  have h2 := EuclideanSpace.norm_sq_fin_two x
  have hsq : y 0 ^ 2 ≤ x 0 ^ 2 := by
    rw [← sq_abs (y 0), ← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hyx 2
  have : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h1, h2, hy1]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this

/-- **The profile stream near the origin**: on `{x₁ > 0, |x| < 2}` the stream `ψ̄` is
`C⁴` with `|ψ̄| ≤ C |x₀| x₁`, `|∂₀ψ̄| ≤ C x₁`, `|∂₁ψ̄| ≤ C |x₀|`, second and third derivatives at
most `C`, and `|∂₀²ψ̄|, |∂₁²ψ̄| ≤ C |x₀|` (they are odd in `x₀`). -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_streamFunction_near_bounds
    (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 →
      ContDiffAt ℝ 4 P.streamFunction y ∧
      |P.streamFunction y| ≤ C * (|y 0| * y 1) ∧
      |(∂[0] P.streamFunction) y| ≤ C * y 1 ∧ |(∂[1] P.streamFunction) y| ≤ C * |y 0| ∧
      (∀ k l : Fin 2, |(∂[l] (∂[k] P.streamFunction)) y| ≤ C) ∧
      (∀ k l m : Fin 2, |(∂[m] (∂[l] (∂[k] P.streamFunction))) y| ≤ C) ∧
      |(∂[0] (∂[0] P.streamFunction)) y| ≤ C * |y 0| ∧
      |(∂[1] (∂[1] P.streamFunction)) y| ≤ C * |y 0| := by
  set ψ := P.streamFunction with hψdef
  have hJ := hP.isJetStream
  have hreg : ∀ y : ℝ^2, 0 < y 1 → ContDiffAt ℝ 4 ψ y := fun y hy ↦
    hJ.contDiffOn.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)
  -- decay of the quadrant potential of `ω̄`
  obtain ⟨M, hM0, hMn, -⟩ := hP.exists_sourceNorm_weight_vorticity_le hχ
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_mul
  have hdq := fun y (hy : 0 < y 1) ↦ hdec hM0 hP.vorticity_regular.contDiffOn.continuousOn
    (fun z hz ↦ hP.symmetric.vorticity_odd z hz) hMn y hy
  have hgerm : ∀ y : ℝ^2, 0 < y 1 → ψ =ᶠ[𝓝 y] GreenFunction.quadrantPotential P.vorticity :=
    fun y hy ↦ Filter.mem_of_superset (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)
      fun z hz ↦ hP.streamFunction_eqOn hz
  -- third derivatives
  have hS4 : IsSmoothToBoundary 4 ψ := IsSmoothToBoundary.of_contDiffOn hJ.contDiffOn
  have h3 : ∀ k l m : Fin 2, ∃ B, 0 ≤ B ∧ ∀ y ∈ upperHalfPlane, ‖y‖ ≤ 2 →
      |(∂[m] (∂[l] (∂[k] ψ))) y| ≤ B := fun k l m ↦
    ((((hS4.partialDeriv k).partialDeriv l).partialDeriv m).mono (Nat.zero_le _)).exists_abs_le 2
  choose B hB0 hB using h3
  set C₃ := ∑ k : Fin 2, ∑ l : Fin 2, ∑ m : Fin 2, B k l m with hC₃
  have hC₃0 : 0 ≤ C₃ := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
    Finset.sum_nonneg fun m _ ↦ hB0 k l m
  have hBle : ∀ k l m, B k l m ≤ C₃ := fun k l m ↦ by
    have e1 := Finset.single_le_sum (f := fun m ↦ B k l m) (fun m _ ↦ hB0 k l m)
      (Finset.mem_univ m)
    have e2 := Finset.single_le_sum (f := fun l ↦ ∑ m, B k l m)
      (fun l _ ↦ Finset.sum_nonneg fun m _ ↦ hB0 k l m) (Finset.mem_univ l)
    have e3 := Finset.single_le_sum (f := fun k ↦ ∑ l, ∑ m, B k l m)
      (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun m _ ↦ hB0 k l m)
      (Finset.mem_univ k)
    linarith
  -- the odd second derivatives
  have hodd : IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) ψ := hJ.odd
  have hσ : ∀ x ∈ upperHalfPlane, PDE.Common.coordinateReflection 0 x ∈ upperHalfPlane :=
    fun x hx ↦ coordinateReflection_mem_upperHalfPlane hx
  have hdiff : ∀ l : List (Fin 2), l.length ≤ 3 →
      DifferentiableOn ℝ (iteratedPartialDeriv l ψ) upperHalfPlane := fun l hl x hx ↦
    (hS4.differentiableAt l (by omega) hx).differentiableWithinAt
  have hp0 : IsReflectionEigenfunctionOn upperHalfPlane 0 1 (∂[0] ψ) := by
    have := hodd.partialDeriv_same isOpen_upperHalfPlane hσ (hdiff [] (by simp))
    simpa using this
  have hp00 : IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) (∂[0] (∂[0] ψ)) :=
    hp0.partialDeriv_same isOpen_upperHalfPlane hσ (hdiff [0] (by simp))
  have hp1 : IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) (∂[1] ψ) :=
    hodd.partialDeriv_of_ne isOpen_upperHalfPlane hσ (hdiff [] (by simp)) (by decide)
  have hp11 : IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) (∂[1] (∂[1] ψ)) :=
    hp1.partialDeriv_of_ne isOpen_upperHalfPlane hσ (hdiff [1] (by simp)) (by decide)
  have haxis : ∀ k : Fin 2, (k = 0 ∨ k = 1) → ∀ z : ℝ^2, z 0 = 0 → 0 < z 1 →
      (∂[k] (∂[k] ψ)) z = 0 := by
    intro k hk z hz0 hz1
    rcases hk with rfl | rfl
    · exact hp00.eq_zero_of_apply_eq_zero hz1 hz0
    · exact hp11.eq_zero_of_apply_eq_zero hz1 hz0
  refine ⟨Cd * M + 2 * C₃, by positivity, fun y hy1 hy2 ↦ ?_⟩
  obtain ⟨h2q, h1q, h0q, hvq⟩ := hdq y hy1
  have hρ : (1 + ‖y‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  have hCM : 0 ≤ Cd * M := by positivity
  have hle : Cd * M ≤ Cd * M + 2 * C₃ := by linarith
  have hg := hgerm y hy1
  have hy0 := abs_nonneg (y 0)
  have hxx : ∀ k : Fin 2, (k = 0 ∨ k = 1) →
      |(∂[k] (∂[k] ψ)) y| ≤ (Cd * M + 2 * C₃) * |y 0| := by
    intro k hk
    refine (abs_le_mul_abs_of_axis_near (B := 2 * C₃) (fun z hzx hz1 ↦ ?_)
      (haxis k hk _ (foot_apply y).1 (by rw [(foot_apply y).2.1]; exact hy1))).trans
      (by nlinarith [mul_nonneg hCM hy0])
    have hz1' : 0 < z 1 := hz1 ▸ hy1
    have hzn : ‖z‖ ≤ ‖y‖ := norm_le_of_abs_le hzx hz1
    refine ⟨((hreg z hz1').partialDeriv k (k := 3) (by norm_num) |>.partialDeriv k (k := 2)
      (by norm_num)).differentiableAt (by norm_num), ?_⟩
    refine (norm_fderiv_le_abs_add_abs _ z).trans ?_
    have e0 := (hB k k 0 z hz1' (by linarith)).trans (hBle k k 0)
    have e1 := (hB k k 1 z hz1' (by linarith)).trans (hBle k k 1)
    linarith
  refine ⟨hreg y hy1, ?_, ?_, ?_, fun k l ↦ ?_, fun k l m ↦ ?_, hxx 0 (Or.inl rfl),
    hxx 1 (Or.inr rfl)⟩
  · rw [hg.eq_of_nhds]
    calc _ ≤ Cd * M * |y 0| * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := hvq
      _ ≤ Cd * M * |y 0| * y 1 * 1 := by gcongr
      _ ≤ (Cd * M + 2 * C₃) * (|y 0| * y 1) := by nlinarith [mul_nonneg hy0 hy1.le]
  · rw [partialDeriv_congr_nhds 0 hg]
    calc _ ≤ Cd * M * y 1 * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := h0q
      _ ≤ Cd * M * y 1 * 1 := by gcongr
      _ ≤ (Cd * M + 2 * C₃) * y 1 := by nlinarith
  · rw [partialDeriv_congr_nhds 1 hg]
    calc _ ≤ Cd * M * |y 0| * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := h1q
      _ ≤ Cd * M * |y 0| * 1 := by gcongr
      _ ≤ (Cd * M + 2 * C₃) * |y 0| := by nlinarith
  · rw [partialDeriv_congr_nhds l (hg.partialDeriv k)]
    calc _ ≤ Cd * M * (1 + ‖y‖) ^ (-(1 / 32) : ℝ) := h2q k l
      _ ≤ Cd * M * 1 := by gcongr
      _ ≤ _ := by linarith
  · exact (hB k l m y hy1 hy2.le).trans ((hBle k l m).trans (by linarith))

/-- **Point bounds of the stream factors**: on `{x₁ > 0, |x| < 2}`, with `ρ = |x|`,
`∂₁ψ̄ : (K ρ, K)`, `∂₀ψ̄ : (K ρ, K)`, `∂ₖ∂ⱼψ̄ : (K, K)`, `f = ψ̄ - x₁ ∂₁ψ̄ : (K ρ³, K ρ²)` and
`∂ₖ f : (K ρ², K ρ)`; `f` and `∂₀f = ∂₀ψ̄ - x₁ ∂₀∂₁ψ̄` vanish at the origin, so these follow from
the third derivatives by integration from the origin. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_streamFunction_factor_bounds
    (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 →
      PDE.HasPointBounds (∂[1] P.streamFunction) y (K * ‖y‖) K ∧
      PDE.HasPointBounds (∂[0] P.streamFunction) y (K * ‖y‖) K ∧
      (∀ k j : Fin 2, PDE.HasPointBounds (∂[k] (∂[j] P.streamFunction)) y K K) ∧
      PDE.HasPointBounds (fun z ↦ P.streamFunction z - z 1 * (∂[1] P.streamFunction) z) y
        (K * ‖y‖ ^ 3) (K * ‖y‖ ^ 2) ∧
      ∀ k : Fin 2, PDE.HasPointBounds
        (∂[k] fun z ↦ P.streamFunction z - z 1 * (∂[1] P.streamFunction) z) y
        (K * ‖y‖ ^ 2) (K * ‖y‖) := by
  obtain ⟨C, hC, hb⟩ := hP.exists_streamFunction_near_bounds hχ
  set ψ := P.streamFunction with hψ
  have hco : ∀ x : ℝ^2, ∀ j : Fin 2, |x j| ≤ ‖x‖ := fun x j ↦ by
    simpa using PiLp.norm_apply_le x j
  have hreg : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → ContDiffAt ℝ 4 ψ y := fun y h1 h2 ↦ (hb y h1 h2).1
  -- point bounds of the first and second derivatives
  have hP1 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → ∀ j : Fin 2, PDE.HasPointBounds (∂[j] ψ) y
      (C * ‖y‖) (2 * C) := by
    intro y h1 h2 j
    obtain ⟨hr, -, h0q, h1q, h2q, -⟩ := hb y h1 h2
    refine ⟨((hr.partialDeriv j (k := 3) (by norm_num)).differentiableAt (by norm_num)), ?_,
      (norm_fderiv_le_abs_add_abs _ y).trans (by linarith [h2q j 0, h2q j 1])⟩
    fin_cases j
    · exact h0q.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hco y 1)) hC)
    · exact h1q.trans (mul_le_mul_of_nonneg_left (hco y 0) hC)
  have hP2 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → ∀ k j : Fin 2,
      PDE.HasPointBounds (∂[k] (∂[j] ψ)) y C (2 * C) := by
    intro y h1 h2 k j
    obtain ⟨hr, -, -, -, h2q, h3q, -⟩ := hb y h1 h2
    exact ⟨(((hr.partialDeriv j (k := 3) (by norm_num)).partialDeriv k (k := 2)
      (by norm_num)).differentiableAt (by norm_num)), h2q j k,
      (norm_fderiv_le_abs_add_abs _ y).trans (by linarith [h3q j k 0, h3q j k 1])⟩
  -- the factor `g₀ = ∂₀ψ̄ - x₁ ∂₀∂₁ψ̄ = ∂₀ f`
  set g₀ : ℝ^2 → ℝ := fun z ↦ (∂[0] ψ) z - z 1 * (∂[0] (∂[1] ψ)) z with hg₀
  have hcoord1 : ∀ y : ℝ^2, PDE.HasPointBounds (fun z : ℝ^2 ↦ z 1) y ‖y‖ 1 := fun y ↦
    (hasPointBounds_coord 1 y).mono (hco y 1) le_rfl
  have hd0 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → ∀ k : Fin 2, (∂[k] g₀) y =
      (∂[k] (∂[0] ψ)) y - (if k = 1 then 1 else 0) * (∂[0] (∂[1] ψ)) y -
        y 1 * (∂[k] (∂[0] (∂[1] ψ))) y := by
    intro y h1 h2 k
    have hd1 := (hP1 y h1 h2 0).differentiableAt
    have hd2 := (hP2 y h1 h2 0 1).differentiableAt
    rw [hg₀, partialDeriv_sub (g := fun z ↦ z 1 * (∂[0] (∂[1] ψ)) z) hd1
      ((hcoord1 y).differentiableAt.mul hd2),
      partialDeriv_mul (hcoord1 y).differentiableAt hd2, partialDeriv_coord]
    ring
  have hsym : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 →
      (∂[1] (∂[0] ψ)) y = (∂[0] (∂[1] ψ)) y := fun y h1 h2 ↦
    partialDeriv_partialDeriv_comm_at 1 0 ((hreg y h1 h2).of_le (by norm_num))
  have hDg₀ : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 →
      DifferentiableAt ℝ g₀ y ∧ ‖fderiv ℝ g₀ y‖ ≤ 3 * C * ‖y‖ ^ 1 := by
    intro y h1 h2
    obtain ⟨-, -, -, -, -, h3q, h00, -⟩ := hb y h1 h2
    refine ⟨(hP1 y h1 h2 0).differentiableAt.sub ((hcoord1 y).differentiableAt.mul
      (hP2 y h1 h2 0 1).differentiableAt), (norm_fderiv_le_abs_add_abs _ y).trans ?_⟩
    rw [hd0 y h1 h2 0, hd0 y h1 h2 1, hsym y h1 h2]
    simp only [zero_ne_one, ite_false, zero_mul, sub_zero, ite_true, one_mul, sub_self,
      zero_sub, abs_neg, pow_one]
    have e1 := h3q 1 0 0
    have e2 := h3q 1 0 1
    have hy1 : |y 1| ≤ ‖y‖ := hco y 1
    have h3 : |(∂[0] (∂[0] ψ)) y - y 1 * (∂[0] (∂[0] (∂[1] ψ))) y| ≤ 2 * C * ‖y‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul hy1 e1 (abs_nonneg _) (norm_nonneg _)
      nlinarith [hco y 0]
    have h4 : |y 1 * (∂[1] (∂[0] (∂[1] ψ))) y| ≤ C * ‖y‖ := by
      rw [abs_mul]; nlinarith [mul_le_mul hy1 e2 (abs_nonneg _) (norm_nonneg _)]
    linarith
  have hsq : ∀ f : ℝ^2 → ℝ, ∀ B : ℝ, (∀ x : ℝ^2, 0 < x 1 → ‖x‖ < 2 → |f x| ≤ B * ‖x‖) →
      Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro f B hf
    have hl : Tendsto (fun x : ℝ^2 ↦ B * ‖x‖) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ^2 ↦ B * ‖x‖) (𝓝 0) (𝓝 (B * ‖(0 : ℝ^2)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ‖f x‖ ≤ B * ‖x‖ := by
      have hb2 : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ‖x‖ < 2 :=
        Filter.mem_of_superset (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ^2)
          (by norm_num : (0 : ℝ) < 2))) fun x hx ↦ mem_ball_zero_iff.1 hx
      filter_upwards [hb2, self_mem_nhdsWithin] with x hx2 hx
      rw [Real.norm_eq_abs]; exact hf x hx hx2
    exact squeeze_zero_norm' hev hl
  have hg₀lim : Tendsto g₀ (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    refine hsq _ (2 * C) fun x h1 h2 ↦ ?_
    obtain ⟨-, -, h0q, -, h2q, -⟩ := hb x h1 h2
    have hx1 : |x 1| ≤ ‖x‖ := hco x 1
    have : |x 1 * (∂[0] (∂[1] ψ)) x| ≤ C * ‖x‖ := by
      rw [abs_mul]; nlinarith [mul_le_mul hx1 (h2q 1 0) (abs_nonneg _) (norm_nonneg _)]
    have h0' : |(∂[0] ψ) x| ≤ C * ‖x‖ :=
      h0q.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx1) hC)
    exact (abs_sub _ _).trans (by linarith)
  have hg₀b : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → |g₀ y| ≤ 3 * C * ‖y‖ ^ 2 := fun y h1 h2 ↦
    abs_le_mul_pow_of_tendsto (m := 1) (by positivity) hDg₀ hg₀lim h1 h2
  -- the factor `f`
  set f : ℝ^2 → ℝ := fun z ↦ ψ z - z 1 * (∂[1] ψ) z with hf
  have hdf : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → ∀ k : Fin 2, (∂[k] f) y =
      if k = 0 then g₀ y else -(y 1 * (∂[1] (∂[1] ψ)) y) := by
    intro y h1 h2 k
    have hd1 := ((hreg y h1 h2).differentiableAt (by norm_num))
    have hd2 := (hP1 y h1 h2 1).differentiableAt
    rw [hf, partialDeriv_sub (g := fun z ↦ z 1 * (∂[1] ψ) z) hd1
      ((hcoord1 y).differentiableAt.mul hd2),
      partialDeriv_mul (hcoord1 y).differentiableAt hd2, partialDeriv_coord]
    fin_cases k
    · simp [hg₀]
    · simp
  have hDf : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 →
      DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ 4 * C * ‖y‖ ^ 2 := by
    intro y h1 h2
    obtain ⟨-, -, -, -, -, -, -, h11⟩ := hb y h1 h2
    refine ⟨((hreg y h1 h2).differentiableAt (by norm_num)).sub ((hcoord1 y).differentiableAt.mul
      (hP1 y h1 h2 1).differentiableAt), (norm_fderiv_le_abs_add_abs _ y).trans ?_⟩
    rw [hdf y h1 h2 0, hdf y h1 h2 1]
    simp only [ite_true, one_ne_zero, ite_false, abs_neg]
    have := hg₀b y h1 h2
    have h' : |y 1 * (∂[1] (∂[1] ψ)) y| ≤ C * ‖y‖ ^ 2 := by
      rw [abs_mul, sq]
      have h1' := mul_le_mul (hco y 1) h11 (abs_nonneg _) (norm_nonneg _)
      have h2' := mul_le_mul_of_nonneg_left (hco y 0) (mul_nonneg (norm_nonneg y) hC)
      nlinarith
    linarith
  have hflim : Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    refine hsq _ (4 * C) fun x h1 h2 ↦ ?_
    obtain ⟨-, hv, -, h1q, -⟩ := hb x h1 h2
    have hx0 : |x 0| ≤ ‖x‖ := hco x 0
    have hx1 : |x 1| ≤ ‖x‖ := hco x 1
    have hx2' : ‖x‖ ≤ 2 := le_of_lt h2
    have ha : |ψ x| ≤ 2 * C * ‖x‖ := by
      refine hv.trans ?_
      have : |x 0| * x 1 ≤ ‖x‖ * 2 := mul_le_mul hx0 ((le_abs_self _).trans (hx1.trans hx2'))
        (le_of_lt h1) (norm_nonneg _)
      nlinarith
    have hb' : |x 1 * (∂[1] ψ) x| ≤ 2 * C * ‖x‖ := by
      rw [abs_mul]
      have := mul_le_mul (hx1.trans hx2') h1q (abs_nonneg _) (by norm_num)
      nlinarith
    exact (abs_sub _ _).trans (by linarith)
  have hfb : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → |f y| ≤ 4 * C * ‖y‖ ^ 3 := fun y h1 h2 ↦
    abs_le_mul_pow_of_tendsto (m := 2) (by positivity) hDf hflim h1 h2
  refine ⟨4 * C, by positivity, fun y h1 h2 ↦ ⟨(hP1 y h1 h2 1).mono (by nlinarith [norm_nonneg y])
    (by linarith), (hP1 y h1 h2 0).mono (by nlinarith [norm_nonneg y]) (by linarith),
    fun k j ↦ (hP2 y h1 h2 k j).mono (by linarith) (by linarith),
    ⟨(hDf y h1 h2).1, hfb y h1 h2, (hDf y h1 h2).2⟩, fun k ↦ ?_⟩⟩
  -- the derivatives of `f`
  have hopen : IsOpen {z : ℝ^2 | 0 < z 1 ∧ ‖z‖ < 2} := isOpen_halfDisc
  have hev : ∂[k] f =ᶠ[𝓝 y] fun z ↦ if k = 0 then g₀ z else -(z 1 * (∂[1] (∂[1] ψ)) z) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨h1, h2⟩) fun z hz ↦ hdf z hz.1 hz.2 k
  refine PDE.HasPointBounds.congr ?_ hev.symm
  fin_cases k
  · simp only [Fin.zero_eta, ite_true]
    exact ⟨(hDg₀ y h1 h2).1, (hg₀b y h1 h2).trans (by nlinarith [norm_nonneg y]),
      (hDg₀ y h1 h2).2.trans (by rw [pow_one]; nlinarith [norm_nonneg y])⟩
  · simp only [Fin.mk_one, one_ne_zero, ite_false]
    obtain ⟨-, -, -, -, -, -, -, h11⟩ := hb y h1 h2
    have h11' : PDE.HasPointBounds (∂[1] (∂[1] ψ)) y (C * ‖y‖) (2 * C) :=
      ⟨(hP2 y h1 h2 1 1).differentiableAt, h11.trans (mul_le_mul_of_nonneg_left (hco y 0) hC),
        (hP2 y h1 h2 1 1).norm_fderiv_le⟩
    have hm := (hcoord1 y).mul h11'
    refine hm.neg.mono ?_ ?_
    · nlinarith [norm_nonneg y]
    · nlinarith [norm_nonneg y]

end Stream

/-! ### The correction profile near the origin -/

section Correction

/-- The polynomial `-x₀x₁³/6` of the correction profile on the unit disc. -/
private def kappaPoly (y : ℝ^2) : ℝ := -(1 / 6) * (y 0 * y 1 ^ 3)

private theorem partialDeriv_kappaPoly (k : Fin 2) :
    ∂[k] kappaPoly = fun z ↦ if k = 0 then -(1 / 6) * z 1 ^ 3 else -(1 / 2) * (z 0 * z 1 ^ 2) := by
  funext z
  have hp : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 1 ^ 3) z := (differentiableAt_apply_coord 1 z).pow 3
  have h := partialDeriv_mul (i := k) (differentiableAt_apply_coord 0 z) hp
  unfold kappaPoly
  simp only [PDE.partialDeriv_const_mul_fun]
  rw [h, partialDeriv_coord, partialDeriv_coord_pow]
  fin_cases k
  · simp
  · simp; ring

private theorem partialDeriv_partialDeriv_kappaPoly (k l : Fin 2) :
    ∂[l] (∂[k] kappaPoly) = fun z ↦
      if k = 0 then (if l = 0 then 0 else -(1 / 2) * z 1 ^ 2)
      else (if l = 0 then -(1 / 2) * z 1 ^ 2 else -(z 0 * z 1)) := by
  funext z
  rw [partialDeriv_kappaPoly]
  fin_cases k
  · simp only [Fin.zero_eta, ite_true]
    simp only [PDE.partialDeriv_const_mul_fun]
    rw [partialDeriv_coord_pow]
    fin_cases l
    · simp
    · simp; ring
  · simp only [Fin.mk_one, one_ne_zero, ite_false]
    have hp : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 1 ^ 2) z :=
      (differentiableAt_apply_coord 1 z).pow 2
    simp only [PDE.partialDeriv_const_mul_fun]
    rw [partialDeriv_mul (differentiableAt_apply_coord 0 z) hp, partialDeriv_coord,
      partialDeriv_coord_pow]
    fin_cases l
    · simp
    · simp; ring

/-- The correction profile is the polynomial near each point of the open unit disc. -/
private theorem correctionProfile_eventuallyEq_kappaPoly {y : ℝ^2} (hy : ‖y‖ < 1) :
    correctionProfile =ᶠ[𝓝 y] kappaPoly := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
  rw [correctionProfile, SobolevSpace.Approximation.radialCutoff_eq_one one_pos
    (mem_ball_zero_iff.1 hz).le, kappaPoly]
  ring

/-- **The correction profile near the origin**: for `|y| ≤ 2`, `|∂ₗ∂ₖκ| ≤ C |y|²` and
`‖D∂ₗ∂ₖκ‖ ≤ C |y|`; on the unit disc `κ = -x₀x₁³/6`, beyond it `κ` is smooth. -/
theorem exists_correctionProfile_near_bounds : ∃ C, 0 ≤ C ∧ ∀ y : ℝ^2, ‖y‖ ≤ 2 →
    ∀ k l : Fin 2, |(∂[l] (∂[k] correctionProfile)) y| ≤ C * ‖y‖ ^ 2 ∧
      ‖fderiv ℝ (∂[l] (∂[k] correctionProfile)) y‖ ≤ C * ‖y‖ := by
  have hκ : ContDiff ℝ 4 correctionProfile := by exact_mod_cast contDiff_correctionProfile 4
  have h2 : ∀ k l : Fin 2, ContDiff ℝ 2 (∂[l] (∂[k] correctionProfile)) := fun k l ↦
    (hκ.partialDeriv k (k := 3) (by norm_num)).partialDeriv l (k := 2) (by norm_num)
  have hK : IsCompact (Metric.closedBall (0 : ℝ^2) 2) := isCompact_closedBall 0 _
  have hb : ∀ k l : Fin 2, ∃ B, 0 ≤ B ∧ ∀ y ∈ Metric.closedBall (0 : ℝ^2) 2,
      |(∂[l] (∂[k] correctionProfile)) y| ≤ B ∧
        ‖fderiv ℝ (∂[l] (∂[k] correctionProfile)) y‖ ≤ B := by
    intro k l
    obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (h2 k l).continuous.continuousOn
    obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn
      ((h2 k l).continuous_fderiv (by norm_num)).continuousOn
    refine ⟨max (max B₁ B₂) 0, le_max_right _ _, fun y hy ↦ ⟨?_, ?_⟩⟩
    · rw [← Real.norm_eq_abs]
      exact (hB₁ y hy).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hB₂ y hy).trans ((le_max_right _ _).trans (le_max_left _ _))
  choose B hB0 hB using hb
  set C := 2 + ∑ k : Fin 2, ∑ l : Fin 2, B k l with hC
  have hC0 : 0 ≤ C := by
    have : 0 ≤ ∑ k : Fin 2, ∑ l : Fin 2, B k l :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hB0 k l
    linarith
  have hBle : ∀ k l, B k l ≤ C := fun k l ↦ by
    have e1 := Finset.single_le_sum (f := fun l ↦ B k l) (fun l _ ↦ hB0 k l)
      (Finset.mem_univ l)
    have e2 := Finset.single_le_sum (f := fun k ↦ ∑ l, B k l)
      (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hB0 k l) (Finset.mem_univ k)
    simp only [hC]
    linarith
  refine ⟨C, hC0, fun y hy k l ↦ ?_⟩
  rcases lt_or_ge ‖y‖ 1 with hy1 | hy1
  · -- the polynomial
    have hev := correctionProfile_eventuallyEq_kappaPoly hy1
    have hev2 : ∂[l] (∂[k] correctionProfile) =ᶠ[𝓝 y] ∂[l] (∂[k] kappaPoly) :=
      (hev.partialDeriv k).partialDeriv l
    rw [hev2.eq_of_nhds, hev2.fderiv_eq, partialDeriv_partialDeriv_kappaPoly]
    have h0 : |y 0| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 0
    have h1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
    have hn := norm_nonneg y
    have hq1 : |y 1| ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hq01 : |y 0| * |y 1| ≤ ‖y‖ ^ 2 := by nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
    have hq1' : y 1 ^ 2 ≤ ‖y‖ ^ 2 := by rw [← sq_abs]; exact hq1
    have hC2 : 2 ≤ C := by
      have : 0 ≤ ∑ k : Fin 2, ∑ l : Fin 2, B k l :=
        Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hB0 k l
      linarith
    constructor
    · fin_cases k <;> fin_cases l <;> simp [abs_mul, sq_abs] <;> nlinarith
    · refine (norm_fderiv_le_abs_add_abs _ y).trans ?_
      fin_cases k <;> fin_cases l
      · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, partialDeriv_const, abs_zero, add_zero]
        positivity
      · simp only [Fin.zero_eta, Fin.mk_one, ite_true, one_ne_zero, ite_false]
        simp only [PDE.partialDeriv_const_mul_fun]
        rw [partialDeriv_coord_pow, partialDeriv_coord_pow]
        simp
        nlinarith
      · simp only [Fin.zero_eta, Fin.mk_one, ite_true, one_ne_zero, ite_false]
        simp only [PDE.partialDeriv_const_mul_fun]
        rw [partialDeriv_coord_pow, partialDeriv_coord_pow]
        simp
        nlinarith
      · simp only [Fin.mk_one, one_ne_zero, ite_false]
        simp only [PDE.partialDeriv_neg_fun]
        rw [partialDeriv_mul (differentiableAt_apply_coord 0 y) (differentiableAt_apply_coord 1 y),
          partialDeriv_mul (differentiableAt_apply_coord 0 y) (differentiableAt_apply_coord 1 y)]
        simp
        nlinarith
  · -- away from the origin
    obtain ⟨e1, e2⟩ := hB k l y (mem_closedBall_zero_iff.2 hy)
    have hsq : 1 ≤ ‖y‖ ^ 2 := by nlinarith
    constructor
    · calc _ ≤ B k l := e1
        _ ≤ C := hBle k l
        _ ≤ C * ‖y‖ ^ 2 := le_mul_of_one_le_right hC0 hsq
    · calc _ ≤ B k l := e2
        _ ≤ C := hBle k l
        _ ≤ C * ‖y‖ := le_mul_of_one_le_right hC0 hy1

/-- The correction profile and its first derivatives vanish at the origin, so they tend to `0`
there. -/
theorem tendsto_correctionProfile_zero :
    Tendsto correctionProfile (𝓝 (0 : ℝ^2)) (𝓝 0) ∧
      ∀ k : Fin 2, Tendsto (∂[k] correctionProfile) (𝓝 (0 : ℝ^2)) (𝓝 0) := by
  have hκ : ContDiff ℝ 4 correctionProfile := by exact_mod_cast contDiff_correctionProfile 4
  have h0 : ‖(0 : ℝ^2)‖ < 1 := by simp
  have hev := correctionProfile_eventuallyEq_kappaPoly h0
  refine ⟨?_, fun k ↦ ?_⟩
  · have := hκ.continuous.tendsto 0
    rwa [hev.eq_of_nhds, show kappaPoly 0 = 0 by simp [kappaPoly]] at this
  · have h := (hκ.partialDeriv k (k := 3) (by norm_num)).continuous.tendsto 0
    rw [(hev.partialDeriv k).eq_of_nhds, partialDeriv_kappaPoly] at h
    simpa using h

end Correction

end Euler.BoundaryBlowup
