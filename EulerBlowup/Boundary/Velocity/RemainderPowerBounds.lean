/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RescaledVelocityRemainder
public import PDE.Analysis.Calculus.PowerBounds
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Two-scale power bounds of the factors of the velocity remainder

## Motivation

The lower order operator `𝓛_R` of Part I (6.77) is a sum of products of the velocity remainder
`(u_R, v_R)` of (6.46), (6.49), its gradient, and derivatives of the truncated profile. At which
rate does each factor of these products vanish at the origin, and at which rate may it grow far
from it? (step 2 of the Euler outline, the elliptic estimates; question `bb-euler`)

## The idea

A two-scale power bound (`PDE.Analysis.IsPowerBoundOn s f p q C`) says that at every point `x` of
`s` the function is differentiable with `|f(x)| ≤ C min(‖x‖, 1)^p max(‖x‖, 1)^q` and
`‖Df(x)‖ ≤ C min(‖x‖, 1)^{p - 1} max(‖x‖, 1)^q`: near the origin like `‖x‖^p`, far from it like
`‖x‖^q`, for the function and its gradient. In a product the exponents add, so it is enough to
bound the factors from which the products are built. This is done on the part
`quadrantDisc ρ = {x₀ ≥ 0, x₁ > 0, ‖x‖ < ρ}` of the upper half-plane, with `C_l ρ ≤ 1/256` so
that the disc lies inside `B(0, R₄)`, where `r ≥ 255/256`.

* The integrating factor: `w = r^{-1/2}` and `e = w - 1` have the exponents `(0, 0)` and
  `(1, 1)`, from `|e| ≤ 2 C_l x₁` and `|∂ₖ w| ≤ 4 C_l`. The cancellation
  `g = (C_l/2) x₁ w³ - e` of (6.48) equals `(w - 1)² (w + 2)/2`, by `w² r = 1`. Also
  `r^{-4} = w⁸`.
* The correction profile `κ` is `x₁³` times a smooth compactly supported factor. Its derivatives
  to second order are computed by the product rule; they have the exponents `(4, 0)`, `(3, 0)`,
  `(2, 0)`. The far exponent is `0` because `κ` vanishes outside the disc of radius `2`. In the
  same way the cut-off quartic Hessians `χ₀ ∂ₖ∂ₗG` have the exponents `(2, 0)`.
* The main stream `Ψ` of an `X₁` source with `‖Ω‖_{X₁} ≤ M` minus its mixed jet `a x₀ x₁`,
  `a = Ψ_xy(0)`, and the first derivatives `Ψ_y - a x₀`, `Ψ_x - a x₁` (exponents `(4, 2)` and
  `(3, 1)`, constant `C M`), from Lemma 6.11 near the origin and (6.59) far from it.

## Main results

* `quadrantDisc ρ` (definition): the set `{x₀ ≥ 0, x₁ > 0, ‖x‖ < ρ}`. It is convex
  (`convex_quadrantDisc`), avoids the origin (`quadrantDisc_ne_zero`), and lies inside
  `B(0, R₄)` when `C_l ρ ≤ 1/256` (`norm_lt_cutoffRadius_of_mem_quadrantDisc`).
* `inverseFactor_facts`: on the disc `r ≥ 255/256`, `0 < w ≤ 2`, `|∂ₖ w| ≤ 4 C_l`,
  `∂ₖ w = [k = 1] (C_l/2) w³` and `C_l x₁ ≤ 1/256` (**all** `C_l > 0` and `ρ` with
  `C_l ρ ≤ 1/256`).
* `isPowerBoundOn_inverseFactor_sub_one`, `isPowerBoundOn_inverseFactor`: `e` has the exponents
  `(1, 1)` with the constant `8 C_l`, and `w` the exponents `(0, 0)` with the constant
  `2 + 8 C_l` (the same scope).
* `cancellation_eq`: the identity (6.48), `(C_l/2) x₁ w³ - (w - 1) = (w - 1)² (w + 2)/2` where
  `r > 0`; `mul_inverseFactor_sq` is `C_l x₁ w² = w² - 1` and `one_div_radius_pow_four` is
  `r^{-4} = w⁸`.
* `exists_isPowerBoundOn_correctionProfile`: `κ`, `∂ₖκ` and `∂ₗ∂ₖκ` have the exponents `(4, 0)`,
  `(3, 0)` and `(2, 0)` with one constant, on **all** sets that avoid the origin.
* `exists_isPowerBoundOn_cutoffQuarticHessian`: `χ₀ ∂ₖ∂ₗG` has the exponents `(2, 0)` on all
  sets that avoid the origin.
* `exists_isPowerBoundOn_mainStream`: for **all** streams with
  `IsSupportedRescaledStream c S ω φ` and `IsSource (mainSource c ω φ) M`, on every subset of the
  open upper half-plane, `Ψ - a x₀ x₁` has the exponents `(4, 2)` and `Ψ_y - a x₀`,
  `Ψ_x - a x₁` the exponents `(3, 1)`, with the constant `C M`.

## Relations

The factor `w` (`inverseFactor`) and its derivative are in `RescaledVelocity.lean`. The inputs of
the bound of the main stream are `exists_mainStream_expansion` and
`exists_hessian_mainStream_sub_le` (`RescaledVelocityRemainder.lean`) near the origin,
`exists_decay_mainStream_of_source` (`RescaledVelocityBounds.lean`) far from it, and
`abs_coefficients_le` (`HessianExpansion.lean`) for `|a| ≤ 66 M`. The class `IsPowerBoundOn` and
its product rule are in PDEAtlas.

`RemainderDecomposition.lean` multiplies these factors: it bounds the cancellation factor
(`isPowerBoundOn_cancellation`) and the velocity remainder. `Stability/LowerOperatorSplit.lean`
uses the bounds of the main stream and of the quartic Hessians;
`Stability/LowerOperatorHolder.lean` and `Stability/LowerComparison.lean` use the disc, its
convexity and `one_div_radius_pow_four`. The bound of `r^{-4} - 1` with the exponents
`(1, 1)` is `exists_isPowerBoundOn_wallFactor` in `Stability/LowerOperatorHolder.lean`.

## What stays open

Nothing in this module. The constants of the three existence statements are not computed. The
bound of the main source in `X₁` is a hypothesis of `exists_isPowerBoundOn_mainStream`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.40)-(6.49), Lemma 6.11, (6.59),
  Section 6.4.4.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Boussinesq.BoundaryBlowup PDE.Analysis
open scoped Topology

open PDE (partialDeriv_add partialDeriv_const partialDeriv_const_smul partialDeriv_sub)

open PDE (partialDeriv_coord partialDeriv_mul)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- The part `x₀ ≥ 0`, `x₁ > 0`, `‖x‖ < ρ` of the upper half-plane: the closed quadrant without
the wall, inside the disc of radius `ρ`. -/
def quadrantDisc (ρ : ℝ) : Set (ℝ^2) :=
  {x | 0 ≤ x 0 ∧ 0 < x 1 ∧ ‖x‖ < ρ}

variable {ρ c : ℝ}

/-- The disc `quadrantDisc ρ` is convex: it is the intersection of two half-planes and a ball.
Convexity gives Hölder bounds from the bounds of the gradient. -/
theorem convex_quadrantDisc (ρ : ℝ) : Convex ℝ (quadrantDisc ρ) := by
  have h0 : Convex ℝ {x : ℝ^2 | 0 ≤ (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ) x} :=
    convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.isLinear 0
  have h1 : Convex ℝ {x : ℝ^2 | 0 < (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ) x} :=
    convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.isLinear 0
  convert h0.inter (h1.inter (convex_ball (0 : ℝ^2) ρ)) using 1
  ext x
  simp [quadrantDisc]

/-- The points of the disc are nonzero. -/
theorem quadrantDisc_ne_zero : ∀ x ∈ quadrantDisc ρ, x ≠ 0 := by
  intro x hx h
  have := hx.2.1
  simp [h] at this

/-- The points of the disc have norm at most `ρ`. -/
theorem norm_le_of_mem_quadrantDisc {x : ℝ^2} (hx : x ∈ quadrantDisc ρ) : ‖x‖ ≤ ρ :=
  hx.2.2.le

/-- The disc lies inside `B(0, R₄)` when `C_l ρ ≤ 1/256`. -/
theorem norm_lt_cutoffRadius_of_mem_quadrantDisc (hc : 0 < c) (hcρ : c * ρ ≤ 1 / 256)
    {x : ℝ^2} (hx : x ∈ quadrantDisc ρ) : ‖x‖ < cutoffRadius c 4 := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg x) hx.2.2
  have h : ρ ≤ cutoffRadius c 4 := by
    rw [cutoffRadius, show (4 : ℝ) ^ 4 * c = 256 * c by norm_num, le_inv_comm₀ hρ0
      (by positivity), inv_eq_one_div, le_div_iff₀ hρ0]
    linarith
  exact hx.2.2.trans_le h

/-! ### The integrating factor -/

section Factor

variable (hc : 0 < c) (hcρ : c * ρ ≤ 1 / 256)
include hc hcρ

/-- The facts used on the disc: `r ≥ 255/256`, `0 < w ≤ 2`, `|∂ₖ w| ≤ 4 C_l`, `∂ₖ w = [k = 1]
(C_l/2) w³`, `C_l x₁ ≤ 1/256` and `‖x‖ ≥ x₁ > 0`. -/
theorem inverseFactor_facts {x : ℝ^2} (hx : x ∈ quadrantDisc ρ) :
    255 / 256 ≤ radius c x ∧ 0 < inverseFactor c x ∧ inverseFactor c x ≤ 2 ∧
      (∀ k : Fin 2, |(∂[k] (inverseFactor c)) x| ≤ 4 * c) ∧
      (∀ k : Fin 2, (∂[k] (inverseFactor c)) x =
        if k = 1 then c / 2 * inverseFactor c x ^ 3 else 0) ∧
      DifferentiableAt ℝ (inverseFactor c) x ∧ c * x 1 ≤ 1 / 256 ∧ x 1 ≤ ‖x‖ := by
  have hR := norm_lt_cutoffRadius_of_mem_quadrantDisc hc hcρ hx
  have hr := le_radius_of_norm_lt hc hR
  have hr0 : 0 < radius c x := lt_of_lt_of_le (by norm_num) hr
  obtain ⟨hw0, hw2, hdw⟩ := inverseFactor_bounds hc hR
  have hx1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (by simpa using PiLp.norm_apply_le x 1)
  have hcx : c * x 1 ≤ 1 / 256 := by
    have := mul_abs_le_of_norm_lt hc hR 1
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans this
  exact ⟨hr, hw0, hw2, hdw, fun k ↦ partialDeriv_inverseFactor hr0 k,
    differentiableAt_inverseFactor hr0, hcx, hx1⟩

/-- **`e = r^{-1/2} - 1`** has the exponents `(1, 1)`: `|e| ≤ 2 C_l x₁`, `|∇e| ≤ 8 C_l`. -/
theorem isPowerBoundOn_inverseFactor_sub_one :
    IsPowerBoundOn (quadrantDisc ρ) (fun x ↦ inverseFactor c x - 1) 1 1 (8 * c) := by
  refine fun x hx ↦ ⟨((inverseFactor_facts hc hcρ hx).2.2.2.2.2.1).sub_const 1, ?_, ?_⟩
  · obtain ⟨hr, -, -, -, -, -, -, hx1⟩ := inverseFactor_facts hc hcρ hx
    have h := abs_inverseFactor_sub_one_le (c := c) (x := x) (by linarith)
    have h1 : |1 - radius c x| = c * x 1 := by
      rw [show 1 - radius c x = c * x 1 by unfold radius; ring]
      exact abs_of_nonneg (mul_nonneg hc.le hx.2.1.le)
    rw [Real.rpow_one, Real.rpow_one, mul_assoc, min_mul_max, mul_one]
    rw [h1] at h
    nlinarith [mul_le_mul_of_nonneg_left hx1 hc.le, mul_nonneg hc.le (norm_nonneg x)]
  · obtain ⟨-, -, -, hdw, -, hd, -, -⟩ := inverseFactor_facts hc hcρ hx
    rw [fderiv_sub_const, sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
    have := norm_fderiv_le_two_mul (f := inverseFactor c) (x := x) hdw
    have hM : 1 ≤ max ‖x‖ 1 := le_max_right _ _
    nlinarith

/-- **`w = r^{-1/2}`** has the exponents `(0, 0)` with the constant `2 + 8 C_l`. -/
theorem isPowerBoundOn_inverseFactor :
    IsPowerBoundOn (quadrantDisc ρ) (inverseFactor c) 0 0 (2 + 8 * c) := by
  refine fun x hx ↦ ⟨(inverseFactor_facts hc hcρ hx).2.2.2.2.2.1, ?_, ?_⟩
  · obtain ⟨-, hw0, hw2, -⟩ := inverseFactor_facts hc hcρ hx
    rw [Real.rpow_zero, Real.rpow_zero, abs_of_pos hw0]
    linarith
  · obtain ⟨-, -, -, hdw, -⟩ := inverseFactor_facts hc hcρ hx
    have := norm_fderiv_le_two_mul (f := inverseFactor c) (x := x) hdw
    have hm : 1 ≤ min ‖x‖ 1 ^ ((0 : ℝ) - 1) := by
      rw [zero_sub, Real.rpow_neg_one]
      exact one_le_inv₀ (lt_min (norm_pos_iff.2 (quadrantDisc_ne_zero _ hx)) one_pos)
        |>.2 (min_le_right _ _)
    rw [Real.rpow_zero, mul_one]
    nlinarith

end Factor

/-- `w² r = 1` where `r > 0`, that is `C_l x₁ w² = w² - 1`. -/
theorem mul_inverseFactor_sq {x : ℝ^2} (hr : 0 < radius c x) :
    c * x 1 * inverseFactor c x ^ 2 = inverseFactor c x ^ 2 - 1 := by
  have hw2 : inverseFactor c x ^ 2 * radius c x = 1 := by
    unfold inverseFactor integratingFactor
    rw [inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  have : radius c x = 1 - c * x 1 := rfl
  rw [this] at hw2
  linear_combination -hw2

/-- **The cancellation (6.48)**: `(C_l/2) x₁ w³ - (w - 1) = (w - 1)² (w + 2)/2` where `r > 0`. -/
theorem cancellation_eq {x : ℝ^2} (hr : 0 < radius c x) :
    c / 2 * x 1 * inverseFactor c x ^ 3 - (inverseFactor c x - 1) =
      (inverseFactor c x - 1) ^ 2 * (inverseFactor c x + 2) / 2 := by
  have h := mul_inverseFactor_sq hr
  linear_combination inverseFactor c x / 2 * h

/-- `r^{-4} = w⁸` where `r > 0`. -/
theorem one_div_radius_pow_four {x : ℝ^2} (hr : 0 < radius c x) :
    1 / radius c x ^ 4 = inverseFactor c x ^ 8 := by
  unfold inverseFactor integratingFactor
  rw [inv_pow, show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt hr.le, one_div]

/-! ### The correction profile -/

/-- The factor `g₀ = -(x₀/6) χ` of the correction profile `κ = x₁³ g₀`. -/
private def correctionFactor (y : ℝ^2) : ℝ :=
  -(y 0 / 6) * SobolevSpace.Approximation.radialCutoff 1 y

private theorem correctionProfile_eq :
    correctionProfile = fun y ↦ y 1 ^ 3 * correctionFactor y := by
  funext y; unfold correctionProfile correctionFactor; ring

private theorem contDiff_correctionFactor (k : ℕ) : ContDiff ℝ k correctionFactor :=
  ((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.div_const 6).neg.mul
    (SobolevSpace.Approximation.contDiff_radialCutoff (n := 2) 1)

private theorem hasCompactSupport_correctionFactor : HasCompactSupport correctionFactor :=
  (SobolevSpace.Approximation.radialCutoff_hasCompactSupport (n := 2) one_pos).mul_left

private theorem differentiable_coord_pow (j : Fin 2) (n : ℕ) :
    Differentiable ℝ (fun y : ℝ^2 ↦ y j ^ n) :=
  (EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).differentiable.pow n

/-- **The correction profile `κ` and its derivatives to second order**: exponents `(4, 0)`,
`(3, 0)` and `(2, 0)` on every set avoiding the origin; `κ = -x₀ x₁³/6` near the origin and `κ`
vanishes outside the disc of radius `2`. These are the bounds of the terms of the velocity
remainder that contain the correction `Ψ₂ = k₂ κ`. Proof: `κ = x₁³ g₀` with `g₀ = -(x₀/6) χ`
smooth and compactly supported; the derivatives are computed by the product rule, each product
is bounded with the exponents added, and the far exponent drops to `0` because every term
vanishes for `‖x‖ ≥ 3`. -/
theorem exists_isPowerBoundOn_correctionProfile : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : Set (ℝ^2),
    (∀ x ∈ s, x ≠ 0) →
      IsPowerBoundOn s correctionProfile 4 0 K ∧
      (∀ k : Fin 2, IsPowerBoundOn s (∂[k] correctionProfile) 3 0 K) ∧
      ∀ k l : Fin 2, IsPowerBoundOn s (∂[l] (∂[k] correctionProfile)) 2 0 K := by
  set g₀ := correctionFactor with hg₀
  have hg₀d : Differentiable ℝ g₀ := (contDiff_correctionFactor 1).differentiable one_ne_zero
  have hdg (k : Fin 2) : ContDiff ℝ 2 (∂[k] g₀) := (contDiff_correctionFactor 3).partialDeriv k
  have hdgd (k : Fin 2) : Differentiable ℝ (∂[k] g₀) := (hdg k).differentiable two_ne_zero
  have hdgc (k : Fin 2) : HasCompactSupport (∂[k] g₀) :=
    hasCompactSupport_correctionFactor.fderiv_apply (𝕜 := ℝ) _
  have hddc (k l : Fin 2) : HasCompactSupport (∂[l] (∂[k] g₀)) :=
    (hdgc k).fderiv_apply (𝕜 := ℝ) _
  -- the bounded factors
  obtain ⟨Kχ, hKχ, hχ⟩ := exists_isPowerBoundOn_of_hasCompactSupport
    (SobolevSpace.Approximation.contDiff_radialCutoff (n := 2) 1 (k := 1))
    (SobolevSpace.Approximation.radialCutoff_hasCompactSupport (n := 2) one_pos)
  have hb1 (k : Fin 2) := exists_isPowerBoundOn_of_hasCompactSupport ((hdg k).of_le
    (by norm_num)) (hdgc k)
  have hb2 (k l : Fin 2) := exists_isPowerBoundOn_of_hasCompactSupport
    (((hdg k).partialDeriv l (k := 1))) (hddc k l)
  choose B₁ hB₁0 hB₁ using hb1
  choose B₂ hB₂0 hB₂ using hb2
  set B := ∑ k, B₁ k + ∑ k, ∑ l, B₂ k l with hB
  have hB₁le (k : Fin 2) : B₁ k ≤ B := by
    have := Finset.single_le_sum (fun j _ ↦ hB₁0 j) (Finset.mem_univ k)
    have : 0 ≤ ∑ k, ∑ l, B₂ k l :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hB₂0 k l
    linarith
  have hB₂le (k l : Fin 2) : B₂ k l ≤ B := by
    have h1 := Finset.single_le_sum (fun j _ ↦ hB₂0 k j) (Finset.mem_univ l)
    have h2 := Finset.single_le_sum (f := fun k ↦ ∑ l, B₂ k l)
      (fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hB₂0 j l) (Finset.mem_univ k)
    have : 0 ≤ ∑ k, B₁ k := Finset.sum_nonneg fun k _ ↦ hB₁0 k
    linarith
  have hB0 : 0 ≤ B := (hB₁0 0).trans (hB₁le 0)
  -- the derivatives of `κ`
  have hκ : correctionProfile = fun y ↦ y 1 ^ 3 * g₀ y := correctionProfile_eq
  have hd3 := differentiable_coord_pow (1 : Fin 2) 3
  have hd2 := differentiable_coord_pow (1 : Fin 2) 2
  have hp3 (k : Fin 2) : ∂[k] (fun y : ℝ^2 ↦ y 1 ^ 3) =
      fun y ↦ if k = 1 then 3 * y 1 ^ 2 else 0 := funext fun y ↦ by
    rw [partialDeriv_coord_pow]; split_ifs <;> norm_num
  have hp2 (k : Fin 2) : ∂[k] (fun y : ℝ^2 ↦ 3 * y 1 ^ 2) =
      fun y ↦ if k = 1 then 6 * y 1 else 0 := funext fun y ↦ by
    rw [show (fun y : ℝ^2 ↦ 3 * y 1 ^ 2) = fun y ↦ (3 : ℝ) • y 1 ^ 2 from rfl,
      partialDeriv_const_smul, partialDeriv_coord_pow]
    by_cases hk : k = 1
    · subst hk; simp only [ite_true, smul_eq_mul]; push_cast; ring
    · simp [hk]
  have hD0 : ∂[0] correctionProfile = fun y ↦ y 1 ^ 3 * (∂[0] g₀) y := by
    rw [hκ, partialDeriv_mul_eq hd3 hg₀d, hp3]; funext y; simp
  have hD1 : ∂[1] correctionProfile = fun y ↦ 3 * y 1 ^ 2 * g₀ y + y 1 ^ 3 * (∂[1] g₀) y := by
    rw [hκ, partialDeriv_mul_eq hd3 hg₀d, hp3]; funext y; simp
  have hD00 : ∂[0] (∂[0] correctionProfile) = fun y ↦ y 1 ^ 3 * (∂[0] (∂[0] g₀)) y := by
    rw [hD0, partialDeriv_mul_eq hd3 (hdgd 0), hp3]; funext y; simp
  have hD01 : ∂[1] (∂[0] correctionProfile) =
      fun y ↦ 3 * y 1 ^ 2 * (∂[0] g₀) y + y 1 ^ 3 * (∂[1] (∂[0] g₀)) y := by
    rw [hD0, partialDeriv_mul_eq hd3 (hdgd 0), hp3]; funext y; simp
  have hm1 : Differentiable ℝ (fun y : ℝ^2 ↦ 3 * y 1 ^ 2 * g₀ y) :=
    (hd2.const_mul 3).mul hg₀d
  have hm2 : Differentiable ℝ (fun y : ℝ^2 ↦ y 1 ^ 3 * (∂[1] g₀) y) := hd3.mul (hdgd 1)
  have hD10 : ∂[0] (∂[1] correctionProfile) =
      fun y ↦ 3 * y 1 ^ 2 * (∂[0] g₀) y + y 1 ^ 3 * (∂[0] (∂[1] g₀)) y := by
    rw [hD1]
    funext y
    rw [partialDeriv_add (hm1 y) (hm2 y), partialDeriv_mul_eq (hd2.const_mul 3) hg₀d,
      partialDeriv_mul_eq hd3 (hdgd 1), hp3, hp2]
    simp
  have hD11 : ∂[1] (∂[1] correctionProfile) = fun y ↦ 6 * y 1 * g₀ y +
      3 * y 1 ^ 2 * (∂[1] g₀) y + 3 * y 1 ^ 2 * (∂[1] g₀) y + y 1 ^ 3 * (∂[1] (∂[1] g₀)) y := by
    rw [hD1]
    funext y
    rw [partialDeriv_add (hm1 y) (hm2 y), partialDeriv_mul_eq (hd2.const_mul 3) hg₀d,
      partialDeriv_mul_eq hd3 (hdgd 1), hp3, hp2]
    simp; ring
  -- the classes
  refine ⟨10000 * (Kχ + B), by positivity, fun s hs ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with he | hne
  · subst he
    exact ⟨IsPowerBoundOn.of_empty, fun _ ↦ IsPowerBoundOn.of_empty,
      fun _ _ ↦ IsPowerBoundOn.of_empty⟩
  have fin3 : ∀ {f : ℝ^2 → ℝ} {p q C : ℝ}, IsPowerBoundOn s f p q C →
      (∀ x ∈ s, 3 ≤ ‖x‖ → f =ᶠ[𝓝 x] fun _ ↦ 0) → 0 ≤ q → q ≤ 4 →
      IsPowerBoundOn s f p 0 (81 * C) := by
    intro f p q C h hz hq0 hq4
    obtain ⟨x₀, hx₀⟩ := hne
    have hC := h.nonneg hs hx₀
    refine (h.of_eventuallyEq_zero hs (by norm_num) hz hq0).mono hs le_rfl le_rfl ?_
    have h3 : (3 : ℝ) ^ (q - 0) ≤ 81 := by
      calc (3 : ℝ) ^ (q - 0) ≤ 3 ^ ((4 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        _ = 81 := by rw [Real.rpow_natCast]; norm_num
    nlinarith
  have hz0 : ∀ x ∈ s, 3 ≤ ‖x‖ → correctionProfile =ᶠ[𝓝 x] fun _ ↦ 0 := fun x _ hx ↦
    correctionProfile_eventuallyEq_zero (by linarith)
  have hz1 : ∀ k : Fin 2, ∀ x ∈ s, 3 ≤ ‖x‖ → ∂[k] correctionProfile =ᶠ[𝓝 x] fun _ ↦ 0 :=
    fun k x hx h3 ↦ by
      filter_upwards [(hz0 x hx h3).partialDeriv k] with y hy
      rw [hy]; exact partialDeriv_const _
  have hz2 : ∀ k l : Fin 2, ∀ x ∈ s, 3 ≤ ‖x‖ →
      ∂[l] (∂[k] correctionProfile) =ᶠ[𝓝 x] fun _ ↦ 0 := fun k l x hx h3 ↦ by
    filter_upwards [(hz1 k x hx h3).partialDeriv l] with y hy
    rw [hy]; exact partialDeriv_const _
  have hc0 := isPowerBoundOn_coord s 0
  have hc1 := isPowerBoundOn_coord s 1
  have hy2 : IsPowerBoundOn s (fun y : ℝ^2 ↦ y 1 ^ 2) 2 2 2 :=
    (hc1.mul hc1 hs).of_eq (fun y ↦ by ring) (by norm_num) (by norm_num) (by norm_num)
  have hy3 : IsPowerBoundOn s (fun y : ℝ^2 ↦ y 1 ^ 3) 3 3 4 :=
    (hy2.mul hc1 hs).of_eq (fun y ↦ by ring) (by norm_num) (by norm_num) (by norm_num)
  have h3y2 : IsPowerBoundOn s (fun y : ℝ^2 ↦ 3 * y 1 ^ 2) 2 2 6 :=
    (hy2.const_mul 3).of_eq (fun y ↦ rfl) rfl rfl (by norm_num)
  have h6y : IsPowerBoundOn s (fun y : ℝ^2 ↦ 6 * y 1) 1 1 6 :=
    (hc1.const_mul 6).of_eq (fun y ↦ rfl) rfl rfl (by norm_num)
  have hg : IsPowerBoundOn s g₀ 1 1 (Kχ / 3) :=
    ((hc0.mul (hχ s hs) hs).const_mul (-1 / 6)).of_eq (fun y ↦ by
      simp only [hg₀, correctionFactor]; ring) (by norm_num) (by norm_num)
      (by rw [abs_of_neg (by norm_num)]; ring)
  have hB1 (k : Fin 2) := hB₁ k s hs
  have hB2 (k l : Fin 2) := hB₂ k l s hs
  refine ⟨?_, fun k ↦ ?_, fun k l ↦ ?_⟩
  · -- `κ`
    have h := (hy3.mul hg hs).of_eq (p'' := 4) (q'' := 4) (fun y ↦ (congrFun hκ y).symm)
      (by norm_num) (by norm_num) rfl
    exact (fin3 h hz0 (by norm_num) (by norm_num)).mono hs le_rfl le_rfl (by nlinarith)
  · fin_cases k
    · have h := (hy3.mul (hB1 0) hs).of_eq (p'' := 3) (q'' := 3)
        (fun y ↦ (congrFun hD0 y).symm) (by norm_num) (by norm_num) rfl
      exact (fin3 h (hz1 0) (by norm_num) (by norm_num)).mono hs le_rfl le_rfl
        (by nlinarith [hB₁le 0])
    · have h := ((h3y2.mul hg hs).add ((hy3.mul (hB1 1) hs).mono hs
        (by norm_num : (2 + 1 : ℝ) ≤ 3 + 0) (by norm_num : (3 + 0 : ℝ) ≤ 2 + 1) le_rfl)).of_eq
        (p'' := 3) (q'' := 3) (fun y ↦ (congrFun hD1 y).symm) (by norm_num) (by norm_num) rfl
      exact (fin3 h (hz1 1) (by norm_num) (by norm_num)).mono hs le_rfl le_rfl
        (by nlinarith [hB₁le 1])
  · fin_cases k <;> fin_cases l
    · have h := ((hy3.mul (hB2 0 0) hs).mono hs (by norm_num : (2 : ℝ) ≤ 3 + 0) le_rfl
        le_rfl).of_eq (q'' := 3) (fun y ↦ (congrFun hD00 y).symm) rfl (by norm_num) rfl
      exact (fin3 h (hz2 0 0) (by norm_num) (by norm_num)).mono hs le_rfl le_rfl
        (by nlinarith [hB₂le 0 0])
    · have h := (((h3y2.mul (hB1 0) hs).mono hs (by norm_num : (2 : ℝ) ≤ 2 + 0)
        (by norm_num : (2 + 0 : ℝ) ≤ 3) le_rfl).add ((hy3.mul (hB2 0 1) hs).mono hs
        (by norm_num : (2 : ℝ) ≤ 3 + 0) (by norm_num : (3 + 0 : ℝ) ≤ 3) le_rfl)).of_eq
        (fun y ↦ (congrFun hD01 y).symm) rfl rfl rfl
      exact (fin3 h (hz2 0 1) (by norm_num) (by norm_num)).mono hs le_rfl le_rfl
        (by nlinarith [hB₁le 0, hB₂le 0 1])
    · have h := (((h3y2.mul (hB1 0) hs).mono hs (by norm_num : (2 : ℝ) ≤ 2 + 0)
        (by norm_num : (2 + 0 : ℝ) ≤ 3) le_rfl).add ((hy3.mul (hB2 1 0) hs).mono hs
        (by norm_num : (2 : ℝ) ≤ 3 + 0) (by norm_num : (3 + 0 : ℝ) ≤ 3) le_rfl)).of_eq
        (fun y ↦ (congrFun hD10 y).symm) rfl rfl rfl
      exact (fin3 h (hz2 1 0) (by norm_num) (by norm_num)).mono hs le_rfl le_rfl
        (by nlinarith [hB₁le 0, hB₂le 1 0])
    · have h1 := (h6y.mul hg hs).mono hs (by norm_num : (2 : ℝ) ≤ 1 + 1)
        (by norm_num : (1 + 1 : ℝ) ≤ 3) le_rfl
      have h2 := (h3y2.mul (hB1 1) hs).mono hs (by norm_num : (2 : ℝ) ≤ 2 + 0)
        (by norm_num : (2 + 0 : ℝ) ≤ 3) le_rfl
      have h3 := (hy3.mul (hB2 1 1) hs).mono hs (by norm_num : (2 : ℝ) ≤ 3 + 0)
        (by norm_num : (3 + 0 : ℝ) ≤ 3) le_rfl
      have h := (((h1.add h2).add h2).add h3).of_eq (fun y ↦ (congrFun hD11 y).symm) rfl rfl rfl
      exact (fin3 h (hz2 1 1) (by norm_num) (by norm_num)).mono hs le_rfl le_rfl
        (by nlinarith [hB₁le 1, hB₂le 1 1])

/-- **The cut-off quartic Hessians** `χ₀ ∂ₖ∂ₗG`, `χ₀ = radialCutoff 1`, `G = (x₀³x₁ - x₀x₁³)/6`:
exponents `(2, 0)` on every set avoiding the origin. Proof: the entries of the Hessian of `G` are
`±x₀x₁` and `(x₀² - x₁²)/2`, with the exponents `(2, 2)`; the cutoff is bounded with its
gradient, and the product vanishes for `‖x‖ > 2`. -/
theorem exists_isPowerBoundOn_cutoffQuarticHessian : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : Set (ℝ^2),
    (∀ x ∈ s, x ≠ 0) → ∀ j k : Fin 2,
      IsPowerBoundOn s (fun x ↦ SobolevSpace.Approximation.radialCutoff 1 x *
        GreenFunction.quarticHessian j k x) 2 0 K := by
  obtain ⟨Kχ, hKχ, hχ⟩ := exists_isPowerBoundOn_of_hasCompactSupport
    (SobolevSpace.Approximation.contDiff_radialCutoff (n := 2) 1 (k := 1))
    (SobolevSpace.Approximation.radialCutoff_hasCompactSupport (n := 2) one_pos)
  refine ⟨9 * (2 * Kχ * 2), by positivity, fun s hs j k ↦ ?_⟩
  have hc0 := isPowerBoundOn_coord s 0
  have hc1 := isPowerBoundOn_coord s 1
  have hP : IsPowerBoundOn s (GreenFunction.quarticHessian j k) 2 2 2 := by
    have h01 : IsPowerBoundOn s (fun x : ℝ^2 ↦ x 0 * x 1) 2 2 2 :=
      (hc0.mul hc1 hs).of_eq (fun x ↦ rfl) (by norm_num) (by norm_num) (by norm_num)
    have h00 : IsPowerBoundOn s (fun x : ℝ^2 ↦ x 0 ^ 2) 2 2 2 :=
      (hc0.mul hc0 hs).of_eq (fun x ↦ by ring) (by norm_num) (by norm_num) (by norm_num)
    have h11 : IsPowerBoundOn s (fun x : ℝ^2 ↦ x 1 ^ 2) 2 2 2 :=
      (hc1.mul hc1 hs).of_eq (fun x ↦ by ring) (by norm_num) (by norm_num) (by norm_num)
    have hd : IsPowerBoundOn s (fun x : ℝ^2 ↦ (x 0 ^ 2 - x 1 ^ 2) / 2) 2 2 2 :=
      ((h00.sub h11).const_mul (1 / 2)).of_eq (fun x ↦ by ring) rfl rfl (by norm_num)
    by_cases hjk : j = k
    · subst hjk
      by_cases hj : j = 0
      · exact h01.of_eq (fun x ↦ by simp [GreenFunction.quarticHessian, hj]) rfl rfl rfl
      · exact h01.neg.of_eq (fun x ↦ by simp [GreenFunction.quarticHessian, hj]) rfl rfl rfl
    · exact hd.of_eq (fun x ↦ by simp [GreenFunction.quarticHessian, hjk]) rfl rfl rfl
  have h := ((hχ s hs).mul hP hs).of_eq (fun x ↦ rfl) (p'' := 2) (q'' := 2) (by norm_num)
    (by norm_num) rfl
  have hz : ∀ x ∈ s, 3 ≤ ‖x‖ → (fun x ↦ SobolevSpace.Approximation.radialCutoff 1 x *
      GreenFunction.quarticHessian j k x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    intro x _ hx
    have hopen : IsOpen {y : ℝ^2 | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds (show 2 < ‖x‖ by linarith)] with y hy
    have hy' : 2 < ‖y‖ := hy
    rw [SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm one_pos (by linarith),
      zero_mul]
  refine (h.of_eventuallyEq_zero hs (by norm_num) hz (by norm_num : (0 : ℝ) ≤ 2)).mono hs le_rfl
    le_rfl ?_
  have e : (3 : ℝ) ^ ((2 : ℝ) - 0) = 9 := by
    rw [show ((2 : ℝ) - 0) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [e]

/-! ### The main stream -/

/-- **The main stream minus its mixed jet**, Lemma 6.11 near the origin and (6.59) far from it:
for an `X₁` main source `Ω` with `‖Ω‖_{X₁} ≤ M` and `a = Ψ_xy(0)` (`mixedCoefficient Ω`), on
every subset of the open upper half-plane, `Ψ - a x₀ x₁` has the exponents `(4, 2)` and
`Ψ_y - a x₀`, `Ψ_x - a x₁` the exponents `(3, 1)`, with the constant `C M`.

These are the factors of the velocity remainder that carry the main stream; the bounds of the
remainder and of its gradient are products with them. Proof: for `‖x‖ ≤ 1` the expansion
`exists_mainStream_expansion` and the Hessian bound `exists_hessian_mainStream_sub_le`; for
`‖x‖ ≥ 1` the decay bounds `exists_decay_mainStream_of_source` and `|a| ≤ 66 M`. -/
theorem exists_isPowerBoundOn_mainStream : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ →
      IsSource (mainSource c ω φ) M → ∀ s : Set (ℝ^2), (∀ x ∈ s, 0 < x 1) →
        IsPowerBoundOn s (fun x ↦ mainStream c φ x -
          IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * (x 0 * x 1)) 4 2 (C * M) ∧
        IsPowerBoundOn s (fun x ↦ (∂[1] (mainStream c φ)) x -
          IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * x 0) 3 1 (C * M) ∧
        IsPowerBoundOn s (fun x ↦ (∂[0] (mainStream c φ)) x -
          IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * x 1) 3 1 (C * M) := by
  obtain ⟨Ce, hCe, hE⟩ := exists_mainStream_expansion
  obtain ⟨Ch, hCh, hH⟩ := exists_hessian_mainStream_sub_le
  obtain ⟨Cd, hCd, hD⟩ := exists_decay_mainStream_of_source
  refine ⟨2 * (Ce + Ch + Cd + 66), by positivity, fun c S M ω φ hS hΩ s hs ↦ ?_⟩
  have hM := hΩ.nonneg
  have hc := hS.scale_pos
  set Ψ := mainStream c φ with hΨ
  set a := IncompressibleFlow.mixedCoefficient (mainSource c ω φ) with ha
  have hΨ2 : ContDiff ℝ 2 Ψ := contDiff_mainStream hc hS.stream.contDiff
  have hd1 (k : Fin 2) : Differentiable ℝ (∂[k] Ψ) :=
    (hΨ2.partialDeriv k (k := 1)).differentiable one_ne_zero
  have hdΨ : Differentiable ℝ Ψ := hΨ2.differentiable two_ne_zero
  obtain ⟨hae, hexp⟩ := hE hS hΩ
  have hagrow : weightedNorm (mainSource c ω φ) (growWeight 0) ≤ ENNReal.ofReal M :=
    (le_max_right _ _ |>.trans (le_max_left _ _)).trans hΩ.norm_le
  have ha66 : |a| ≤ 66 * M :=
    (abs_coefficients_le hM hΩ.continuousOn hΩ.odd hagrow).1
  -- the decay factor `⟨x⟩^{-1/32} ≤ 1`
  have hdec : ∀ x : ℝ^2, (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 1 := fun x ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hdecP : ∀ x : ℝ^2, 0 ≤ (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := fun x ↦
    Real.rpow_nonneg (by positivity) _
  -- the partial derivatives of the factors
  have hlin (j k : Fin 2) (x : ℝ^2) :
      (∂[k] (fun y : ℝ^2 ↦ a * y j)) x = if k = j then a else 0 := by
    rw [show (fun y : ℝ^2 ↦ a * y j) = fun y ↦ a • y j from rfl, partialDeriv_const_smul,
      partialDeriv_coord]
    split_ifs <;> simp
  have hdlin (j : Fin 2) : Differentiable ℝ (fun y : ℝ^2 ↦ a * y j) :=
    ((EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).differentiable).const_mul a
  have hquad (x : ℝ^2) (k : Fin 2) : (∂[k] (fun y : ℝ^2 ↦ a * (y 0 * y 1))) x =
      if k = 0 then a * x 1 else a * x 0 := by
    rw [show (fun y : ℝ^2 ↦ a * (y 0 * y 1)) = fun y ↦ a • (y 0 * y 1) from rfl,
      partialDeriv_const_smul,
      partialDeriv_mul (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).differentiableAt
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1).differentiableAt,
      partialDeriv_coord, partialDeriv_coord]
    fin_cases k <;> simp
  have hdquad : Differentiable ℝ (fun y : ℝ^2 ↦ a * (y 0 * y 1)) :=
    (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiable).mul
      ((EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiable)).const_mul a
  have hn0 : ∀ x : ℝ^2, |x 0| ≤ ‖x‖ := fun x ↦ by simpa using PiLp.norm_apply_le x 0
  have hn1 : ∀ x : ℝ^2, |x 1| ≤ ‖x‖ := fun x ↦ by simpa using PiLp.norm_apply_le x 1
  have cvt : ∀ (t : ℝ) (n : ℕ) (p : ℝ), p = n → t ^ p = t ^ n := fun t n p hp ↦ by
    rw [hp, Real.rpow_natCast]
  -- the pointwise inputs
  have hin : ∀ x ∈ s, (|(∂[1] Ψ) x - a * x 0| ≤ Ce * M * ‖x‖ ^ 3 ∧
        |(∂[0] Ψ) x - a * x 1| ≤ Ce * M * ‖x‖ ^ 3 ∧ |Ψ x - a * (x 0 * x 1)| ≤ Ce * M * ‖x‖ ^ 4) ∧
      (∀ k l : Fin 2, |(∂[l] (∂[k] Ψ)) x - a * (if k = l then 0 else 1)| ≤ Ch * M * ‖x‖ ^ 2) ∧
      (∀ k l : Fin 2, |(∂[l] (∂[k] Ψ)) x| ≤ Cd * M) ∧ |(∂[1] Ψ) x| ≤ Cd * M * ‖x‖ ∧
      |(∂[0] Ψ) x| ≤ Cd * M * ‖x‖ ∧ |Ψ x| ≤ Cd * M * ‖x‖ ^ 2 := by
    intro x hx
    have hx1 := hs x hx
    obtain ⟨e1, e2, e3⟩ := hexp x hx1.le
    rw [← hae] at e1 e2 e3
    obtain ⟨d1, d2, d3, d4⟩ := hD hS hΩ x hx1
    have hq := hdec x
    have hq0 := hdecP x
    have hCM : 0 ≤ Cd * M := mul_nonneg hCd hM
    refine ⟨⟨e1, e2, e3⟩, fun k l ↦ hH hS hΩ x hx1.le k l, fun k l ↦ ?_, ?_, ?_, ?_⟩
    · exact (d1 k l).trans (by nlinarith)
    · refine d2.trans ?_
      have := mul_le_mul_of_nonneg_left (hn0 x) hCM
      nlinarith [mul_nonneg hCM (abs_nonneg (x 0))]
    · refine d3.trans ?_
      have h1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (hn1 x)
      have := mul_le_mul_of_nonneg_left h1 hCM
      nlinarith [mul_nonneg hCM hx1.le]
    · refine d4.trans ?_
      have h1 : |x 0| * x 1 ≤ ‖x‖ ^ 2 := by
        rw [sq]; exact mul_le_mul (hn0 x) ((le_abs_self _).trans (hn1 x)) hx1.le
          (norm_nonneg _)
      have := mul_le_mul_of_nonneg_left h1 hCM
      nlinarith [mul_nonneg (mul_nonneg hCM (abs_nonneg (x 0))) hx1.le]
  have hC0 : 0 ≤ Ce + Ch + Cd + 66 := by positivity
  have hle : ∀ A t : ℝ, 0 ≤ t → A ≤ 2 * (Ce + Ch + Cd + 66) →
      A * M * t ≤ 2 * (Ce + Ch + Cd + 66) * M * t := fun A t ht hA ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hM) ht
  have hax : ∀ x : ℝ^2, |a * x 0| ≤ 66 * M * ‖x‖ ∧ |a * x 1| ≤ 66 * M * ‖x‖ ∧
      |a * (x 0 * x 1)| ≤ 66 * M * ‖x‖ ^ 2 := fun x ↦ by
    have h2 : |x 0 * x 1| ≤ ‖x‖ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hn0 x) (hn1 x) (abs_nonneg _) (norm_nonneg _)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul]; exact mul_le_mul ha66 (hn0 x) (abs_nonneg _) (by positivity)
    · rw [abs_mul]; exact mul_le_mul ha66 (hn1 x) (abs_nonneg _) (by positivity)
    · rw [abs_mul]; exact mul_le_mul ha66 h2 (abs_nonneg _) (by positivity)
  -- the derivative of `Ψ_y - a x₀` and `Ψ_x - a x₁`
  have hDA : ∀ j : Fin 2, ∀ x : ℝ^2, ∀ k : Fin 2,
      (∂[k] (fun y ↦ (∂[1 - j] Ψ) y - a * y j)) x =
        (∂[k] (∂[1 - j] Ψ)) x - if k = j then a else 0 := fun j x k ↦ by
    rw [partialDeriv_sub ((hd1 (1 - j)) x) (hdlin j x), hlin]
  have hA : ∀ j : Fin 2, IsPowerBoundOn s (fun x ↦ (∂[1 - j] Ψ) x - a * x j) 3 1
      (2 * (Ce + Ch + Cd + 66) * M) := by
    intro j
    refine IsPowerBoundOn.of_near_far (fun x _ ↦ ((hd1 (1 - j)) x).sub (hdlin j x))
      (fun x hx hx1 ↦ ?_) (fun x hx hx1 ↦ ?_)
    · obtain ⟨⟨e1, e2, -⟩, hH', -⟩ := hin x hx
      rw [cvt ‖x‖ 3 3 (by norm_num), cvt ‖x‖ 2 (3 - 1) (by norm_num)]
      have hr2 : 0 ≤ ‖x‖ ^ 2 := by positivity
      refine ⟨?_, ?_⟩
      · fin_cases j
        · simp only [Fin.zero_eta, sub_zero]
          exact e1.trans (hle _ _ (by positivity) (by linarith))
        · simp only [Fin.mk_one, sub_self]
          exact e2.trans (hle _ _ (by positivity) (by linarith))
      · refine (norm_fderiv_le_two_mul (B := Ch * M * ‖x‖ ^ 2) fun k ↦ ?_).trans ?_
        swap
        · have := hle (2 * Ch) (‖x‖ ^ 2) hr2 (by linarith)
          linarith
        rw [hDA j x k]
        have := hH' (1 - j) k
        fin_cases j <;> fin_cases k <;> simpa using this
    · obtain ⟨-, -, hHd, hd1', hd0', -⟩ := hin x hx
      obtain ⟨hax0, hax1, -⟩ := hax x
      rw [Real.rpow_one]
      refine ⟨?_, ?_⟩
      · have p1 := mul_nonneg (mul_nonneg hCe hM) (norm_nonneg x)
        have p2 := mul_nonneg (mul_nonneg hCh hM) (norm_nonneg x)
        have p3 := mul_nonneg (mul_nonneg hCd hM) (norm_nonneg x)
        have p4 := mul_nonneg hM (norm_nonneg x)
        fin_cases j
        · simp only [Fin.zero_eta, sub_zero]
          refine (abs_sub _ _).trans ?_
          nlinarith
        · simp only [Fin.mk_one, sub_self]
          refine (abs_sub _ _).trans ?_
          nlinarith
      · refine (norm_fderiv_le_two_mul (B := (Cd + 66) * M) fun k ↦ ?_).trans ?_
        · rw [hDA j x k]
          refine (abs_sub _ _).trans ?_
          have h66 : |if k = j then a else 0| ≤ 66 * M := by
            split_ifs
            · exact ha66
            · rw [abs_zero]; positivity
          nlinarith [hHd (1 - j) k]
        · have p1 := mul_nonneg hCe hM
          have p2 := mul_nonneg hCh hM
          have p3 := mul_nonneg hCd hM
          nlinarith
  have hDP : ∀ x : ℝ^2, ∀ k : Fin 2, (∂[k] (fun y ↦ Ψ y - a * (y 0 * y 1))) x =
      if k = 0 then (∂[0] Ψ) x - a * x 1 else (∂[1] Ψ) x - a * x 0 := fun x k ↦ by
    rw [partialDeriv_sub (hdΨ x) (hdquad x), hquad]
    fin_cases k <;> simp
  refine ⟨?_, ?_, ?_⟩
  · refine IsPowerBoundOn.of_near_far (fun x _ ↦ (hdΨ x).sub (hdquad x))
      (fun x hx hx1 ↦ ?_) (fun x hx hx1 ↦ ?_)
    · obtain ⟨⟨e1, e2, e3⟩, -⟩ := hin x hx
      rw [cvt ‖x‖ 4 4 (by norm_num), cvt ‖x‖ 3 (4 - 1) (by norm_num)]
      refine ⟨e3.trans (hle _ _ (by positivity) (by linarith)), ?_⟩
      refine (norm_fderiv_le_two_mul (B := Ce * M * ‖x‖ ^ 3) fun k ↦ ?_).trans ?_
      swap
      · have := hle (2 * Ce) (‖x‖ ^ 3) (by positivity) (by linarith)
        linarith
      rw [hDP x k]
      split_ifs
      · exact e2
      · exact e1
    · obtain ⟨-, -, -, hd1', hd0', hΨ'⟩ := hin x hx
      obtain ⟨hax0, hax1, hax2⟩ := hax x
      rw [cvt ‖x‖ 2 2 (by norm_num)]
      have hr : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
      have p1 := mul_nonneg (mul_nonneg hCe hM) (pow_nonneg (norm_nonneg x) 2)
      have p2 := mul_nonneg (mul_nonneg hCh hM) (pow_nonneg (norm_nonneg x) 2)
      have p3 := mul_nonneg (mul_nonneg hCd hM) (pow_nonneg (norm_nonneg x) 2)
      have p4 := mul_nonneg hM (pow_nonneg (norm_nonneg x) 2)
      have p5 := mul_le_mul_of_nonneg_left hr (mul_nonneg hCd hM)
      have p6 := mul_le_mul_of_nonneg_left hr hM
      refine ⟨(abs_sub _ _).trans (by nlinarith), ?_⟩
      refine (norm_fderiv_le_two_mul (B := (Cd + 66) * M * ‖x‖) fun k ↦ ?_).trans
        (by nlinarith)
      rw [hDP x k]
      split_ifs
      · exact (abs_sub _ _).trans (by nlinarith)
      · exact (abs_sub _ _).trans (by nlinarith)
  · simpa using hA 0
  · simpa using hA 1

end Euler.BoundaryBlowup
