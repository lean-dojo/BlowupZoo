/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualTail
public import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoffBounds
public import PDE.FDeriv.PartialDeriv.Energy

/-!
# Bounds of the comparisons near the origin

## Motivation

The terms that compare the Euler estimate with the Boussinesq estimate vanish to third order at
the origin, and the weights of the norms `Xᵢ` are singular there. Such a term is a product of
factors of different vanishing orders, some of them only Hölder continuous. Which bookkeeping
of the factors gives the bound of the product in `Xᵢ` near the origin? (step 4 of the Euler
outline, the comparisons of Part I, Sections 6.4.5 and 6.4.9; question `bb-euler`)

## The idea

Near the wall point the comparison terms of the inner estimates vanish to third order, and the
norms `Xᵢ` see them through the weights `ψᵢ ~ |x|^{-5/2}` and `φᵢ ~ |x₀|^{-1/2} |x|^{-5/2}`. The
terms are products of factors with different vanishing orders, some only Hölder (the Hessians of
the stream functions, Part I, Lemma 6.12). Every factor gets a pair of dyadic bounds of order
`p` on the closed quadrant without the wall, `{x₀ ≥ 0, x₁ > 0}`:

`|f x| ≤ A |x|^{p + 1/2}` for `|x| ≤ 3/2` and `|f x - f z| ≤ A |x|^p |x - z|^{1/2}` for
`|x| ≤ 1`, `|x - z| ≤ |x|/2` (`IsNearBound p A f`).

The orders add in a product, up to `1/2`. A function with value and gradient bounds has near
bounds by the mean value inequality on the segment of a close pair. A function of order `5/2`
that vanishes for `|x| ≥ 1` and on the vertical axis is bounded in every `Xᵢ`: the axis factor
`x₀^{1/2}` of the envelope comes from the two-point bound at the foot `(0, x₁)`, and the Hölder
seminorm of `f ψᵢ` from the two-point bound at close pairs and the size bound at separated
pairs.

## Main results

* `IsNearBound p A f` (definition): the near bounds of order `p` with constant `A`.
* Algebra: `IsNearBound.mono`, `IsNearBound.congr`, `IsNearBound.add`, `IsNearBound.neg`,
  `IsNearBound.sub`, `IsNearBound.const_mul`, `IsNearBound.of_le_order` and the product
  `IsNearBound.mul`, where the orders `p` and `q ≥ -1/2` add up to `p + q + 1/2` (all
  functions).
* `IsNearBound.of_fderiv`: value and gradient bounds `(A |x|^{p + 1/2}, A |x|^{p - 1/2})` give
  the order `p` with the constant `2^{|p - 1/2|} A` (all functions differentiable on the
  region).
* `IsNearBound.isComponentBounded`: for `ν ≥ 2`, a function of order `5/2` vanishing for
  `|x| ≥ 1` and on the vertical axis is bounded in every `Xᵢ` by `(12 + 7000 Gᵢ) A` (all such
  functions). Its two parts are `IsNearBound.abs_le_axis` and
  `IsNearBound.abs_mul_holderWeight_sub_le`.
* `exists_isNearBound_radialCutoff`: the cutoff `radialCutoff (1/2)` has near bounds of order
  `-1/2` (one function).
* `correctedVelocityDifference` (definition): the profile velocity difference without its strain
  part, `δũ = u(Ψ) - ∇^⊥ψ̄ - d (x₀, -x₁)`.
* `IsProfileVelocityExpansion` (definition): the near bounds of `δũ` and of its gradient that
  Part I, Section 6.4.5 uses. It is a predicate; it is proved in `ProfileVelocityExpansion.lean`.
* `norm_fderiv_le_abs_add_abs`, `holderWeight_near_bounds`, `foot_apply`: the norm of a
  derivative by the two partial derivatives, the weights `ψᵢ` near the origin, the foot of a
  point.

## Relations

The envelope and the passage from an envelope bound to `IsComponentBounded` are
`componentEnvelope` and `isComponentBounded_of_envelope` (`ComponentBounds.lean`), with
`componentEnvelope_nonneg` (`ResidualTail.lean`). The 3D velocity `rescaledVelocity` is defined
in `Interfaces/Statements.lean` and its strain `rescaledStrain` in `Linearization.lean`.

Twenty-one modules use the near bounds. The residual near the origin (`ResidualNear.lean` with
`ResidualNearTools.lean` and `ResidualNearRanges.lean`), the coupling terms
(`CouplingSource.lean`, `CouplingSourceVelocity.lean`), the finite-rank comparison near the
origin (`FiniteRankLocalNear.lean`, `FiniteRankNonlocalNear.lean`) and the expansion of the
profile velocity (`ProfileVelocityExpansionSource.lean`) write their terms as products of
factors with near bounds. `ResidualNear.lean`, `CouplingSource.lean`, `FiniteRankLocalNear.lean`,
`FiniteRankNonlocalNear.lean` and `ProfileVelocityExpansionSource.lean` conclude with
`IsNearBound.isComponentBounded`. `exists_isProfileVelocityExpansion`
(`ProfileVelocityExpansion.lean`) proves `IsProfileVelocityExpansion` for the truncated profile
at every comparison time.

## What stays open

Nothing in this module. The constants `250`, `90`, `7000` and `12` are not sharp.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Lemma 6.12 and Sections 6.4.5,
  6.4.9.
-/

@[expose] public noncomputable section

open PDE (norm_fderiv_le_sum_norm_partialDeriv)

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow

set_option linter.missingDocs true

/-- The norm of the derivative by the two partial derivatives. -/
theorem norm_fderiv_le_abs_add_abs (g : ℝ^2 → ℝ) (y : ℝ^2) :
    ‖fderiv ℝ g y‖ ≤ |(∂[0] g) y| + |(∂[1] g) y| := by
  have h := norm_fderiv_le_sum_norm_partialDeriv g y
  rwa [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at h

/-- **Near-origin bounds of order `p` with constant `A`** on `{x₀ ≥ 0, x₁ > 0}`:
`|f x| ≤ A |x|^{p + 1/2}` for `|x| ≤ 3/2`, and `|f x - f z| ≤ A |x|^p |x - z|^{1/2}` for
`|x| ≤ 1` and `|x - z| ≤ |x|/2`. -/
structure IsNearBound (p A : ℝ) (f : ℝ^2 → ℝ) : Prop where
  /-- The size bound. -/
  abs_le : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 → |f x| ≤ A * ‖x‖ ^ (p + 1 / 2)
  /-- The two-point bound at close pairs. -/
  abs_sub_le : ∀ x z : ℝ^2, 0 ≤ x 0 → 0 < x 1 → 0 ≤ z 0 → 0 < z 1 → ‖x‖ ≤ 1 →
    ‖x - z‖ ≤ ‖x‖ / 2 → |f x - f z| ≤ A * ‖x‖ ^ p * ‖x - z‖ ^ (1 / 2 : ℝ)

namespace IsNearBound

variable {p q A B : ℝ} {f g : ℝ^2 → ℝ}

/-- Points with `x₁ > 0` have positive norm. -/
theorem norm_pos_of_pos {x : ℝ^2} (hx : 0 < x 1) : 0 < ‖x‖ :=
  norm_pos_iff.2 fun h ↦ by rw [h] at hx; simp at hx

/-- The constant of a near bound is nonnegative. -/
theorem nonneg (h : IsNearBound p A f) : 0 ≤ A := by
  have h1 := h.abs_le (EuclideanSpace.single 1 1) (by simp) (by simp) (by simp; norm_num)
  rw [PiLp.norm_single, norm_one, Real.one_rpow, mul_one] at h1
  exact (abs_nonneg _).trans h1

/-- A near bound for a larger constant. -/
theorem mono (h : IsNearBound p A f) (hAB : A ≤ B) : IsNearBound p B f where
  abs_le x hx0 hx1 hx3 := (h.abs_le x hx0 hx1 hx3).trans
    (mul_le_mul_of_nonneg_right hAB (by positivity))
  abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz := (h.abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz).trans
    (by gcongr)

/-- Near bounds depend only on the values on `{x₀ ≥ 0, x₁ > 0}`. -/
theorem congr (h : IsNearBound p A f) (hfg : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → f x = g x) :
    IsNearBound p A g where
  abs_le x hx0 hx1 hx3 := by rw [← hfg x hx0 hx1]; exact h.abs_le x hx0 hx1 hx3
  abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz := by
    rw [← hfg x hx0 hx1, ← hfg z hz0 hz1]; exact h.abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz

/-- Near bounds add up. -/
theorem add (hf : IsNearBound p A f) (hg : IsNearBound p B g) :
    IsNearBound p (A + B) fun x ↦ f x + g x where
  abs_le x hx0 hx1 hx3 := by
    calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
      _ ≤ A * ‖x‖ ^ (p + 1 / 2) + B * ‖x‖ ^ (p + 1 / 2) :=
          add_le_add (hf.abs_le x hx0 hx1 hx3) (hg.abs_le x hx0 hx1 hx3)
      _ = (A + B) * ‖x‖ ^ (p + 1 / 2) := by ring
  abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz := by
    calc |f x + g x - (f z + g z)| ≤ |f x - f z| + |g x - g z| := by
          rw [show f x + g x - (f z + g z) = (f x - f z) + (g x - g z) by ring]
          exact abs_add_le _ _
      _ ≤ A * ‖x‖ ^ p * ‖x - z‖ ^ (1 / 2 : ℝ) + B * ‖x‖ ^ p * ‖x - z‖ ^ (1 / 2 : ℝ) :=
          add_le_add (hf.abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz)
            (hg.abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz)
      _ = (A + B) * ‖x‖ ^ p * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

/-- A constant multiple. -/
theorem const_mul (hf : IsNearBound p A f) (a : ℝ) :
    IsNearBound p (|a| * A) fun x ↦ a * f x where
  abs_le x hx0 hx1 hx3 := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.abs_le x hx0 hx1 hx3) (abs_nonneg a)
  abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz := by
    rw [← mul_sub, abs_mul, mul_assoc, mul_assoc]
    rw [← mul_assoc A]
    exact mul_le_mul_of_nonneg_left (hf.abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz) (abs_nonneg a)

/-- The negative. -/
theorem neg (hf : IsNearBound p A f) : IsNearBound p A fun x ↦ -f x := by
  have h := hf.const_mul (-1)
  simp only [abs_neg, abs_one, one_mul, neg_one_mul] at h
  exact h

/-- Near bounds subtract. -/
theorem sub (hf : IsNearBound p A f) (hg : IsNearBound p B g) :
    IsNearBound p (A + B) fun x ↦ f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A near bound of a higher order is one of a lower order, with the constant `3^{q - p} A`. -/
theorem of_le_order (h : IsNearBound q A f) (hpq : p ≤ q) :
    IsNearBound p (3 ^ (q - p) * A) f where
  abs_le x hx0 hx1 hx3 := by
    have hr := norm_pos_of_pos hx1
    have hA := h.nonneg
    have e : ‖x‖ ^ (q + 1 / 2) = ‖x‖ ^ (p + 1 / 2) * ‖x‖ ^ (q - p) := by
      rw [← Real.rpow_add hr]; ring_nf
    have h3 : ‖x‖ ^ (q - p) ≤ 3 ^ (q - p) :=
      Real.rpow_le_rpow hr.le (by linarith) (by linarith)
    calc |f x| ≤ A * ‖x‖ ^ (q + 1 / 2) := h.abs_le x hx0 hx1 hx3
      _ = A * ‖x‖ ^ (q - p) * ‖x‖ ^ (p + 1 / 2) := by rw [e]; ring
      _ ≤ A * 3 ^ (q - p) * ‖x‖ ^ (p + 1 / 2) := by gcongr
      _ = 3 ^ (q - p) * A * ‖x‖ ^ (p + 1 / 2) := by ring
  abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz := by
    have hr := norm_pos_of_pos hx1
    have hA := h.nonneg
    have e : ‖x‖ ^ q = ‖x‖ ^ p * ‖x‖ ^ (q - p) := by
      rw [← Real.rpow_add hr]; ring_nf
    have h3 : ‖x‖ ^ (q - p) ≤ 3 ^ (q - p) :=
      Real.rpow_le_rpow hr.le (by linarith) (by linarith)
    calc |f x - f z| ≤ A * ‖x‖ ^ q * ‖x - z‖ ^ (1 / 2 : ℝ) :=
          h.abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz
      _ = A * ‖x‖ ^ (q - p) * ‖x‖ ^ p * ‖x - z‖ ^ (1 / 2 : ℝ) := by rw [e]; ring
      _ ≤ A * 3 ^ (q - p) * ‖x‖ ^ p * ‖x - z‖ ^ (1 / 2 : ℝ) := by gcongr
      _ = 3 ^ (q - p) * A * ‖x‖ ^ p * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

/-- The norm of a close point: `|x|/2 ≤ |z| ≤ 3 |x|/2` when `|x - z| ≤ |x|/2`. -/
theorem norm_bounds_of_close {x z : ℝ^2} (hxz : ‖x - z‖ ≤ ‖x‖ / 2) :
    ‖x‖ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 * ‖x‖ := by
  have h1 := norm_sub_norm_le x z
  have h2 := norm_le_insert' z x
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- **The product of near bounds**: orders `p` and `q ≥ -1/2` give the order `p + q + 1/2`, with
the constant `(1 + 2^{q + 1/2}) A B`. The comparison terms are products, so this rule gives the
order of a term from the orders of its factors. Proof: the size bounds multiply; for the
two-point bound, `f(x) g(x) - f(z) g(z) = f(x) (g(x) - g(z)) + g(z) (f(x) - f(z))`, and the size
of `g` at the close point `z` is at most `2^{q + 1/2}` times its bound at `x`. -/
theorem mul (hf : IsNearBound p A f) (hg : IsNearBound q B g) (hq : -(1 / 2) ≤ q) :
    IsNearBound (p + q + 1 / 2) ((1 + 2 ^ (q + 1 / 2)) * A * B) fun x ↦ f x * g x where
  abs_le x hx0 hx1 hx3 := by
    have hr := norm_pos_of_pos hx1
    have hA := hf.nonneg
    have hB := hg.nonneg
    have e : ‖x‖ ^ (p + q + 1 / 2 + 1 / 2) = ‖x‖ ^ (p + 1 / 2) * ‖x‖ ^ (q + 1 / 2) := by
      rw [← Real.rpow_add hr]; ring_nf
    have h2 : (1 : ℝ) ≤ 1 + 2 ^ (q + 1 / 2) := by
      have : (0 : ℝ) ≤ 2 ^ (q + 1 / 2) := by positivity
      linarith
    -- the two size bounds multiply; the exponents `p + 1/2` and `q + 1/2` add
    rw [abs_mul, e]
    calc |f x| * |g x| ≤ (A * ‖x‖ ^ (p + 1 / 2)) * (B * ‖x‖ ^ (q + 1 / 2)) :=
          mul_le_mul (hf.abs_le x hx0 hx1 hx3) (hg.abs_le x hx0 hx1 hx3) (abs_nonneg _)
            (by positivity)
      _ = 1 * A * B * (‖x‖ ^ (p + 1 / 2) * ‖x‖ ^ (q + 1 / 2)) := by ring
      _ ≤ (1 + 2 ^ (q + 1 / 2)) * A * B * (‖x‖ ^ (p + 1 / 2) * ‖x‖ ^ (q + 1 / 2)) := by
          gcongr
  abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz := by
    have hr := norm_pos_of_pos hx1
    have hA := hf.nonneg
    have hB := hg.nonneg
    -- the close point `z` has `|x|/2 ≤ |z| ≤ 3|x|/2 ≤ 3/2`, so the size bound of `g` holds at `z`
    obtain ⟨hz1', hz2'⟩ := norm_bounds_of_close hxz
    have hz3 : ‖z‖ ≤ 3 / 2 := by linarith
    have hfx := hf.abs_le x hx0 hx1 (by linarith)
    have hgz := hg.abs_le z hz0 hz1 hz3
    have hdf := hf.abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz
    have hdg := hg.abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz
    -- the size of `g` at `z` in terms of `|x|`: here `q + 1/2 ≥ 0` is used
    have hzq : ‖z‖ ^ (q + 1 / 2) ≤ 2 ^ (q + 1 / 2) * ‖x‖ ^ (q + 1 / 2) := by
      rw [← Real.mul_rpow (by norm_num) hr.le]
      exact Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by linarith)
    have e1 : ‖x‖ ^ (p + 1 / 2) * ‖x‖ ^ q = ‖x‖ ^ (p + q + 1 / 2) := by
      rw [← Real.rpow_add hr]; ring_nf
    have e2 : ‖x‖ ^ (q + 1 / 2) * ‖x‖ ^ p = ‖x‖ ^ (p + q + 1 / 2) := by
      rw [← Real.rpow_add hr]; ring_nf
    have hs : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
    -- the difference of the products: the size of one factor times the increment of the other
    calc |f x * g x - f z * g z| = |f x * (g x - g z) + g z * (f x - f z)| := by ring_nf
      _ ≤ |f x| * |g x - g z| + |g z| * |f x - f z| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (A * ‖x‖ ^ (p + 1 / 2)) * (B * ‖x‖ ^ q * ‖x - z‖ ^ (1 / 2 : ℝ)) +
          (B * ‖z‖ ^ (q + 1 / 2)) * (A * ‖x‖ ^ p * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
          gcongr
      _ ≤ (A * ‖x‖ ^ (p + 1 / 2)) * (B * ‖x‖ ^ q * ‖x - z‖ ^ (1 / 2 : ℝ)) +
          (B * (2 ^ (q + 1 / 2) * ‖x‖ ^ (q + 1 / 2))) *
            (A * ‖x‖ ^ p * ‖x - z‖ ^ (1 / 2 : ℝ)) := by gcongr
      _ = (1 + 2 ^ (q + 1 / 2)) * A * B * ‖x‖ ^ (p + q + 1 / 2) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
          have e3 : ‖x‖ ^ (q + 1 / 2) * ‖x‖ ^ p = ‖x‖ ^ (p + 1 / 2) * ‖x‖ ^ q := e2.trans e1.symm
          rw [← e1]
          linear_combination (B * 2 ^ (q + 1 / 2) * A * ‖x - z‖ ^ (1 / 2 : ℝ)) * e3

/-- The segment between two points of `{x₀ ≥ 0, x₁ > 0}` stays there. -/
theorem mem_of_mem_segment {x z w : ℝ^2} (hx0 : 0 ≤ x 0) (hx1 : 0 < x 1) (hz0 : 0 ≤ z 0)
    (hz1 : 0 < z 1) (hw : w ∈ segment ℝ z x) : 0 ≤ w 0 ∧ 0 < w 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by positivity, ?_⟩
  rcases ha.lt_or_eq with ha | ha
  · have := mul_pos ha hz1; nlinarith [mul_nonneg hb hx1.le]
  · subst ha
    have hb1 : b = 1 := by linarith
    subst hb1; simpa using hx1

/-- The norms on the segment from `z` to a close point `x`: `|x|/2 ≤ |w| ≤ 3 |x|/2`. -/
theorem norm_bounds_of_mem_segment {x z w : ℝ^2} (hxz : ‖x - z‖ ≤ ‖x‖ / 2)
    (hw : w ∈ segment ℝ z x) : ‖x‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 * ‖x‖ := by
  have hd : ‖x - w‖ ≤ ‖x - z‖ := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    have e : x - (a • z + b • x) = a • (x - z) := by
      have hb' : b = 1 - a := by linarith
      rw [hb', sub_smul, one_smul, smul_sub]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  exact norm_bounds_of_close (hd.trans hxz)

/-- **Near bounds from value and gradient bounds**: if `f` is differentiable on
`{x₀ ≥ 0, x₁ > 0, |x| ≤ 3/2}` with `|f| ≤ A |x|^{p + 1/2}` and `‖Df‖ ≤ A |x|^{p - 1/2}` there, then
`f` has near bounds of order `p` with the constant `2^{|p - 1/2|} A`. This is how the smooth
factors of the comparison terms get their near bounds. Proof: the mean value inequality on the
segment of a close pair, whose points have norms between `|x|/2` and `3|x|/2`. -/
theorem of_fderiv (hA : 0 ≤ A)
    (hd : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 → DifferentiableAt ℝ f x)
    (hv : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 → |f x| ≤ A * ‖x‖ ^ (p + 1 / 2))
    (hD : ∀ x : ℝ^2, 0 ≤ x 0 → 0 < x 1 → ‖x‖ ≤ 3 / 2 →
      ‖fderiv ℝ f x‖ ≤ A * ‖x‖ ^ (p - 1 / 2)) :
    IsNearBound p (2 ^ |p - 1 / 2| * A) f where
  abs_le x hx0 hx1 hx3 := by
    have h1 : (1 : ℝ) ≤ 2 ^ |p - 1 / 2| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
    calc |f x| ≤ A * ‖x‖ ^ (p + 1 / 2) := hv x hx0 hx1 hx3
      _ ≤ 2 ^ |p - 1 / 2| * A * ‖x‖ ^ (p + 1 / 2) := by
          have := mul_le_mul_of_nonneg_right h1 hA
          have hr : 0 ≤ ‖x‖ ^ (p + 1 / 2) := by positivity
          nlinarith
  abs_sub_le x z hx0 hx1 hz0 hz1 hx2 hxz := by
    have hr := norm_pos_of_pos hx1
    set e := p - 1 / 2 with he
    -- the gradient bound on the segment
    have hseg : ∀ w ∈ segment ℝ z x, ‖fderiv ℝ f w‖ ≤ 2 ^ |e| * A * ‖x‖ ^ e := by
      intro w hw
      obtain ⟨hw0, hw1⟩ := mem_of_mem_segment hx0 hx1 hz0 hz1 hw
      obtain ⟨hwl, hwu⟩ := norm_bounds_of_mem_segment hxz hw
      have hw3 : ‖w‖ ≤ 3 / 2 := by linarith
      have hwe : ‖w‖ ^ e ≤ 2 ^ |e| * ‖x‖ ^ e := by
        rcases le_or_gt 0 e with he0 | he0
        · rw [abs_of_nonneg he0, ← Real.mul_rpow (by norm_num) hr.le]
          exact Real.rpow_le_rpow (norm_nonneg _) (by linarith) he0
        · rw [abs_of_neg he0]
          have hw' : ‖x‖ / 2 ≤ ‖w‖ := hwl
          calc ‖w‖ ^ e ≤ (‖x‖ / 2) ^ e :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hw' he0.le
            _ = 2 ^ (-e) * ‖x‖ ^ e := by
                rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num)]
                ring
      calc ‖fderiv ℝ f w‖ ≤ A * ‖w‖ ^ e := hD w hw0 hw1 hw3
        _ ≤ A * (2 ^ |e| * ‖x‖ ^ e) := mul_le_mul_of_nonneg_left hwe hA
        _ = 2 ^ |e| * A * ‖x‖ ^ e := by ring
    have hdiff : ∀ w ∈ segment ℝ z x, DifferentiableAt ℝ f w := fun w hw ↦ by
      obtain ⟨hw0, hw1⟩ := mem_of_mem_segment hx0 hx1 hz0 hz1 hw
      obtain ⟨-, hwu⟩ := norm_bounds_of_mem_segment hxz hw
      exact hd w hw0 hw1 (by linarith)
    have hmv := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le hdiff hseg
      (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
    rw [Real.norm_eq_abs] at hmv
    have hh : ‖x - z‖ ≤ ‖x - z‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
      have h0 : 0 ≤ ‖x - z‖ := norm_nonneg _
      have hle : ‖x - z‖ ≤ ‖x‖ := by linarith
      have e1 : ‖x - z‖ = ‖x - z‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add' h0 (by norm_num)]; norm_num
      calc ‖x - z‖ = ‖x - z‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := e1
        _ ≤ ‖x - z‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by gcongr
    have e2 : ‖x‖ ^ e * ‖x‖ ^ (1 / 2 : ℝ) = ‖x‖ ^ p := by
      rw [← Real.rpow_add hr, he]; ring_nf
    have hc : 0 ≤ 2 ^ |e| * A * ‖x‖ ^ e := by positivity
    calc |f x - f z| ≤ 2 ^ |e| * A * ‖x‖ ^ e * ‖x - z‖ := hmv
      _ ≤ 2 ^ |e| * A * ‖x‖ ^ e * (‖x - z‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hh hc
      _ = 2 ^ |e| * A * (‖x‖ ^ e * ‖x‖ ^ (1 / 2 : ℝ)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring
      _ = 2 ^ |p - 1 / 2| * A * ‖x‖ ^ p * ‖x - z‖ ^ (1 / 2 : ℝ) := by rw [e2]

end IsNearBound

/-! ### The norms `Xᵢ` from near bounds -/

/-- The weights `ψᵢ` near the origin: `ψᵢ ≤ 250 |x|^{-5/2}` and `‖Dψᵢ‖ ≤ 90 |x|^{-7/2}` for
`0 < |x| ≤ 3`. -/
theorem holderWeight_near_bounds (i : Fin 3) {x : ℝ^2} (hx : x ≠ 0) (hx3 : ‖x‖ ≤ 3) :
    DifferentiableAt ℝ (holderWeight i) x ∧ holderWeight i x ≤ 250 * ‖x‖ ^ (-(5 / 2) : ℝ) ∧
      ‖fderiv ℝ (holderWeight i) x‖ ≤ 90 * ‖x‖ ^ (-(7 / 2) : ℝ) := by
  obtain ⟨hd, hψ, hDψ⟩ := holderWeight_bounds i hx
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h83 : ‖x‖ ^ (8 / 3 : ℝ) ≤ 27 := by
    calc ‖x‖ ^ (8 / 3 : ℝ) ≤ (3 : ℝ) ^ (8 / 3 : ℝ) := Real.rpow_le_rpow hr.le hx3 (by norm_num)
      _ ≤ (3 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 27 := by norm_num
  have e1 : ‖x‖ ^ (1 / 6 : ℝ) = ‖x‖ ^ (-(5 / 2) : ℝ) * ‖x‖ ^ (8 / 3 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have e2 : ‖x‖ ^ (-(5 / 6) : ℝ) = ‖x‖ ^ (-(7 / 2) : ℝ) * ‖x‖ ^ (8 / 3 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have p1 : 0 ≤ ‖x‖ ^ (-(5 / 2) : ℝ) := by positivity
  have p2 : 0 ≤ ‖x‖ ^ (-(7 / 2) : ℝ) := by positivity
  refine ⟨hd, ?_, ?_⟩
  · rw [e1] at hψ
    nlinarith [mul_le_mul_of_nonneg_left h83 p1]
  · rw [e2] at hDψ
    nlinarith [mul_le_mul_of_nonneg_left h83 p2]

/-- The foot `(0, x₁)` of a point `x`. -/
theorem foot_apply (x : ℝ^2) :
    (x - x 0 • EuclideanSpace.single 0 (1 : ℝ) : ℝ^2) 0 = 0 ∧
      (x - x 0 • EuclideanSpace.single 0 (1 : ℝ) : ℝ^2) 1 = x 1 ∧
      ‖x - (x - x 0 • EuclideanSpace.single 0 (1 : ℝ))‖ = |x 0| := by
  refine ⟨by simp, by simp, ?_⟩
  rw [sub_sub_cancel, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

namespace IsNearBound

variable {A : ℝ} {f : ℝ^2 → ℝ}

/-- **The axis factor from near bounds**: a function of order `5/2` vanishing on the vertical
axis satisfies `|f x| ≤ 2 A x₀^{1/2} |x|^{5/2}` for `|x| ≤ 1`, by the two-point bound at the foot
`(0, x₁)` when `x₀ ≤ |x|/2` and by the size bound otherwise. -/
theorem abs_le_axis (hf : IsNearBound (5 / 2) A f)
    (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → f x = 0) {x : ℝ^2} (hx0 : 0 ≤ x 0) (hx1 : 0 < x 1)
    (hx2 : ‖x‖ ≤ 1) : |f x| ≤ 2 * A * x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) := by
  have hA := hf.nonneg
  have hr := norm_pos_of_pos hx1
  set z := x - x 0 • EuclideanSpace.single 0 (1 : ℝ) with hz
  obtain ⟨hz0, hz1, hxz⟩ := foot_apply x
  rw [← hz] at hz0 hz1 hxz
  rw [abs_of_nonneg hx0] at hxz
  rcases le_or_gt (x 0) (‖x‖ / 2) with hle | hgt
  · have h := hf.abs_sub_le x z hx0 hx1 hz0.ge (hz1 ▸ hx1) hx2 (hxz ▸ hle)
    rw [haxis z hz0 (hz1 ▸ hx1), sub_zero, hxz] at h
    have hp : 0 ≤ A * ‖x‖ ^ (5 / 2 : ℝ) * x 0 ^ (1 / 2 : ℝ) := by positivity
    calc |f x| ≤ A * ‖x‖ ^ (5 / 2 : ℝ) * x 0 ^ (1 / 2 : ℝ) := h
      _ ≤ 2 * A * x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) := by nlinarith
  · have h := hf.abs_le x hx0 hx1 (by linarith)
    have e : ‖x‖ ^ ((5 / 2 : ℝ) + 1 / 2) = ‖x‖ ^ (5 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hr]
    have hs : ‖x‖ ^ (1 / 2 : ℝ) ≤ 2 * x 0 ^ (1 / 2 : ℝ) := by
      have h1 : ‖x‖ ^ (1 / 2 : ℝ) ≤ (2 * x 0) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
      rw [Real.mul_rpow (by norm_num) hx0] at h1
      have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have : 0 ≤ x 0 ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    rw [e] at h
    have hp : 0 ≤ A * ‖x‖ ^ (5 / 2 : ℝ) := by positivity
    calc |f x| ≤ A * (‖x‖ ^ (5 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ)) := h
      _ = A * ‖x‖ ^ (5 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by ring
      _ ≤ A * ‖x‖ ^ (5 / 2 : ℝ) * (2 * x 0 ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hs hp
      _ = 2 * A * x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) := by ring

/-- The two-point bound of `f ψᵢ` at a close pair, with the base point `x`. -/
private theorem abs_mul_holderWeight_sub_le_of_close (hf : IsNearBound (5 / 2) A f) (i : Fin 3)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hx2 : ‖x‖ ≤ 1)
    (hxz : ‖x - z‖ ≤ ‖x‖ / 2) :
    |f x * holderWeight i x - f z * holderWeight i z| ≤ 7000 * A * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  have hA := hf.nonneg
  have hr := norm_pos_of_pos hx.2
  have hx0 : x ≠ 0 := fun h ↦ by have := hx.2; rw [h] at this; simp at this
  obtain ⟨hzl, hzu⟩ := norm_bounds_of_close hxz
  obtain ⟨-, hψx, -⟩ := holderWeight_near_bounds i hx0 (by linarith)
  -- the variation of `ψᵢ` on the segment
  have hseg : ∀ w ∈ segment ℝ z x, ‖fderiv ℝ (holderWeight i) w‖ ≤
      90 * 2 ^ (7 / 2 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ) := by
    intro w hw
    obtain ⟨hwl, hwu⟩ := norm_bounds_of_mem_segment hxz hw
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hwl; linarith
    obtain ⟨-, -, hD⟩ := holderWeight_near_bounds i hw0 (by linarith)
    have hwr : ‖w‖ ^ (-(7 / 2) : ℝ) ≤ 2 ^ (7 / 2 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ) := by
      calc ‖w‖ ^ (-(7 / 2) : ℝ) ≤ (‖x‖ / 2) ^ (-(7 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hwl (by norm_num)
        _ = 2 ^ (7 / 2 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ) := by
            rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              div_inv_eq_mul]
            ring
    calc _ ≤ 90 * ‖w‖ ^ (-(7 / 2) : ℝ) := hD
      _ ≤ 90 * (2 ^ (7 / 2 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ)) := by gcongr
      _ = _ := by ring
  have hdiff : ∀ w ∈ segment ℝ z x, DifferentiableAt ℝ (holderWeight i) w := fun w hw ↦ by
    obtain ⟨hwl, -⟩ := norm_bounds_of_mem_segment hxz hw
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hwl; linarith
    exact (holderWeight_bounds i hw0).1
  have hmv := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le hdiff hseg
    (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
  rw [Real.norm_eq_abs] at hmv
  have h27 : (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 16 := by
    calc (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 2 ^ (4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16 := by norm_num
  -- the two pieces
  have hdf := hf.abs_sub_le x z hx.1.le hx.2 hz.1.le hz.2 hx2 hxz
  have hfz := hf.abs_le z hz.1.le hz.2 (by linarith)
  have hz3 : ‖z‖ ^ ((5 / 2 : ℝ) + 1 / 2) ≤ 4 * ‖x‖ ^ (3 : ℝ) := by
    rw [show (5 / 2 : ℝ) + 1 / 2 = 3 by norm_num]
    calc ‖z‖ ^ (3 : ℝ) ≤ (3 / 2 * ‖x‖) ^ (3 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hzu (by norm_num)
      _ = (3 / 2) ^ (3 : ℝ) * ‖x‖ ^ (3 : ℝ) := Real.mul_rpow (by norm_num) hr.le
      _ ≤ 4 * ‖x‖ ^ (3 : ℝ) := by
          have : ((3 : ℝ) / 2) ^ (3 : ℝ) ≤ 4 := by norm_num
          have h0 : 0 ≤ ‖x‖ ^ (3 : ℝ) := by positivity
          nlinarith
  set h := ‖x - z‖ with hh
  have hh0 : 0 ≤ h := norm_nonneg _
  have hsq : h ≤ h ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
    have e1 : h = h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add' hh0 (by norm_num)]; norm_num
    calc h = h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := e1
      _ ≤ h ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by gcongr; linarith
  have e3 : ‖x‖ ^ (3 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; norm_num
  have e4 : ‖x‖ ^ (5 / 2 : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hr]; norm_num
  have hz0 : z ≠ 0 := fun h ↦ by have := hz.2; rw [h] at this; simp at this
  have hψz : 0 ≤ holderWeight i z := (holderWeight_pos i hz0).le
  have hψx0 : 0 ≤ holderWeight i x := (holderWeight_pos i hx0).le
  have hs0 : 0 ≤ h ^ (1 / 2 : ℝ) := by positivity
  have hp1 : 0 ≤ ‖x‖ ^ (-(7 / 2) : ℝ) := by positivity
  calc |f x * holderWeight i x - f z * holderWeight i z|
      = |(f x - f z) * holderWeight i x + f z * (holderWeight i x - holderWeight i z)| := by
        ring_nf
    _ ≤ |f x - f z| * holderWeight i x + |f z| * |holderWeight i x - holderWeight i z| := by
        have h := abs_add_le ((f x - f z) * holderWeight i x)
          (f z * (holderWeight i x - holderWeight i z))
        rwa [abs_mul, abs_mul, abs_of_nonneg hψx0] at h
    _ ≤ (A * ‖x‖ ^ (5 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) * (250 * ‖x‖ ^ (-(5 / 2) : ℝ)) +
        (A * (4 * ‖x‖ ^ (3 : ℝ))) * (90 * 2 ^ (7 / 2 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ) * h) := by
        gcongr
        · exact hfz.trans (mul_le_mul_of_nonneg_left hz3 hA)
    _ ≤ (A * ‖x‖ ^ (5 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) * (250 * ‖x‖ ^ (-(5 / 2) : ℝ)) +
        (A * (4 * ‖x‖ ^ (3 : ℝ))) * (90 * 16 * ‖x‖ ^ (-(7 / 2) : ℝ) *
          (h ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ))) := by gcongr
    _ = 250 * A * h ^ (1 / 2 : ℝ) * (‖x‖ ^ (5 / 2 : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ)) +
        5760 * A * h ^ (1 / 2 : ℝ) *
          (‖x‖ ^ (3 : ℝ) * ‖x‖ ^ (-(7 / 2) : ℝ) * ‖x‖ ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 7000 * A * h ^ (1 / 2 : ℝ) := by rw [e3, e4]; nlinarith [mul_nonneg hA hs0]

/-- The size of `f ψᵢ` at a point of `|x| < 1` from near bounds of order `5/2`. -/
private theorem abs_mul_holderWeight_le (hf : IsNearBound (5 / 2) A f) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) (hx1 : ‖x‖ < 1) :
    |f x * holderWeight i x| ≤ 250 * A * ‖x‖ ^ (1 / 2 : ℝ) := by
  have hA := hf.nonneg
  have hr := norm_pos_of_pos hx.2
  have hx0 : x ≠ 0 := fun h ↦ by have := hx.2; rw [h] at this; simp at this
  obtain ⟨-, hψ, -⟩ := holderWeight_near_bounds i hx0 (by linarith)
  have hv := hf.abs_le x hx.1.le hx.2 (by linarith)
  have e : ‖x‖ ^ ((5 / 2 : ℝ) + 1 / 2) * ‖x‖ ^ (-(5 / 2) : ℝ) = ‖x‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have hψ0 := (holderWeight_pos i hx0).le
  rw [abs_mul, abs_of_nonneg hψ0]
  calc |f x| * holderWeight i x ≤ (A * ‖x‖ ^ ((5 / 2 : ℝ) + 1 / 2)) *
        (250 * ‖x‖ ^ (-(5 / 2) : ℝ)) := by gcongr
    _ = 250 * A * (‖x‖ ^ ((5 / 2 : ℝ) + 1 / 2) * ‖x‖ ^ (-(5 / 2) : ℝ)) := by ring
    _ = 250 * A * ‖x‖ ^ (1 / 2 : ℝ) := by rw [e]

/-- **The two-point bound of `f ψᵢ` from near bounds**: a function of order `5/2` vanishing for
`|x| ≥ 1` satisfies `|f ψᵢ (x) - f ψᵢ (z)| ≤ 7000 A |x - z|^{1/2}` on the quadrant. -/
theorem abs_mul_holderWeight_sub_le (hf : IsNearBound (5 / 2) A f)
    (h0 : ∀ x : ℝ^2, 1 ≤ ‖x‖ → f x = 0) (i : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) :
    |f x * holderWeight i x - f z * holderWeight i z| ≤ 7000 * A * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  have hA := hf.nonneg
  by_cases ha : ‖x‖ ≤ 1 ∧ ‖x - z‖ ≤ ‖x‖ / 2
  · exact abs_mul_holderWeight_sub_le_of_close hf i hx hz ha.1 ha.2
  by_cases hb : ‖z‖ ≤ 1 ∧ ‖z - x‖ ≤ ‖z‖ / 2
  · have h := abs_mul_holderWeight_sub_le_of_close hf i hz hx hb.1 hb.2
    rw [abs_sub_comm, norm_sub_rev]; exact h
  -- separated pairs: each value is at most `250 A (2 |x - z|)^{1/2}`
  have hone : ∀ y : ℝ^2, y ∈ quadrant → (‖y‖ ≤ 1 → ‖x - z‖ > ‖y‖ / 2) →
      |f y * holderWeight i y| ≤ 400 * A * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    intro y hy hfar
    by_cases hy1 : ‖y‖ < 1
    · have h1 := abs_mul_holderWeight_le hf i hy hy1
      have hf2 := hfar (by linarith)
      have h2 : ‖y‖ ^ (1 / 2 : ℝ) ≤ (2 * ‖x - z‖) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at h2
      have h3 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
      have hs : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
      calc _ ≤ 250 * A * ‖y‖ ^ (1 / 2 : ℝ) := h1
        _ ≤ 250 * A * ((2 : ℝ) ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by gcongr
        _ ≤ 250 * A * (3 / 2 * ‖x - z‖ ^ (1 / 2 : ℝ)) := by gcongr
        _ ≤ 400 * A * ‖x - z‖ ^ (1 / 2 : ℝ) := by nlinarith [mul_nonneg hA hs]
    · rw [h0 y (not_lt.1 hy1), zero_mul, abs_zero]; positivity
  have hx' := hone x hx fun hx2 ↦ lt_of_not_ge fun h ↦ ha ⟨hx2, h⟩
  have hz' := hone z hz fun hz2 ↦ lt_of_not_ge fun h ↦ hb ⟨hz2, by rw [norm_sub_rev]; exact h⟩
  calc _ ≤ |f x * holderWeight i x| + |f z * holderWeight i z| := abs_sub _ _
    _ ≤ 400 * A * ‖x - z‖ ^ (1 / 2 : ℝ) + 400 * A * ‖x - z‖ ^ (1 / 2 : ℝ) := add_le_add hx' hz'
    _ ≤ 7000 * A * ‖x - z‖ ^ (1 / 2 : ℝ) := by
        have : 0 ≤ A * ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
        nlinarith

/-- **The norms `Xᵢ` from near bounds**: for `ν ≥ 2`, a function of order `5/2` with constant `A`
that vanishes for `|x| ≥ 1` and on the vertical axis is `(12 + 7000 Gᵢ) A`-bounded in `Xᵢ`. The
comparisons near the origin end with this step. Proof: the bound `|f| ≤ 2 A x₀^{1/2} |x|^{5/2}`
(`abs_le_axis`) is an envelope bound, which gives the two weighted sup norms
(`isComponentBounded_of_envelope`); the Hölder seminorm is `abs_mul_holderWeight_sub_le`. -/
theorem isComponentBounded (hf : IsNearBound (5 / 2) A f) (h0 : ∀ x : ℝ^2, 1 ≤ ‖x‖ → f x = 0)
    (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → f x = 0) {ν : ℝ} (hν : 2 ≤ ν) (i : Fin 3) :
    IsComponentBounded ν i f ((12 + 7000 * holderGapBound i) * A) := by
  have hA := hf.nonneg
  have h := isComponentBounded_of_envelope hν (A := 2 * A) (L := 7000 * A) (by positivity)
    (by positivity) (f := f) (i := i) (fun x hx ↦ ?_)
    (fun x hx z hz ↦ hf.abs_mul_holderWeight_sub_le h0 i hx hz)
  · convert h using 1; ring
  · rcases lt_or_ge ‖x‖ 1 with hx1 | hx1
    · have hr := norm_pos_of_pos hx.2
      have henv : componentEnvelope ν i x = x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) := by
        have hnot : ¬(i = 2 ∧ ν / 2 ≤ ‖x‖) := fun h ↦ by linarith [h.2]
        have hm : min (‖x‖ ^ (5 / 2 : ℝ)) 1 = ‖x‖ ^ (5 / 2 : ℝ) :=
          min_eq_left (Real.rpow_le_one hr.le hx1.le (by norm_num))
        have hx0 : x 0 ≤ ‖x‖ := by
          have := PiLp.norm_apply_le x 0; rw [Real.norm_eq_abs, abs_of_pos hx.1] at this
          exact this
        have hle1 : x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) ≤ ‖x‖ ^ (1 / 4 : ℝ) := by
          have hx0' : 0 ≤ x 0 := hx.1.le
          calc x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ)
              ≤ ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) := by gcongr
            _ = ‖x‖ ^ (3 : ℝ) := by rw [← Real.rpow_add hr]; norm_num
            _ ≤ ‖x‖ ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hr hx1.le (by norm_num)
        have he : 0 ≤ envelopeExponent i := by
          fin_cases i <;> norm_num [envelopeExponent, growExponent]
        have hle2 : ‖x‖ ^ (1 / 4 : ℝ) ≤ ‖x‖ ^ (-envelopeExponent i) :=
          Real.rpow_le_rpow_of_exponent_ge hr hx1.le (by linarith)
        unfold componentEnvelope
        simp only [hnot, ite_false]
        rw [hm, min_eq_left (hle1.trans (le_min le_rfl hle2))]
      rw [henv]
      have := hf.abs_le_axis haxis hx.1.le hx.2 (by linarith)
      calc |f x| ≤ 2 * A * x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) := this
        _ = 2 * A * (x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ)) := by ring
    · rw [h0 x hx1, abs_zero]
      exact mul_nonneg (by positivity) (componentEnvelope_nonneg ν i hx)

end IsNearBound

/-- **The cutoff `ζ = radialCutoff (1/2)` has near bounds of order `-1/2`.** -/
theorem exists_isNearBound_radialCutoff :
    ∃ C, IsNearBound (-(1 / 2)) C (SobolevSpace.Approximation.radialCutoff (1 / 2)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le
    (n := 2) 0
  obtain ⟨C₁, hC₁, h₁⟩ := SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le
    (n := 2) 1
  set A := max 1 (3 * (2 * C₀ + 2 * C₁)) with hA
  have hA0 : 0 ≤ A := le_max_of_le_left zero_le_one
  have hdiff : ∀ x : ℝ^2, DifferentiableAt ℝ (SobolevSpace.Approximation.radialCutoff (1 / 2)) x :=
    fun x ↦ ((SobolevSpace.Approximation.contDiff_radialCutoff (1 / 2) (k := 1)).differentiable
      (by norm_num)) x
  refine ⟨_, IsNearBound.of_fderiv hA0 (fun x _ _ _ ↦ hdiff x) (fun x _ hx1 _ ↦ ?_)
    (fun x _ hx1 hx3 ↦ ?_)⟩
  · have hr := IsNearBound.norm_pos_of_pos hx1
    rw [show (-(1 / 2 : ℝ)) + 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one,
      abs_of_nonneg (SobolevSpace.Approximation.radialCutoff_nonneg _ _)]
    exact (SobolevSpace.Approximation.radialCutoff_le_one _ _).trans (le_max_left _ _)
  · have hr := IsNearBound.norm_pos_of_pos hx1
    have hD := norm_fderiv_le_sum_norm_partialDeriv
      (SobolevSpace.Approximation.radialCutoff (1 / 2)) x
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at hD
    have e0 := h₀ (1 / 2) (by norm_num) x
    have e1 := h₁ (1 / 2) (by norm_num) x
    norm_num at e0 e1
    have hinv : 1 / 3 ≤ ‖x‖ ^ (-(1 / 2 : ℝ) - 1 / 2) := by
      rw [show (-(1 / 2 : ℝ)) - 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      calc (1 : ℝ) = ‖x‖⁻¹ * ‖x‖ := (inv_mul_cancel₀ hr.ne').symm
        _ ≤ ‖x‖⁻¹ * 3 := by gcongr; linarith
    have hp : 0 ≤ ‖x‖ ^ (-(1 / 2 : ℝ) - 1 / 2) := by positivity
    calc ‖fderiv ℝ (SobolevSpace.Approximation.radialCutoff (1 / 2)) x‖ ≤ 2 * C₀ + 2 * C₁ := by
          linarith
      _ = 3 * (2 * C₀ + 2 * C₁) * (1 / 3) := by ring
      _ ≤ A * ‖x‖ ^ (-(1 / 2 : ℝ) - 1 / 2) := by
          have : 3 * (2 * C₀ + 2 * C₁) ≤ A := le_max_right _ _
          have h3 : 0 ≤ 3 * (2 * C₀ + 2 * C₁) := by positivity
          calc 3 * (2 * C₀ + 2 * C₁) * (1 / 3)
              ≤ 3 * (2 * C₀ + 2 * C₁) * ‖x‖ ^ (-(1 / 2 : ℝ) - 1 / 2) :=
                mul_le_mul_of_nonneg_left hinv h3
            _ ≤ A * ‖x‖ ^ (-(1 / 2 : ℝ) - 1 / 2) := mul_le_mul_of_nonneg_right this hp

/-! ### The expansion of the profile velocity near the origin -/

/-- **The profile velocity difference without its strain part**, component `j`:
`δũ = u(Ψ) - ∇^⊥ψ̄ - d (x₀, -x₁)`, `d = u_x(Ψ)(0) - c_ω(ω̄)`, for the 3D velocity `u(Ψ)` of a
rescaled stream `Ψ` at the scale `c`. -/
def correctedVelocityDifference (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) (j : Fin 2)
    (x : ℝ^2) : ℝ :=
  rescaledVelocity c Ψ x j - planarStreamVelocity P.streamFunction x j -
    (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * (if j = 0 then x 0 else -x 1)

/-- **The second-order expansion of the profile velocity near the origin** with constant `A`
(Part I, Section 6.4.5): the horizontal part of `δũ` has near bounds of order `5/2` and its
gradient of order `3/2`, the vertical part of order `3/2` and its gradient of order `1/2`. So
`δũ₀ = O(A |x|³)` and `δũ₁ = O(A |x|²)`; the vertical part keeps the quadratic term
`(r^{-1/2} - 1) ∂ₓ(m x₀ x₁)` of the geometric remainder, which the profile factors `∂ᵧω̄`,
`∂ᵧθ̄` multiplying it compensate. -/
structure IsProfileVelocityExpansion (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) (A : ℝ) :
    Prop where
  /-- The horizontal part. -/
  horizontal : IsNearBound (5 / 2) A (correctedVelocityDifference P c Ψ 0)
  /-- The vertical part. -/
  vertical : IsNearBound (3 / 2) A (correctedVelocityDifference P c Ψ 1)
  /-- The gradient of the horizontal part. -/
  horizontal_deriv : ∀ k : Fin 2,
    IsNearBound (3 / 2) A (∂[k] (correctedVelocityDifference P c Ψ 0))
  /-- The gradient of the vertical part. -/
  vertical_deriv : ∀ k : Fin 2,
    IsNearBound (1 / 2) A (∂[k] (correctedVelocityDifference P c Ψ 1))

end Euler.BoundaryBlowup
