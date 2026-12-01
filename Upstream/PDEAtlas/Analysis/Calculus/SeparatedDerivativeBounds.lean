/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Derivative bounds of monomials and of products in separate variables

## Motivation

A field in polar coordinates is often a finite sum of products `U(r) S(θ)`, and a radial factor
often contains a power `r^p`. Which numbers bound the derivatives of a power on a disc, and the
mixed derivatives `∂_r^j ∂_θ^k` of such a sum, when the derivatives of the factors are bounded?

## The idea

The `k`-th derivative of `y^p` is `p (p-1) ⋯ (p-k+1) y^(p-k)`, so on `|y| ≤ ρ` it is at most the
falling factorial times `ρ^(p-k)`. For a product `U(r) S(θ)` the derivative in `θ` acts on `S`
alone and the derivative in `r` on `U` alone, so the mixed derivative is the product of the two
derivatives. For a finite sum one differentiates term by term and uses the triangle inequality.

## Main results

* `abs_iteratedDeriv_pow_le` (all `p`, `k`, all `|x| ≤ ρ`):
  `|dᵏ/dyᵏ y^p (x)| ≤ p (p-1) ⋯ (p-k+1) ρ^(p-k)`.
* `iteratedDeriv_iteratedDeriv_mul`, `abs_iteratedDeriv_iteratedDeriv_mul_le` (all functions `U`,
  `S`, all orders): `∂_r^j ∂_θ^k (U(r) S(θ)) = U⁽ʲ⁾(r) S⁽ᵏ⁾(θ)`, and its bound `M N`. No
  smoothness is needed.
* `iteratedDeriv_iteratedDeriv_sum_mul`, `abs_iteratedDeriv_iteratedDeriv_sum_mul_le` (all finite
  families with `U i` of class `Cʲ` at `r` and `S i` of class `Cᵏ` at `θ`): the same for
  `∑ᵢ cᵢ Uᵢ(r) Sᵢ(θ)`, with the bound `∑ᵢ |cᵢ| Mᵢ Nᵢ`.

## Relations

`abs_iteratedDeriv_pow_le` is Mathlib's `iteratedDeriv_pow` with absolute values. It is sharper
than `iteratedDerivBoundOn_pow` of `PDE.Analysis.Calculus.IteratedDerivBound`, which has `p^k` in
place of the falling factorial, and it belongs next to that lemma. The mixed derivative is written
`iteratedDeriv j (fun s ↦ iteratedDeriv k (fun t ↦ f s t) θ) r`, as in
`PDE.Analysis.Approximation.Splines.TensorHornerDerivatives` and `TrigPoly2Moments`.
`Upstream.PDEAtlas.Analysis.SpecialFunctions.SphericalBessel.DerivativeBounds` uses the first
lemma, and `NavierStokes.Nonuniqueness.Exact.Numerics.Bessel` uses the others for the mode bounds
of Section 7.5 of Hou, Wang and Yang.

## What stays open

The statements are for real functions of real variables. Sums of products of more than two
factors, and products with values in a normed algebra, are not written.
-/

@[expose] public section

namespace PDE.Analysis

/-! ### Monomials -/

/-- **The derivatives of a monomial on a disc.** For `|x| ≤ ρ`, the `k`-th derivative of
`y ↦ y ^ p` at `x` is at most `p (p-1) ⋯ (p-k+1) ρ^(p-k)` in absolute value. The falling factorial
`p.descFactorial k` vanishes for `k > p`. This is `iteratedDeriv_pow` with absolute values. -/
theorem abs_iteratedDeriv_pow_le (p k : ℕ) {x ρ : ℝ} (hx : |x| ≤ ρ) :
    |iteratedDeriv k (fun y : ℝ ↦ y ^ p) x| ≤ (p.descFactorial k : ℝ) * ρ ^ (p - k) := by
  rw [iteratedDeriv_pow, abs_mul, Nat.abs_cast, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (Nat.cast_nonneg _)

/-! ### A product of functions of separate variables -/

/-- **The mixed derivative of a product in separate variables.** For all real functions `U`, `S`
and all orders `j`, `k`, `∂_r^j ∂_θ^k (U(r) S(θ)) = U⁽ʲ⁾(r) S⁽ᵏ⁾(θ)`. The derivative in `θ` acts
on `S` alone and the derivative in `r` on `U` alone. Constant factors pass through an iterated
derivative without any smoothness, so none is assumed. -/
theorem iteratedDeriv_iteratedDeriv_mul (U S : ℝ → ℝ) (j k : ℕ) (r θ : ℝ) :
    iteratedDeriv j (fun s ↦ iteratedDeriv k (fun t ↦ U s * S t) θ) r =
      iteratedDeriv j U r * iteratedDeriv k S θ := by
  have h : (fun s ↦ iteratedDeriv k (fun t ↦ U s * S t) θ) =
      fun s ↦ U s * iteratedDeriv k S θ :=
    funext fun s ↦ iteratedDeriv_const_mul_field (U s) S
  rw [h, iteratedDeriv_mul_const_field]

/-- **The bound of a mixed derivative of a product in separate variables.** If
`|U⁽ʲ⁾(r)| ≤ M` and `|S⁽ᵏ⁾(θ)| ≤ N`, then `|∂_r^j ∂_θ^k (U(r) S(θ))| ≤ M N`. -/
theorem abs_iteratedDeriv_iteratedDeriv_mul_le {U S : ℝ → ℝ} {j k : ℕ} {r θ M N : ℝ}
    (hU : |iteratedDeriv j U r| ≤ M) (hS : |iteratedDeriv k S θ| ≤ N) :
    |iteratedDeriv j (fun s ↦ iteratedDeriv k (fun t ↦ U s * S t) θ) r| ≤ M * N := by
  rw [iteratedDeriv_iteratedDeriv_mul, abs_mul]
  exact mul_le_mul hU hS (abs_nonneg _) ((abs_nonneg _).trans hU)

/-! ### A finite sum of such products -/

/-- **The mixed derivative of a finite sum of products in separate variables.** Let `U i` be `Cʲ`
at `r` and `S i` be `Cᵏ` at `θ` for `i ∈ s`. Then
`∂_r^j ∂_θ^k ∑ᵢ cᵢ Uᵢ(r) Sᵢ(θ) = ∑ᵢ cᵢ Uᵢ⁽ʲ⁾(r) Sᵢ⁽ᵏ⁾(θ)`. The sum is differentiated term by
term, first in `θ` and then in `r`. -/
theorem iteratedDeriv_iteratedDeriv_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (U S : ι → ℝ → ℝ) {j k : ℕ} {r θ : ℝ} (hU : ∀ i ∈ s, ContDiffAt ℝ j (U i) r)
    (hS : ∀ i ∈ s, ContDiffAt ℝ k (S i) θ) :
    iteratedDeriv j (fun x ↦ iteratedDeriv k (fun t ↦ ∑ i ∈ s, c i * (U i x * S i t)) θ) r =
      ∑ i ∈ s, c i * (iteratedDeriv j (U i) r * iteratedDeriv k (S i) θ) := by
  -- the derivatives in `θ`, at a fixed `x`
  have h : (fun x ↦ iteratedDeriv k (fun t ↦ ∑ i ∈ s, c i * (U i x * S i t)) θ) =
      fun x ↦ ∑ i ∈ s, c i * (U i x * iteratedDeriv k (S i) θ) := by
    funext x
    rw [iteratedDeriv_fun_sum fun i hi ↦
      (contDiffAt_const (c := c i)).mul ((contDiffAt_const (c := U i x)).mul (hS i hi))]
    simp only [iteratedDeriv_const_mul_field]
  -- the derivatives in `r`
  rw [h, iteratedDeriv_fun_sum fun i hi ↦ (contDiffAt_const (c := c i)).mul
    ((hU i hi).mul (contDiffAt_const (c := iteratedDeriv k (S i) θ)))]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field]

/-- **The bound of a mixed derivative of a finite sum of products in separate variables.** Let
`U i` be `Cʲ` at `r` and `S i` be `Cᵏ` at `θ`, with `|Uᵢ⁽ʲ⁾(r)| ≤ M i` and `|Sᵢ⁽ᵏ⁾(θ)| ≤ N i` for
`i ∈ s`. Then `|∂_r^j ∂_θ^k ∑ᵢ cᵢ Uᵢ(r) Sᵢ(θ)| ≤ ∑ᵢ |cᵢ| Mᵢ Nᵢ`. This is the triangle inequality
after `iteratedDeriv_iteratedDeriv_sum_mul`. -/
theorem abs_iteratedDeriv_iteratedDeriv_sum_mul_le {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (U S : ι → ℝ → ℝ) {j k : ℕ} {r θ : ℝ} {M N : ι → ℝ}
    (hU : ∀ i ∈ s, ContDiffAt ℝ j (U i) r) (hS : ∀ i ∈ s, ContDiffAt ℝ k (S i) θ)
    (hM : ∀ i ∈ s, |iteratedDeriv j (U i) r| ≤ M i)
    (hN : ∀ i ∈ s, |iteratedDeriv k (S i) θ| ≤ N i) :
    |iteratedDeriv j (fun x ↦ iteratedDeriv k (fun t ↦ ∑ i ∈ s, c i * (U i x * S i t)) θ) r| ≤
      ∑ i ∈ s, |c i| * (M i * N i) := by
  rw [iteratedDeriv_iteratedDeriv_sum_mul s c U S hU hS]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hM i hi) (hN i hi) (abs_nonneg _) ((abs_nonneg _).trans (hM i hi)))
    (abs_nonneg _)

end PDE.Analysis
