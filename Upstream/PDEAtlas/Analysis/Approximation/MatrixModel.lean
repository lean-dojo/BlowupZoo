/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Approximation.MatrixInterpolation
import Mathlib.Algebra.BigOperators.Field

/-!
# The quadratic model of a matrix function on a cell

## Motivation

The estimate of Section 7.4 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 67-68) compares the
quadratic form of a matrix function `G(s, θ)` on a cell with the bilinear interpolant of its
four corner values. The cost is `(D₀ h₀² + D₁ h₁²) / 8`, with the Frobenius norms `D₀`, `D₁` of
the two pure second derivatives. When these derivatives are large but change little over the
cell, can the cost be the size of their change instead of their size?

## The idea

Subtract the curvature. Let `B₀`, `B₁` be two constant matrices, close to `∂ss G` and `∂θθ G`
on the cell `[a, b] × [c, d]`. The quadratic `bubble a b s = (s - a) (s - b) / 2` vanishes at
`a` and at `b`, and its second derivative is `1`. So the matrix function

`H(s, θ) = G(s, θ) - bubble a b s • B₀ - bubble c d θ • B₁`

has the corner values of `G` and the second derivatives `∂ss G - B₀` and `∂θθ G - B₁`. If their
Frobenius norms are at most `E₀` and `E₁` on the cell, the estimate of Section 7.4 for `H` says
that the form of `H` is within `(E₀ (b - a)² + E₁ (d - c)²) / 8 · |x|²` of the bilinear
interpolant of its corner values. With the two bubbles added back, the form of `G` is within
the same distance of the form of the quadratic model

`quadModel = (bilinear interpolant of the four corner matrices) + bubble a b s • B₀ +
  bubble c d θ • B₁`.

The model is a polynomial. Its pure second derivatives are the constants `B₀` and `B₁`, so it
satisfies the hypotheses of the estimate of Section 7.4 on every rectangle, with bounds of the
Frobenius norms of `B₀` and `B₁`. The estimate then applies to the model, or to its sum with
another matrix function, on a grid inside the cell.

## Main results

* `bubble`, `quadModel`, `quadModelS`, `quadModelθ` (definitions, for all corner matrices and
  curvatures): the quadratic `(s - a) (s - b) / 2`, the model and its two first derivatives.
* `matrixCellBound_quadModel` (all corner matrices, all curvatures, all rectangles): the model
  satisfies `MatrixCellBound` on every rectangle, with the second derivatives `B₀`, `B₁`.
* `MatrixCellBound.sub_bubble` (all matrix functions with `MatrixCellBound` on a cell, all
  constant matrices `B₀`, `B₁`, all zeros of the two bubbles): `G` minus the two bubbles
  satisfies `MatrixCellBound` with the bounds of `∂ss G - B₀` and `∂θθ G - B₁`.
* `MatrixCellBound.abs_quadForm_sub_quadModel_le` (all such `G`, `B₀`, `B₁`, all cells with
  `a < b` and `c < d`): `|xᵀ G x - xᵀ quadModel x| ≤ (E₀ (b - a)² + E₁ (d - c)²) / 8 · |x|²`
  on the cell.
* `MatrixCellBound.le_dotProduct_mulVec_add_of_quadModel` (the same, all matrices `S`): a lower
  bound of the form of `quadModel + S` at a point of the cell gives one of the form of `G + S`.
* `bilinearInterpolant_eq_div` (all functions, all cells, degenerate or not): the bilinear
  interpolant as one fraction with the denominator `(b - a) (d - c)`.
* `quadForm_quadModel`, `quadForm_quadModel_zero` (all corner matrices): the form of the model
  in the forms of its six matrices; with zero curvatures it is the bilinear interpolant of the
  forms at the corners.

## Relations

`MatrixCellBound` and the estimate `MatrixCellBound.abs_quadForm_sub_bilinearInterpolant_le`
are those of `MatrixInterpolation`. The comparison is this estimate for `G` minus the bubbles
(`MatrixCellBound.sub_bubble`), with the identity
`quadForm_sub_bubble_sub_bilinearInterpolant`. With `B₀ = B₁ = 0` the model is the bilinear
interpolant of the corner matrices (`quadForm_quadModel_zero`), and the comparison has the left
side of `abs_quadForm_sub_bilinearInterpolant_le`. `bilinearInterpolant` and
`linearInterpolant` are those of PDEAtlas (`BilinearInterpolation`), where
`bilinearInterpolant_eq_div` belongs. The forms `x ⬝ᵥ A *ᵥ x` are turned into double sums by
`CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec`. With `MatrixCellBound.add`,
`MatrixCellBound.comp_const_mul_tan` and `le_dotProduct_mulVec_of_uniform_cells`
(`MatrixComposition`) the model plus a second matrix function has a lower bound from a grid
inside the cell, and `le_dotProduct_mulVec_add_of_quadModel` carries it to `G` plus that
function. In PDEAtlas this module belongs next to `MatrixInterpolation`.

## What stays open

The matrices `B₀`, `B₁` and the bounds `E₀`, `E₁` are hypotheses: nothing here chooses or
computes them. BlowupZoo's certificate of the bound (4.71) of Hou, Wang and Yang inside the
ball does (`le_sum_symmetricSixWeight_add_of_quadModel` and `November.Strain.cell_lower`). The
upper twin of `le_dotProduct_mulVec_add_of_quadModel` is not stated; it follows from the same
two-sided bound.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Section 7.4, pp. 67-68.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public noncomputable section

open Finset Matrix

namespace PDE.Analysis.Approximation

/-! ### The bubble -/

/-- The quadratic with zeros `a`, `b` and second derivative `1`. -/
def bubble (a b s : ℝ) : ℝ := (s - a) * (s - b) / 2

/-- The bubble vanishes at its first zero. -/
theorem bubble_left (a b : ℝ) : bubble a b a = 0 := by
  unfold bubble
  ring

/-- The bubble vanishes at its second zero. -/
theorem bubble_right (a b : ℝ) : bubble a b b = 0 := by
  unfold bubble
  ring

/-- The derivative of the bubble at `s` is `s - (a + b) / 2`, by the product rule for
`(s - a) (s - b) / 2`. -/
theorem hasDerivAt_bubble (a b s : ℝ) : HasDerivAt (bubble a b) (s - (a + b) / 2) s := by
  have h₁ : HasDerivAt (fun z : ℝ ↦ z - a) 1 s := (hasDerivAt_id' s).sub_const a
  have h₂ : HasDerivAt (fun z : ℝ ↦ z - b) 1 s := (hasDerivAt_id' s).sub_const b
  -- the product rule gives the derivative in this form, `c' * d s + c s * d'`
  have h : HasDerivAt (fun z : ℝ ↦ (z - a) * (z - b) / 2)
      ((1 * (s - b) + (s - a) * 1) / 2) s := (h₁.mul h₂).div_const 2
  exact h.congr_deriv (by ring)

/-- The bubble is continuous: it has a derivative at every point. -/
theorem continuous_bubble (a b : ℝ) : Continuous (bubble a b) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_bubble a b s).continuousAt

/-- The map `z ↦ (z - m) β` has the derivative `β`. It is the derivative of a first derivative
of the model, and of the derivative of a bubble times a constant. -/
private theorem hasDerivAt_sub_mul_const (m β s : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (z - m) * β) β s :=
  (((hasDerivAt_id' s).sub_const m).mul_const β).congr_deriv (one_mul β)

/-! ### The bilinear interpolant as one fraction -/

/-- **The bilinear interpolant as one fraction.** The bilinear interpolant of the four corner
values of `f` on the cell `[a, b] × [c, d]` is

`((b - x) (d - y) f(a, c) + (x - a) (d - y) f(b, c) + (b - x) (y - c) f(a, d) +
  (x - a) (y - c) f(b, d)) / ((b - a) (d - c))`.

No condition on the cell is needed: the two sides are the same expression in the inverses of
`b - a` and `d - c`. -/
theorem bilinearInterpolant_eq_div (f : ℝ → ℝ → ℝ) (a b c d x y : ℝ) :
    bilinearInterpolant f a b c d x y =
      ((b - x) * (d - y) * f a c + (x - a) * (d - y) * f b c + (b - x) * (y - c) * f a d +
        (x - a) * (y - c) * f b d) / ((b - a) * (d - c)) := by
  -- `ring` does not split the inverse of a product of two sums, so split it first
  rw [div_mul_eq_div_div]
  unfold bilinearInterpolant linearInterpolant
  -- `ring` closes the identity with `(b - a)⁻¹` and `(d - c)⁻¹` as atoms
  ring

/-! ### The quadratic model and its derivatives -/

variable {ι : Type*}

/-- The quadratic model on the cell `[a, b] × [c, d]` with corner matrices `A₀₀` at `(a, c)`,
`A₁₀` at `(b, c)`, `A₀₁` at `(a, d)`, `A₁₁` at `(b, d)` and curvatures `B₀`, `B₁`: the bilinear
interpolant of the corner matrices plus `bubble a b s • B₀ + bubble c d θ • B₁`. -/
def quadModel (A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ : Matrix ι ι ℝ) (a b c d s θ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ((b - s) * (d - θ) * A₀₀ i j + (s - a) * (d - θ) * A₁₀ i j + (b - s) * (θ - c) * A₀₁ i j +
      (s - a) * (θ - c) * A₁₁ i j) / ((b - a) * (d - c)) +
    bubble a b s * B₀ i j + bubble c d θ * B₁ i j

/-- The derivative of the model in the first variable. -/
def quadModelS (A₀₀ A₁₀ A₀₁ A₁₁ B₀ : Matrix ι ι ℝ) (a b c d s θ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ((d - θ) * (A₁₀ i j - A₀₀ i j) + (θ - c) * (A₁₁ i j - A₀₁ i j)) / ((b - a) * (d - c)) +
    (s - (a + b) / 2) * B₀ i j

/-- The derivative of the model in the second variable. -/
def quadModelθ (A₀₀ A₁₀ A₀₁ A₁₁ B₁ : Matrix ι ι ℝ) (a b c d s θ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ((b - s) * (A₀₁ i j - A₀₀ i j) + (s - a) * (A₁₁ i j - A₁₀ i j)) / ((b - a) * (d - c)) +
    (θ - (c + d) / 2) * B₁ i j

/-- Every entry of the model has the derivative `quadModelS` in the first variable, at every
point. The entry is a quadratic polynomial in `s`: an affine function over the constant
`(b - a) (d - c)`, plus a multiple of the bubble, plus a constant. -/
theorem hasDerivAt_quadModel_fst (A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ : Matrix ι ι ℝ) (a b c d s θ : ℝ)
    (i j : ι) :
    HasDerivAt (fun z ↦ quadModel A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ a b c d z θ i j)
      (quadModelS A₀₀ A₁₀ A₀₁ A₁₁ B₀ a b c d s θ i j) s := by
  have hl : HasDerivAt (fun z : ℝ ↦ b - z) (-1) s := (hasDerivAt_id' s).const_sub b
  have hr : HasDerivAt (fun z : ℝ ↦ z - a) 1 s := (hasDerivAt_id' s).sub_const a
  have h₀₀ := (hl.mul_const (d - θ)).mul_const (A₀₀ i j)
  have h₁₀ := (hr.mul_const (d - θ)).mul_const (A₁₀ i j)
  have h₀₁ := (hl.mul_const (θ - c)).mul_const (A₀₁ i j)
  have h₁₁ := (hr.mul_const (θ - c)).mul_const (A₁₁ i j)
  have hB := (hasDerivAt_bubble a b s).mul_const (B₀ i j)
  -- the entry, written out; the derivative `_` is what the rules give
  -- the sum of the six rules unifies with this function (sums of functions unfold)
  have h : HasDerivAt
      (fun z : ℝ ↦ ((b - z) * (d - θ) * A₀₀ i j + (z - a) * (d - θ) * A₁₀ i j +
          (b - z) * (θ - c) * A₀₁ i j + (z - a) * (θ - c) * A₁₁ i j) / ((b - a) * (d - c)) +
        bubble a b z * B₀ i j + bubble c d θ * B₁ i j) _ s :=
    (((((h₀₀.add h₁₀).add h₀₁).add h₁₁).div_const ((b - a) * (d - c))).add hB).add_const
      (bubble c d θ * B₁ i j)
  -- `quadModel … z θ i j` unfolds to the function of `h` (`Matrix.of_apply` is `rfl`).
  exact h.congr_deriv (by rw [quadModelS, Matrix.of_apply]; ring)

/-- Every entry of the model has the derivative `quadModelθ` in the second variable, at every
point. It is `hasDerivAt_quadModel_fst` with the two variables exchanged. -/
theorem hasDerivAt_quadModel_snd (A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ : Matrix ι ι ℝ) (a b c d s θ : ℝ)
    (i j : ι) :
    HasDerivAt (fun z ↦ quadModel A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ a b c d s z i j)
      (quadModelθ A₀₀ A₁₀ A₀₁ A₁₁ B₁ a b c d s θ i j) θ := by
  have hl : HasDerivAt (fun z : ℝ ↦ d - z) (-1) θ := (hasDerivAt_id' θ).const_sub d
  have hr : HasDerivAt (fun z : ℝ ↦ z - c) 1 θ := (hasDerivAt_id' θ).sub_const c
  have h₀₀ := (hl.const_mul (b - s)).mul_const (A₀₀ i j)
  have h₁₀ := (hl.const_mul (s - a)).mul_const (A₁₀ i j)
  have h₀₁ := (hr.const_mul (b - s)).mul_const (A₀₁ i j)
  have h₁₁ := (hr.const_mul (s - a)).mul_const (A₁₁ i j)
  have hB := (hasDerivAt_bubble c d θ).mul_const (B₁ i j)
  -- as in `hasDerivAt_quadModel_fst`
  have h : HasDerivAt
      (fun z : ℝ ↦ ((b - s) * (d - z) * A₀₀ i j + (s - a) * (d - z) * A₁₀ i j +
          (b - s) * (z - c) * A₀₁ i j + (s - a) * (z - c) * A₁₁ i j) / ((b - a) * (d - c)) +
        bubble a b s * B₀ i j + bubble c d z * B₁ i j) _ θ :=
    (((((h₀₀.add h₁₀).add h₀₁).add h₁₁).div_const ((b - a) * (d - c))).add_const
      (bubble a b s * B₀ i j)).add hB
  exact h.congr_deriv (by rw [quadModelθ, Matrix.of_apply]; ring)

/-- Every entry of `quadModelS` has the derivative `B₀` in the first variable: the entry is a
constant plus `(s - (a + b) / 2) B₀`. -/
theorem hasDerivAt_quadModelS (A₀₀ A₁₀ A₀₁ A₁₁ B₀ : Matrix ι ι ℝ) (a b c d s θ : ℝ)
    (i j : ι) :
    HasDerivAt (fun z ↦ quadModelS A₀₀ A₁₀ A₀₁ A₁₁ B₀ a b c d z θ i j) (B₀ i j) s := by
  have h : HasDerivAt
      (fun z : ℝ ↦ ((d - θ) * (A₁₀ i j - A₀₀ i j) + (θ - c) * (A₁₁ i j - A₀₁ i j)) /
          ((b - a) * (d - c)) + (z - (a + b) / 2) * B₀ i j) (B₀ i j) s :=
    (hasDerivAt_sub_mul_const ((a + b) / 2) (B₀ i j) s).const_add _
  -- `quadModelS … z θ i j` unfolds to the function of `h`
  exact h

/-- Every entry of `quadModelθ` has the derivative `B₁` in the second variable: the entry is a
constant plus `(θ - (c + d) / 2) B₁`. -/
theorem hasDerivAt_quadModelθ (A₀₀ A₁₀ A₀₁ A₁₁ B₁ : Matrix ι ι ℝ) (a b c d s θ : ℝ)
    (i j : ι) :
    HasDerivAt (fun z ↦ quadModelθ A₀₀ A₁₀ A₀₁ A₁₁ B₁ a b c d s z i j) (B₁ i j) θ := by
  have h : HasDerivAt
      (fun z : ℝ ↦ ((b - s) * (A₀₁ i j - A₀₀ i j) + (s - a) * (A₁₁ i j - A₁₀ i j)) /
          ((b - a) * (d - c)) + (z - (c + d) / 2) * B₁ i j) (B₁ i j) θ :=
    (hasDerivAt_sub_mul_const ((c + d) / 2) (B₁ i j) θ).const_add _
  exact h

variable [Fintype ι]

/-- **The model satisfies the hypotheses of the estimate of Section 7.4 on every rectangle.**
For all corner matrices and curvatures, the quadratic model of the cell `[a, b] × [c, d]`
satisfies `MatrixCellBound` on every rectangle `[a', b'] × [c', d']`, with the first
derivatives `quadModelS` and `quadModelθ`, the constant second derivatives `B₀` and `B₁`, and
any bounds `b₀`, `b₁` of the Frobenius norms of `B₀` and `B₁`. Every entry is a polynomial of
degree at most two in each variable, so the derivatives exist at every point. -/
theorem matrixCellBound_quadModel (A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ : Matrix ι ι ℝ) (a b c d : ℝ)
    {b₀ b₁ : ℝ} (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (h₀ : ∑ i, ∑ j, B₀ i j ^ 2 ≤ b₀ ^ 2)
    (h₁ : ∑ i, ∑ j, B₁ i j ^ 2 ≤ b₁ ^ 2) (a' b' c' d' : ℝ) :
    MatrixCellBound (quadModel A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ a b c d)
      (quadModelS A₀₀ A₁₀ A₀₁ A₁₁ B₀ a b c d) (fun _ _ ↦ B₀)
      (quadModelθ A₀₀ A₁₀ A₀₁ A₁₁ B₁ a b c d) (fun _ _ ↦ B₁) a' b' c' d' b₀ b₁ where
  contS i j θ _ := HasDerivAt.continuousOn fun s _ ↦
    hasDerivAt_quadModel_fst A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ a b c d s θ i j
  derivS i j θ _ s _ := hasDerivAt_quadModel_fst A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ a b c d s θ i j
  derivSS i j θ _ s _ := hasDerivAt_quadModelS A₀₀ A₁₀ A₀₁ A₁₁ B₀ a b c d s θ i j
  boundS _ _ _ _ := h₀
  contθ i j s _ := HasDerivAt.continuousOn fun θ _ ↦
    hasDerivAt_quadModel_snd A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ a b c d s θ i j
  derivθ i j s _ θ _ := hasDerivAt_quadModel_snd A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ a b c d s θ i j
  derivθθ i j s _ θ _ := hasDerivAt_quadModelθ A₀₀ A₁₀ A₀₁ A₁₁ B₁ a b c d s θ i j
  boundθ _ _ _ _ := h₁
  nonnegS := hb₀
  nonnegθ := hb₁

/-! ### The quadratic form of the model -/

/-- **The form of the model.** The quadratic form of the model at `x` is the same combination
of the forms of its four corner matrices and its two curvatures. The form is linear in the
matrix; the proof compares the summands entry by entry. -/
theorem quadForm_quadModel (A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ : Matrix ι ι ℝ) (a b c d s θ : ℝ)
    (x : ι → ℝ) :
    ∑ i, ∑ j, quadModel A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ a b c d s θ i j * x i * x j =
      ((b - s) * (d - θ) * (∑ i, ∑ j, A₀₀ i j * x i * x j) +
          (s - a) * (d - θ) * (∑ i, ∑ j, A₁₀ i j * x i * x j) +
          (b - s) * (θ - c) * (∑ i, ∑ j, A₀₁ i j * x i * x j) +
          (s - a) * (θ - c) * (∑ i, ∑ j, A₁₁ i j * x i * x j)) / ((b - a) * (d - c)) +
        bubble a b s * (∑ i, ∑ j, B₀ i j * x i * x j) +
        bubble c d θ * ∑ i, ∑ j, B₁ i j * x i * x j := by
  -- the right side becomes one double sum (the pattern of `HarmonicExpansion`)
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [quadModel, Matrix.of_apply]
  ring

/-- **The model with zero curvatures.** With `B₀ = B₁ = 0` the form of the model with the corner
matrices of `G` is the bilinear interpolant of the forms of `G` at the corners. So the
comparison `MatrixCellBound.abs_quadForm_sub_quadModel_le` with zero curvatures has the left
side of `MatrixCellBound.abs_quadForm_sub_bilinearInterpolant_le`. -/
theorem quadForm_quadModel_zero (G : ℝ → ℝ → Matrix ι ι ℝ) (a b c d s θ : ℝ) (x : ι → ℝ) :
    ∑ i, ∑ j, quadModel (G a c) (G b c) (G a d) (G b d) 0 0 a b c d s θ i j * x i * x j =
      bilinearInterpolant (fun u v ↦ ∑ i, ∑ j, G u v i j * x i * x j) a b c d s θ := by
  rw [quadForm_quadModel (G a c) (G b c) (G a d) (G b d) 0 0 a b c d s θ x,
    bilinearInterpolant_eq_div]
  -- `simp` removes the two forms of the zero matrix and closes the goal.
  simp

/-- **The interpolation error of `G` minus the bubbles.** For
`H = G - bubble a b s • B₀ - bubble c d θ • B₁` on the cell `[a, b] × [c, d]`, the form of `H`
minus the bilinear interpolant of its corner values is the form of `G` minus the form of the
quadratic model of `G`. The bubbles vanish at the corners, so the interpolant sees the corner
values of `G` only, and the form is linear in the matrix. No condition on the cell is needed. -/
theorem quadForm_sub_bubble_sub_bilinearInterpolant (G : ℝ → ℝ → Matrix ι ι ℝ)
    (B₀ B₁ : Matrix ι ι ℝ) (a b c d s θ : ℝ) (x : ι → ℝ) :
    ∑ i, ∑ j, (G s θ - bubble a b s • B₀ - bubble c d θ • B₁) i j * x i * x j -
        bilinearInterpolant (fun u v ↦
          ∑ i, ∑ j, (G u v - bubble a b u • B₀ - bubble c d v • B₁) i j * x i * x j)
          a b c d s θ =
      ∑ i, ∑ j, G s θ i j * x i * x j -
        ∑ i, ∑ j, quadModel (G a c) (G b c) (G a d) (G b d) B₀ B₁ a b c d s θ i j * x i * x j := by
  -- the form is linear in the matrix
  have hform : ∀ (M : Matrix ι ι ℝ) (u v : ℝ),
      ∑ i, ∑ j, (M - u • B₀ - v • B₁) i j * x i * x j =
        (∑ i, ∑ j, M i j * x i * x j) - u * (∑ i, ∑ j, B₀ i j * x i * x j) -
          v * ∑ i, ∑ j, B₁ i j * x i * x j := by
    intro M u v
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [bilinearInterpolant_eq_div,
    quadForm_quadModel (G a c) (G b c) (G a d) (G b d) B₀ B₁ a b c d s θ x]
  -- `hform` rewrites the five forms, and the bubbles vanish at the corners
  simp only [hform, bubble_left, bubble_right]
  ring

namespace MatrixCellBound

variable {G Gs Gss Gθ Gθθ : ℝ → ℝ → Matrix ι ι ℝ} {B₀ B₁ : Matrix ι ι ℝ}
  {a b c d D₀ D₁ E₀ E₁ : ℝ}

/-- **A matrix function minus two bubbles.** Let `G` satisfy `MatrixCellBound` on the cell
`[a, b] × [c, d]`, and let the Frobenius norms of `Gss - B₀` and `Gθθ - B₁` be at most `E₀` and
`E₁` inside the cell, for two constant matrices `B₀`, `B₁`. Then
`G - bubble p₀ q₀ s • B₀ - bubble p₁ q₁ θ • B₁` satisfies `MatrixCellBound` on the cell with the
bounds `(E₀, E₁)`, for all zeros `p₀`, `q₀`, `p₁`, `q₁` of the two bubbles. The second
derivative of a bubble is `1`, so the second derivatives are `Gss - B₀` and `Gθθ - B₁`. -/
theorem sub_bubble (hG : MatrixCellBound G Gs Gss Gθ Gθθ a b c d D₀ D₁) (p₀ q₀ p₁ q₁ : ℝ)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (h₀ : ∀ θ ∈ Set.Icc c d, ∀ s ∈ Set.Ioo a b, ∑ i, ∑ j, (Gss s θ i j - B₀ i j) ^ 2 ≤ E₀ ^ 2)
    (h₁ : ∀ s ∈ Set.Icc a b, ∀ θ ∈ Set.Ioo c d, ∑ i, ∑ j, (Gθθ s θ i j - B₁ i j) ^ 2 ≤ E₁ ^ 2) :
    MatrixCellBound (fun s θ ↦ G s θ - bubble p₀ q₀ s • B₀ - bubble p₁ q₁ θ • B₁)
      (fun s θ ↦ Gs s θ - (s - (p₀ + q₀) / 2) • B₀) (fun s θ ↦ Gss s θ - B₀)
      (fun s θ ↦ Gθ s θ - (θ - (p₁ + q₁) / 2) • B₁) (fun s θ ↦ Gθθ s θ - B₁)
      a b c d E₀ E₁ where
  -- `(A - r • B) i j` is `A i j - r * B i j` by `rfl`; the `change` lines state the entries
  -- these `change` lines hold by `rfl` (as `Matrix.sub_apply`, `Matrix.smul_apply`).
  contS i j θ hθ := by
    change ContinuousOn (fun s ↦ G s θ i j - bubble p₀ q₀ s * B₀ i j - bubble p₁ q₁ θ * B₁ i j)
      (Set.Icc a b)
    exact ((hG.contS i j θ hθ).sub
      ((continuous_bubble p₀ q₀).continuousOn.mul_const (B₀ i j))).sub continuousOn_const
  derivS i j θ hθ s hs := by
    change HasDerivAt (fun z ↦ G z θ i j - bubble p₀ q₀ z * B₀ i j - bubble p₁ q₁ θ * B₁ i j)
      (Gs s θ i j - (s - (p₀ + q₀) / 2) * B₀ i j) s
    exact ((hG.derivS i j θ hθ s hs).sub
      ((hasDerivAt_bubble p₀ q₀ s).mul_const (B₀ i j))).sub_const _
  derivSS i j θ hθ s hs := by
    change HasDerivAt (fun z ↦ Gs z θ i j - (z - (p₀ + q₀) / 2) * B₀ i j)
      (Gss s θ i j - B₀ i j) s
    exact (hG.derivSS i j θ hθ s hs).sub
      (hasDerivAt_sub_mul_const ((p₀ + q₀) / 2) (B₀ i j) s)
  boundS θ hθ s hs := by
    change ∑ i, ∑ j, (Gss s θ i j - B₀ i j) ^ 2 ≤ E₀ ^ 2
    exact h₀ θ hθ s hs
  contθ i j s hs := by
    change ContinuousOn (fun θ ↦ G s θ i j - bubble p₀ q₀ s * B₀ i j - bubble p₁ q₁ θ * B₁ i j)
      (Set.Icc c d)
    exact ((hG.contθ i j s hs).sub continuousOn_const).sub
      ((continuous_bubble p₁ q₁).continuousOn.mul_const (B₁ i j))
  derivθ i j s hs θ hθ := by
    change HasDerivAt (fun z ↦ G s z i j - bubble p₀ q₀ s * B₀ i j - bubble p₁ q₁ z * B₁ i j)
      (Gθ s θ i j - (θ - (p₁ + q₁) / 2) * B₁ i j) θ
    exact ((hG.derivθ i j s hs θ hθ).sub_const _).sub
      ((hasDerivAt_bubble p₁ q₁ θ).mul_const (B₁ i j))
  derivθθ i j s hs θ hθ := by
    change HasDerivAt (fun z ↦ Gθ s z i j - (z - (p₁ + q₁) / 2) * B₁ i j)
      (Gθθ s θ i j - B₁ i j) θ
    exact (hG.derivθθ i j s hs θ hθ).sub
      (hasDerivAt_sub_mul_const ((p₁ + q₁) / 2) (B₁ i j) θ)
  boundθ s hs θ hθ := by
    change ∑ i, ∑ j, (Gθθ s θ i j - B₁ i j) ^ 2 ≤ E₁ ^ 2
    exact h₁ s hs θ hθ
  nonnegS := hE₀
  nonnegθ := hE₁

/-- **The form of `G` against the form of its quadratic model.** Let `G` satisfy
`MatrixCellBound` on the cell `[a, b] × [c, d]`, and let the Frobenius norms of `Gss - B₀` and
`Gθθ - B₁` be at most `E₀` and `E₁` inside the cell, for two constant matrices `B₀`, `B₁`. Then
at every point of the cell

`|xᵀ G(s, θ) x - xᵀ quadModel(s, θ) x| ≤ (E₀ (b - a)² + E₁ (d - c)²) / 8 · |x|²`,

for the model with the corner values of `G` and the curvatures `B₀`, `B₁`. This is the
interpolation estimate `abs_quadForm_sub_bilinearInterpolant_le` for `G` minus the two bubbles
(`sub_bubble`), whose interpolation error is the left side
(`quadForm_sub_bubble_sub_bilinearInterpolant`). -/
theorem abs_quadForm_sub_quadModel_le (hG : MatrixCellBound G Gs Gss Gθ Gθθ a b c d D₀ D₁)
    (hab : a < b) (hcd : c < d) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (h₀ : ∀ θ ∈ Set.Icc c d, ∀ s ∈ Set.Ioo a b, ∑ i, ∑ j, (Gss s θ i j - B₀ i j) ^ 2 ≤ E₀ ^ 2)
    (h₁ : ∀ s ∈ Set.Icc a b, ∀ θ ∈ Set.Ioo c d, ∑ i, ∑ j, (Gθθ s θ i j - B₁ i j) ^ 2 ≤ E₁ ^ 2)
    (x : ι → ℝ) {s θ : ℝ} (hs : s ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) :
    |x ⬝ᵥ G s θ *ᵥ x -
        x ⬝ᵥ quadModel (G a c) (G b c) (G a d) (G b d) B₀ B₁ a b c d s θ *ᵥ x| ≤
      (E₀ * (b - a) ^ 2 + E₁ * (d - c) ^ 2) / 8 * (x ⬝ᵥ x) := by
  have key := (hG.sub_bubble a b c d hE₀ hE₁ h₀ h₁).abs_quadForm_sub_bilinearInterpolant_le
    hab hcd x hs hθ
  -- the left side of `key` is the left side of the identity, up to beta
  rw [quadForm_sub_bubble_sub_bilinearInterpolant G B₀ B₁ a b c d s θ x] at key
  have hv : ∀ M : Matrix ι ι ℝ, x ⬝ᵥ M *ᵥ x = ∑ i, ∑ j, M i j * x i * x j := fun M ↦
    (CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec M x).symm
  rw [hv, hv, ← CAS.Analysis.Matrix.sum_sq_eq_dotProduct x]
  exact key.trans (le_of_eq (by ring))

/-- **The form of `G + S` from below, by the model.** Under the hypotheses of
`abs_quadForm_sub_quadModel_le`, let `S` be any matrix. If `m |x|² ≤ xᵀ (quadModel + S) x` at a
point `(s, θ)` of the cell, then

`(m - (E₀ (b - a)² + E₁ (d - c)²) / 8) |x|² ≤ xᵀ (G(s, θ) + S) x`.

The form is additive in the matrix, and the two-sided bound gives the rest. The statement is
at one point, so `S` may be the value there of another matrix function. -/
theorem le_dotProduct_mulVec_add_of_quadModel
    (hG : MatrixCellBound G Gs Gss Gθ Gθθ a b c d D₀ D₁) (hab : a < b) (hcd : c < d)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (h₀ : ∀ θ ∈ Set.Icc c d, ∀ s ∈ Set.Ioo a b, ∑ i, ∑ j, (Gss s θ i j - B₀ i j) ^ 2 ≤ E₀ ^ 2)
    (h₁ : ∀ s ∈ Set.Icc a b, ∀ θ ∈ Set.Ioo c d, ∑ i, ∑ j, (Gθθ s θ i j - B₁ i j) ^ 2 ≤ E₁ ^ 2)
    (x : ι → ℝ) {s θ : ℝ} (hs : s ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) (S : Matrix ι ι ℝ)
    {m : ℝ}
    (hN : m * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (quadModel (G a c) (G b c) (G a d) (G b d) B₀ B₁ a b c d s θ + S) *ᵥ x) :
    (m - (E₀ * (b - a) ^ 2 + E₁ * (d - c) ^ 2) / 8) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G s θ + S) *ᵥ x := by
  have h := (abs_le.mp (hG.abs_quadForm_sub_quadModel_le hab hcd hE₀ hE₁ h₀ h₁ x hs hθ)).1
  rw [Matrix.add_mulVec, dotProduct_add] at hN ⊢
  have e : (m - (E₀ * (b - a) ^ 2 + E₁ * (d - c) ^ 2) / 8) * (x ⬝ᵥ x) =
      m * (x ⬝ᵥ x) - (E₀ * (b - a) ^ 2 + E₁ * (d - c) ^ 2) / 8 * (x ⬝ᵥ x) := by ring
  rw [e]
  linarith

end MatrixCellBound

end PDE.Analysis.Approximation
