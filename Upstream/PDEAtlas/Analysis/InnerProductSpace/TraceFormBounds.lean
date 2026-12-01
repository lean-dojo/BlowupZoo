/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.InnerProductSpace.FiniteRankNorms

/-!
# The trace form of a finite-rank map under a split of its second family

## Motivation

The trace bound of a finite-rank map `f ↦ ∑ⱼ ⟪aⱼ, f⟫ bⱼ` is `∑ᵢⱼ ⟪aᵢ, aⱼ⟫ ⟪bᵢ, bⱼ⟫`. A
certificate often knows the vectors `bⱼ` only as sums `bⱼ = xⱼ + yⱼ` of two parts that it
encloses by different means. How large is the trace form of the sums in terms of the trace forms
of the two parts?

## The idea

For a positive semidefinite matrix `M` the map `b ↦ ∑ᵢⱼ Mᵢⱼ ⟪bᵢ, bⱼ⟫` is a nonnegative quadratic
form on families of vectors (Schur's product theorem, `sum_sum_mul_inner_nonneg`). A nonnegative
quadratic form `q` satisfies Young's inequality `q(x + y) ≤ (1 + t) q(x) + (1 + 1/t) q(y)` for
every `t > 0`: expand `q(t x - y) ≥ 0`. With the best `t` this is the triangle inequality of
`√q`. A certificate takes a rational `t` and needs no square root.

The form of any real matrix is at most the form of the absolute values of its entries at bounds
of the norms, by the Cauchy-Schwarz inequality entry by entry. This is the bound to use for a
part of which only the norms are known. Entrywise enclosures of the two factors give an upper
bound of every product.

## Main results

* `add_add_le_young_of_nonneg` (scope: all real numbers): `a + b + c ≤ (1 + t) a + (1 + 1/t) c`
  from `0 ≤ t² a - t b + c` and `t > 0`.
* `sum_sum_mul_inner_add_le` (scope: all positive semidefinite real matrices, all pairs of finite
  families in a real inner product space, all `t > 0`): Young's inequality for the trace form.
* `sum_sum_mul_inner_le_of_norm_le` (scope: all real matrices, all finite families, all bounds
  of the norms): `∑ᵢⱼ Mᵢⱼ ⟪bᵢ, bⱼ⟫ ≤ ∑ᵢⱼ |Mᵢⱼ| zᵢ zⱼ` when `‖bⱼ‖ ≤ zⱼ`.
* `mul_le_mul_of_abs_le`, `mul_add_le_of_abs_sub_le` (scope: all real numbers): a product from
  bounds of the two factors, and from enclosures `|c - C| ≤ ε`, `|b - G| ≤ η` with a second
  summand `|o| ≤ p`.

## Relations

Uses `PDE.Analysis.sum_sum_mul_inner_nonneg` (`FiniteRankNorms.lean`). The function forms for
square integrable fields are in `Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/TraceFormSplit.lean`,
and `November.even_residual_le_of_fields` (`Exact/Candidates/ResidualSplit.lean`) is the use. The
Young inequality of a norm is `PDE.norm_sub_sq_le_young`; level 8's
`NavierStokes.Nonuniqueness.even_residual_gram_of_split` applies it field by field and then
bounds the largest eigenvalue by the trace, which is weaker than the form here.

## What stays open

The triangle inequality `√q(x + y) ≤ √q(x) + √q(y)` is not stated: the certificates use the form
with `t`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Remark 8, p. 33.
-/

@[expose] public section

open Finset Matrix
open scoped RealInnerProductSpace

namespace PDE.Analysis

/-! ### Real numbers -/

/-- If `0 ≤ t² a - t b + c` for some `t > 0`, then `a + b + c ≤ (1 + t) a + (1 + 1/t) c`. This
is Young's inequality for a quadratic form with the values `a`, `c` and twice the bilinear value
`b`. -/
theorem add_add_le_young_of_nonneg {a b c t : ℝ} (ht : 0 < t)
    (h : 0 ≤ t ^ 2 * a - t * b + c) : a + b + c ≤ (1 + t) * a + (1 + 1 / t) * c := by
  have hc : t * (1 / t * c) = c := by
    rw [← mul_assoc, mul_one_div_cancel ht.ne', one_mul]
  have hb : t * b ≤ t * (t * a + 1 / t * c) := by
    rw [mul_add, hc]
    linarith
  have hb' : b ≤ t * a + 1 / t * c := le_of_mul_le_mul_left hb ht
  linarith

/-- A product is at most the product of bounds of the absolute values of its factors. -/
theorem mul_le_mul_of_abs_le {c b A B : ℝ} (hc : |c| ≤ A) (hb : |b| ≤ B) : c * b ≤ A * B :=
  (le_abs_self _).trans ((abs_mul c b).le.trans
    (mul_le_mul hc hb (abs_nonneg _) ((abs_nonneg _).trans hc)))

/-- **A product from enclosures of its factors.** If `|c - C| ≤ ε`, `|b - G| ≤ η` and `|o| ≤ p`,
then `c (b + o) ≤ C G + |C| η + ε (|G| + η) + (|C| + ε) p`. Here `b` is a number with a centre and
`o` a number of which only the size is known. -/
theorem mul_add_le_of_abs_sub_le {c C ε b G η o p : ℝ} (hc : |c - C| ≤ ε) (hb : |b - G| ≤ η)
    (ho : |o| ≤ p) :
    c * (b + o) ≤ C * G + |C| * η + ε * (|G| + η) + (|C| + ε) * p := by
  have hcabs : |c| ≤ |C| + ε := by
    have h := abs_sub_abs_le_abs_sub c C
    linarith
  have hbabs : |b| ≤ |G| + η := by
    have h := abs_sub_abs_le_abs_sub b G
    linarith
  have h1 : C * (b - G) ≤ |C| * η :=
    (le_abs_self _).trans ((abs_mul C (b - G)).le.trans
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
  have h2 : (c - C) * b ≤ ε * (|G| + η) := mul_le_mul_of_abs_le hc hbabs
  have h3 : c * o ≤ (|C| + ε) * p := mul_le_mul_of_abs_le hcabs ho
  have e : c * (b + o) = C * G + C * (b - G) + (c - C) * b + c * o := by ring
  rw [e]
  linarith

/-! ### The trace form -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-- **Young's inequality for the trace form.** For a positive semidefinite real matrix `M`, two
finite families `x`, `y` of a real inner product space and `t > 0`,

`∑ᵢⱼ Mᵢⱼ ⟪xᵢ + yᵢ, xⱼ + yⱼ⟫ ≤ (1 + t) ∑ᵢⱼ Mᵢⱼ ⟪xᵢ, xⱼ⟫ + (1 + 1/t) ∑ᵢⱼ Mᵢⱼ ⟪yᵢ, yⱼ⟫`.

The form `b ↦ ∑ᵢⱼ Mᵢⱼ ⟪bᵢ, bⱼ⟫` is nonnegative, and the inequality is its value at `t x - y`
expanded. With `M` the Gram matrix of a family `a` the three sums are trace forms of the maps
`f ↦ ∑ⱼ ⟪aⱼ, f⟫ bⱼ`. -/
theorem sum_sum_mul_inner_add_le {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x y : ι → F) {t : ℝ}
    (ht : 0 < t) :
    ∑ i, ∑ j, M i j * ⟪x i + y i, x j + y j⟫ ≤
      (1 + t) * ∑ i, ∑ j, M i j * ⟪x i, x j⟫ + (1 + 1 / t) * ∑ i, ∑ j, M i j * ⟪y i, y j⟫ := by
  have h := sum_sum_mul_inner_nonneg hM fun i ↦ t • x i - y i
  have e1 : ∑ i, ∑ j, M i j * ⟪t • x i - y i, t • x j - y j⟫ =
      t ^ 2 * (∑ i, ∑ j, M i j * ⟪x i, x j⟫) -
        t * (∑ i, ∑ j, M i j * (⟪x i, y j⟫ + ⟪y i, x j⟫)) + ∑ i, ∑ j, M i j * ⟪y i, y j⟫ := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have e2 : ∑ i, ∑ j, M i j * ⟪x i + y i, x j + y j⟫ =
      (∑ i, ∑ j, M i j * ⟪x i, x j⟫) + (∑ i, ∑ j, M i j * (⟪x i, y j⟫ + ⟪y i, x j⟫)) +
        ∑ i, ∑ j, M i j * ⟪y i, y j⟫ := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [inner_add_left, inner_add_right]
    ring
  rw [e1] at h
  rw [e2]
  exact add_add_le_young_of_nonneg ht h

/-- **The trace form from bounds of the norms.** For any real matrix `M` and a finite family `b`
with `‖bⱼ‖ ≤ zⱼ`, `∑ᵢⱼ Mᵢⱼ ⟪bᵢ, bⱼ⟫ ≤ ∑ᵢⱼ |Mᵢⱼ| zᵢ zⱼ`, by the Cauchy-Schwarz inequality in every
entry. -/
theorem sum_sum_mul_inner_le_of_norm_le (M : Matrix ι ι ℝ) (b : ι → F) {z : ι → ℝ}
    (hz : ∀ j, ‖b j‖ ≤ z j) :
    ∑ i, ∑ j, M i j * ⟪b i, b j⟫ ≤ ∑ i, ∑ j, |M i j| * (z i * z j) := by
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_abs_le le_rfl ((abs_real_inner_le_norm _ _).trans ?_)
  exact mul_le_mul (hz i) (hz j) (norm_nonneg _) ((norm_nonneg _).trans (hz i))

end PDE.Analysis
