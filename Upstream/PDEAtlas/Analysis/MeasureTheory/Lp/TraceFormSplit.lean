/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Integral.CollarEstimate
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.UnitProjection
public import Upstream.PDEAtlas.Analysis.InnerProductSpace.TraceFormBounds

/-!
# The trace form of square integrable fields under a split, in integrals

## Motivation

The trace bound of Remark 8 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 33) is the number
`∑ᵢⱼ (∫ ⟪qᵢ, qⱼ⟫) (∫ ⟪Eᵢ, Eⱼ⟫)` for two finite families of square integrable fields. A certificate
of the fields `Eⱼ` writes them as sums `Xⱼ + Yⱼ`, encloses the Gram matrix of the `Yⱼ` on a set
where a rule applies, and knows only norms of the `Xⱼ` and of the `Yⱼ` off that set. Which bound of
the number follows?

## The idea

The integrals `∫ ⟪f, g⟫` are the inner products of the classes of `f` and `g` in `L²`, so the
matrix of the integrals `∫ ⟪qᵢ, qⱼ⟫` is a Gram matrix, positive semidefinite, and the trace form
of the classes satisfies Young's inequality (`sum_sum_mul_inner_add_le`). The class of a sum is
the sum of the classes. For two fields that are sums of a field `P` and a field `F` that vanishes
off a measurable set `s`, the integral of the inner product is the integral over `s` plus the
integral of `⟪P, P'⟫` over the complement: on the complement the fields are `P` and `P'`. A
pairing of two fields is at most the product of bounds of their norms, on any measure, so also on
a restricted one.

## Main results

All for every measure space, every real inner product space and all square integrable functions
(scope: all).

* `posSemidef_of_integral_inner`: the matrix of the integrals `∫ ⟪qᵢ, qⱼ⟫` of a finite family is
  positive semidefinite.
* `sum_sum_mul_integral_inner_add_le`: Young's inequality for
  `∑ᵢⱼ Mᵢⱼ ∫ ⟪Xᵢ + Yᵢ, Xⱼ + Yⱼ⟫` with a positive semidefinite `M` and `t > 0`.
* `sum_sum_integral_inner_mul_integral_inner_add_le`: the same with `Mᵢⱼ = ∫ ⟪qᵢ, qⱼ⟫`, the trace
  form of Remark 8. The family `q` may live on another measure space.
* `abs_integral_inner_le_mul`: `|∫ ⟪f, g⟫| ≤ a b` from `∫ ‖f‖² ≤ a²`, `∫ ‖g‖² ≤ b²`.
* `integral_inner_add_eq_setIntegral_add`: for `F`, `F'` that vanish off a measurable set `s`,
  `∫ ⟪P + F, P' + F'⟫ = ∫_s ⟪P + F, P' + F'⟫ + ∫_{sᶜ} ⟪P, P'⟫`.

## Relations

`PDE.Analysis.inner_toLp_toLp` (`UnitProjection.lean`) turns integrals into inner products of
classes, `MeasureTheory.integrable_inner_of_memLp_two` and
`MeasureTheory.sq_integral_inner_le_integral_norm_sq_mul` are PDEAtlas's, the Young inequality is
`PDE.Analysis.sum_sum_mul_inner_add_le` (`TraceFormBounds.lean`).
`abs_integral_inner_le_mul` is `PDE.Analysis.abs_integral_inner_le_eLpNorm_mul` with the norms
replaced by bounds of the integrals of the squares, the form a certificate has.
`integral_inner_add_eq_setIntegral_add` at `P' = P`, `F' = F` is the identity behind level 8's
`NavierStokes.Nonuniqueness.integral_norm_sq_sub_eq_ball_add` (a ball, one field, written with
`q - P`). `November.even_residual_le_of_fields` (`Exact/Candidates/ResidualSplit.lean`) uses all of
them.

## What stays open

Level 8's `integral_norm_sq_sub_eq_ball_add` is not derived from the general identity here:
level 8 is not edited.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Remark 8, p. 33.
-/

@[expose] public section

namespace PDE.Analysis

open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-! ### The matrix of the integrals is a Gram matrix -/

omit [Fintype ι] in
/-- The matrix of the integrals `∫ ⟪qᵢ, qⱼ⟫` of a finite family of square integrable functions
is positive semidefinite: it is the Gram matrix of the classes in `L²`. -/
theorem posSemidef_of_integral_inner {q : ι → α → E} (hq : ∀ j, MemLp (q j) 2 μ) :
    (Matrix.of fun i j ↦ ∫ x, ⟪q i x, q j x⟫ ∂μ).PosSemidef := by
  have h := Matrix.posSemidef_gram ℝ fun j ↦ (hq j).toLp (q j)
  have e : Matrix.gram ℝ (fun j ↦ (hq j).toLp (q j)) =
      Matrix.of fun i j ↦ ∫ x, ⟪q i x, q j x⟫ ∂μ := by
    ext i j
    rw [Matrix.gram_apply, Matrix.of_apply, inner_toLp_toLp]
  rwa [e] at h

/-! ### Young's inequality for the trace form of functions -/

/-- **Young's inequality for the trace form of square integrable functions.** For a positive
semidefinite real matrix `M`, two finite families `X`, `Y` in `L²(μ)` and `t > 0`,

`∑ᵢⱼ Mᵢⱼ ∫ ⟪Xᵢ + Yᵢ, Xⱼ + Yⱼ⟫ ≤ (1 + t) ∑ᵢⱼ Mᵢⱼ ∫ ⟪Xᵢ, Xⱼ⟫ + (1 + 1/t) ∑ᵢⱼ Mᵢⱼ ∫ ⟪Yᵢ, Yⱼ⟫`.

It is the inequality of the classes in `L²`, where the class of `Xᵢ + Yᵢ` is the sum of the
classes. -/
theorem sum_sum_mul_integral_inner_add_le {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {X Y : ι → α → E} (hX : ∀ j, MemLp (X j) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ) {t : ℝ}
    (ht : 0 < t) :
    ∑ i, ∑ j, M i j * ∫ x, ⟪X i x + Y i x, X j x + Y j x⟫ ∂μ ≤
      (1 + t) * ∑ i, ∑ j, M i j * ∫ x, ⟪X i x, X j x⟫ ∂μ +
        (1 + 1 / t) * ∑ i, ∑ j, M i j * ∫ x, ⟪Y i x, Y j x⟫ ∂μ := by
  have key := sum_sum_mul_inner_add_le hM (fun j ↦ (hX j).toLp (X j))
    (fun j ↦ (hY j).toLp (Y j)) ht
  have hadd (i j : ι) : ⟪(hX i).toLp (X i) + (hY i).toLp (Y i),
      (hX j).toLp (X j) + (hY j).toLp (Y j)⟫ = ∫ x, ⟪X i x + Y i x, X j x + Y j x⟫ ∂μ :=
    inner_toLp_toLp ((hX i).add (hY i)) ((hX j).add (hY j))
  simp only [hadd, inner_toLp_toLp] at key
  exact key

/-- **Young's inequality for the trace form of Remark 8.** For a finite family `q` in `L²(ν)`
and two finite families `X`, `Y` in `L²(μ)`, with `Cᵢⱼ = ∫ ⟪qᵢ, qⱼ⟫` and `t > 0`,

`∑ᵢⱼ Cᵢⱼ ∫ ⟪Xᵢ + Yᵢ, Xⱼ + Yⱼ⟫ ≤ (1 + t) ∑ᵢⱼ Cᵢⱼ ∫ ⟪Xᵢ, Xⱼ⟫ + (1 + 1/t) ∑ᵢⱼ Cᵢⱼ ∫ ⟪Yᵢ, Yⱼ⟫`.

With the best `t` the square root of the trace form of the sums is at most the sum of the square
roots of the trace forms of the parts. -/
theorem sum_sum_integral_inner_mul_integral_inner_add_le {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {q : ι → β → E'} (hq : ∀ j, MemLp (q j) 2 ν) {X Y : ι → α → E}
    (hX : ∀ j, MemLp (X j) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ) {t : ℝ} (ht : 0 < t) :
    ∑ i, ∑ j, (∫ y, ⟪q i y, q j y⟫ ∂ν) * ∫ x, ⟪X i x + Y i x, X j x + Y j x⟫ ∂μ ≤
      (1 + t) * ∑ i, ∑ j, (∫ y, ⟪q i y, q j y⟫ ∂ν) * ∫ x, ⟪X i x, X j x⟫ ∂μ +
        (1 + 1 / t) * ∑ i, ∑ j, (∫ y, ⟪q i y, q j y⟫ ∂ν) * ∫ x, ⟪Y i x, Y j x⟫ ∂μ := by
  have h := sum_sum_mul_integral_inner_add_le (posSemidef_of_integral_inner hq) hX hY ht
  simp only [Matrix.of_apply] at h
  exact h

/-! ### A pairing from bounds of the norms, and a split of the domain -/

/-- **A pairing from bounds of the two norms.** If `∫ ‖f‖² ≤ a²` and `∫ ‖g‖² ≤ b²` with
`a, b ≥ 0`, then `|∫ ⟪f, g⟫| ≤ a b`, on every measure. -/
theorem abs_integral_inner_le_mul {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ a ^ 2)
    (hgb : ∫ x, ‖g x‖ ^ 2 ∂μ ≤ b ^ 2) : |∫ x, ⟪f x, g x⟫ ∂μ| ≤ a * b := by
  have h := sq_integral_inner_le_integral_norm_sq_mul hf hg
  have h2 : (∫ x, ⟪f x, g x⟫ ∂μ) ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul hfa hgb (integral_nonneg fun x ↦ sq_nonneg _) (sq_nonneg a))
  exact abs_le.mpr (abs_le_of_sq_le_sq' h2 (mul_nonneg ha hb))

/-- **The pairing of two sums, one part of each supported in a set.** Let `s` be measurable and
let `F`, `F'` vanish off `s`. Then for square integrable `P`, `P'`, `F`, `F'`,

`∫ ⟪P + F, P' + F'⟫ = ∫_s ⟪P + F, P' + F'⟫ + ∫_{sᶜ} ⟪P, P'⟫`.

The Gram entries of fields `P + F` therefore need the sums on `s` and the fields `P` alone on the
complement. -/
theorem integral_inner_add_eq_setIntegral_add {s : Set α} (hs : MeasurableSet s)
    {P P' F F' : α → E} (hP : MemLp P 2 μ) (hP' : MemLp P' 2 μ) (hF : MemLp F 2 μ)
    (hF' : MemLp F' 2 μ) (hFs : ∀ x, x ∉ s → F x = 0) (hFs' : ∀ x, x ∉ s → F' x = 0) :
    ∫ x, ⟪P x + F x, P' x + F' x⟫ ∂μ =
      (∫ x in s, ⟪P x + F x, P' x + F' x⟫ ∂μ) + ∫ x in sᶜ, ⟪P x, P' x⟫ ∂μ := by
  have hi : Integrable (fun x ↦ ⟪P x + F x, P' x + F' x⟫) μ :=
    integrable_inner_of_memLp_two (hP.add hF) (hP'.add hF')
  rw [← integral_add_compl hs hi]
  congr 1
  refine setIntegral_congr_fun hs.compl fun x hx ↦ ?_
  simp only [hFs x hx, hFs' x hx, add_zero]

end PDE.Analysis
