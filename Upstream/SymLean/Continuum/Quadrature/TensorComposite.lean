/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Continuum.Quadrature.NodalRule
public import Upstream.SymLean.Continuum.Quadrature.NewtonCotesSeven

/-!
# Composite rules in two variables

## Motivation

A composite rule is applied in each of two variables. What is the error of the product rule on a
rectangle, in terms of the two one-dimensional errors?

## The idea

Write `I` for the double integral of `F` over `[a,b] × [c,d]`, `Qx` and `Qy` for the composite
rules in the two variables, and `Q = Qx Qy` for the product rule. Adding and subtracting
`∫ₐᵇ Qy(F(x, ·)) dx` gives

`I - Q = ∫ₐᵇ (∫_c^d F(x, y) dy - Qy(F(x, ·))) dx + Qy(y ↦ ∫ₐᵇ F(x, y) dx - Qx(F(·, y)))`.

The first term is an integral of one-dimensional errors in `y`, at most `(b-a) εy`. The second is
the rule `Qy` applied to one-dimensional errors in `x`. A composite rule is a sum of point values
with weights, and if the weights are nonnegative and add up to `d - c`, the second term is at
most `(d-c) εx`. No mixed derivative and no product structure of `F` enters.

## Main results

* `uniformCompositeValue_eq_sum` (all rules): a composite rule is a finite sum of point values.
* `uniformCompositeValue_finset_sum` (all rules): it is linear in the function.
* `abs_integral_integral_sub_tensor_le` (all rules with nonnegative weights and total weight
  `1` in the second variable): `|I - Q| ≤ (b-a) εy + (d-c) εx`.
* `newtonCotesSevenRule.abs_integral_integral_sub_tensor_le` (one rule, all `F` with pure
  eighth derivatives bounded): the product seven-point rule has error at most
  `(3/2800) (b-a) (d-c) (hx⁸ Cx + hy⁸ Cy)`. On `[0,π/2]²` the constant is `3π²/11200`, which is
  the estimate on p. 66 of Hou, Wang and Yang (arXiv:2509.25116v3).

## Relations

The nodal form of a rule on an interval is `QuadratureRule.toNodalRule`, with
`toNodalRule_eval`, `toNodalRule_positive` and `toNodalRule_nodesIn`; a composite rule is the sum
of these over its panels. The one-dimensional bound of the seven-point rule is
`newtonCotesSevenRule.norm_integral_sub_composite_le`. `CompositeMidpointSquare` treats the
midpoint rule on a square by another argument.

## What stays open

The double integral is the iterated one, `∫ₐᵇ ∫_c^d F(x, y) dy dx`, and its integrability in `x`
is a hypothesis. That it equals the integral over the rectangle, for continuous `F`, is Fubini's
theorem and is not used here.
-/

@[expose] public section

open MeasureTheory Set

namespace CAS.Continuum

/-- A composite rule is a finite sum of point values: over the panels `k < N` and the terms `i`
of the rule, with the weight `(y_{k+1} - y_k) wᵢ` at the node `y_k + tᵢ (y_{k+1} - y_k)`. -/
theorem uniformCompositeValue_eq_sum (rule : QuadratureRule) (g : ℝ → ℝ) (N : ℕ) (c d : ℝ) :
    uniformCompositeValue rule g N c d =
      ∑ p ∈ Finset.range N ×ˢ (Finset.univ : Finset (Fin rule.terms.length)),
        (uniformMeshPoint c d N (p.1 + 1) - uniformMeshPoint c d N p.1) * rule.terms[p.2].1 *
          g (uniformMeshPoint c d N p.1 + rule.terms[p.2].2 *
            (uniformMeshPoint c d N (p.1 + 1) - uniformMeshPoint c d N p.1)) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← QuadratureRule.toNodalRule_eval]
  rfl

/-- A composite rule is linear in the function. -/
theorem uniformCompositeValue_finset_sum (rule : QuadratureRule) {ι : Type*} (s : Finset ι)
    (v : ι → ℝ) (g : ι → ℝ → ℝ) (N : ℕ) (a b : ℝ) :
    uniformCompositeValue rule (fun x ↦ ∑ i ∈ s, v i * g i x) N a b =
      ∑ i ∈ s, v i * uniformCompositeValue rule (g i) N a b := by
  simp only [uniformCompositeValue, QuadratureRule.valueOn_finset_sum,
    QuadratureRule.valueOn_const_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The error of a product rule.** Let `Qx` and `Qy` be composite rules on `[a,b]` and `[c,d]`,
the second with nonnegative weights of total `1`. If the rule in `x` has error at most `εx` on
every line `y = const` and the rule in `y` has error at most `εy` on every line `x = const`, then
the product rule has error at most `(b-a) εy + (d-c) εx` on the rectangle. -/
theorem abs_integral_integral_sub_tensor_le {ruleX ruleY : QuadratureRule}
    (hpos : ∀ term ∈ ruleY.terms, 0 ≤ term.1) (hone : ruleY.moment 0 = 1)
    {F : ℝ → ℝ → ℝ} {a b c d εx εy : ℝ} {N0 N1 : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hN1 : 0 < N1)
    (hFint : ∀ y ∈ Icc c d, IntervalIntegrable (fun x ↦ F x y) volume a b)
    (hAint : IntervalIntegrable (fun x ↦ ∫ y in c..d, F x y) volume a b)
    (hx : ∀ y ∈ Icc c d,
      |(∫ x in a..b, F x y) - uniformCompositeValue ruleX (fun x ↦ F x y) N0 a b| ≤ εx)
    (hy : ∀ x ∈ Icc a b,
      |(∫ y in c..d, F x y) - uniformCompositeValue ruleY (F x) N1 c d| ≤ εy) :
    |(∫ x in a..b, ∫ y in c..d, F x y) -
        uniformCompositeValue ruleX (fun x ↦ uniformCompositeValue ruleY (F x) N1 c d) N0 a b| ≤
      (b - a) * εy + (d - c) * εx := by
  -- The rule in `y` as a sum of point values `W p * g (Y p)`.
  set s := Finset.range N1 ×ˢ (Finset.univ : Finset (Fin ruleY.terms.length)) with hs
  set W : ℕ × Fin ruleY.terms.length → ℝ := fun p ↦
    (uniformMeshPoint c d N1 (p.1 + 1) - uniformMeshPoint c d N1 p.1) * ruleY.terms[p.2].1
    with hWdef
  set Y : ℕ × Fin ruleY.terms.length → ℝ := fun p ↦ uniformMeshPoint c d N1 p.1 +
    ruleY.terms[p.2].2 * (uniformMeshPoint c d N1 (p.1 + 1) - uniformMeshPoint c d N1 p.1)
    with hYdef
  have hrep : ∀ g : ℝ → ℝ, uniformCompositeValue ruleY g N1 c d = ∑ p ∈ s, W p * g (Y p) :=
    fun g ↦ uniformCompositeValue_eq_sum ruleY g N1 c d
  have hwidth : ∀ k : ℕ, uniformMeshPoint c d N1 (k + 1) - uniformMeshPoint c d N1 k =
      (d - c) / N1 := fun k ↦ uniformMeshPoint_succ_sub c d hN1 k
  have hwidth0 : 0 ≤ (d - c) / N1 := div_nonneg (sub_nonneg.mpr hcd) (Nat.cast_nonneg _)
  have hW : ∀ p ∈ s, 0 ≤ W p := fun p _ ↦ by
    simp only [hWdef, hwidth]
    exact mul_nonneg hwidth0 (hpos _ (List.getElem_mem p.2.2))
  have hY : ∀ p ∈ s, Y p ∈ Icc c d := fun p hp ↦ by
    have hk : p.1 < N1 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hunit := ruleY.nodes_mem_unit ruleY.terms[p.2] (List.getElem_mem p.2.2)
    refine Icc_uniformMeshPoint_subset hcd hk ⟨?_, ?_⟩
    · simp only [hYdef, hwidth]
      exact le_add_of_nonneg_right (mul_nonneg hunit.1 hwidth0)
    · simp only [hYdef, hwidth]
      linarith [mul_le_mul_of_nonneg_right hunit.2 hwidth0, hwidth p.1]
  have hWsum : ∑ p ∈ s, W p = d - c := by
    have hmoment : ∑ i : Fin ruleY.terms.length, ruleY.terms[i].1 = 1 := by
      refine (Fin.sum_univ_fun_getElem ruleY.terms fun term ↦ term.1).trans ?_
      rw [← hone]
      simp [QuadratureRule.moment, QuadratureRule.normalizedValue, weightedSum,
        Function.comp_def]
    have hN : (N1 : ℝ) ≠ 0 := by exact_mod_cast hN1.ne'
    rw [hs, Finset.sum_product]
    simp only [hWdef, hwidth, ← Finset.mul_sum, hmoment, mul_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp
  have hB : (fun x ↦ uniformCompositeValue ruleY (F x) N1 c d) =
      fun x ↦ ∑ p ∈ s, W p * F x (Y p) := funext fun x ↦ hrep (F x)
  have hBint : IntervalIntegrable (fun x ↦ ∑ p ∈ s, W p * F x (Y p)) volume a b := by
    have h := IntervalIntegrable.sum s (f := fun p x ↦ W p * F x (Y p)) (μ := volume) (a := a)
      (b := b) fun p hp ↦ (hFint _ (hY p hp)).const_mul _
    convert h using 1
    funext x
    simp [Finset.sum_apply]
  -- The rule in `y` applied to the errors of the rule in `x`.
  have h2 : (∫ x in a..b, ∑ p ∈ s, W p * F x (Y p)) -
      uniformCompositeValue ruleX (fun x ↦ ∑ p ∈ s, W p * F x (Y p)) N0 a b =
      ∑ p ∈ s, W p * ((∫ x in a..b, F x (Y p)) -
        uniformCompositeValue ruleX (fun x ↦ F x (Y p)) N0 a b) := by
    rw [intervalIntegral.integral_finsetSum fun p hp ↦ (hFint _ (hY p hp)).const_mul _,
      uniformCompositeValue_finset_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  have h2' : |(∫ x in a..b, ∑ p ∈ s, W p * F x (Y p)) -
      uniformCompositeValue ruleX (fun x ↦ ∑ p ∈ s, W p * F x (Y p)) N0 a b| ≤
      (d - c) * εx := by
    rw [h2, ← hWsum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hW p hp)]
    exact mul_le_mul_of_nonneg_left (hx _ (hY p hp)) (hW p hp)
  -- The integral of the errors of the rule in `y`.
  have h1 : |∫ x in a..b, ((∫ y in c..d, F x y) - ∑ p ∈ s, W p * F x (Y p))| ≤
      (b - a) * εy := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := εy)
      (f := fun x ↦ (∫ y in c..d, F x y) - ∑ p ∈ s, W p * F x (Y p)) fun x hx' ↦ by
        rw [uIoc_of_le hab] at hx'
        rw [Real.norm_eq_abs, ← hrep (F x)]
        exact hy x (Ioc_subset_Icc_self hx')
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    linarith
  rw [hB]
  have hsplit : (∫ x in a..b, ∫ y in c..d, F x y) -
      uniformCompositeValue ruleX (fun x ↦ ∑ p ∈ s, W p * F x (Y p)) N0 a b =
      (∫ x in a..b, ((∫ y in c..d, F x y) - ∑ p ∈ s, W p * F x (Y p))) +
        ((∫ x in a..b, ∑ p ∈ s, W p * F x (Y p)) -
          uniformCompositeValue ruleX (fun x ↦ ∑ p ∈ s, W p * F x (Y p)) N0 a b) := by
    rw [intervalIntegral.integral_sub hAint hBint]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add h1 h2')

namespace newtonCotesSevenRule

/-- The weights of the seven-point rule are nonnegative. -/
theorem weights_nonneg : ∀ term ∈ newtonCotesSevenRule.terms, 0 ≤ term.1 := by
  intro term hterm
  simp only [newtonCotesSevenRule, List.mem_cons, List.not_mem_nil, or_false] at hterm
  rcases hterm with h | h | h | h | h | h | h <;> subst term <;> norm_num

/-- **The product seven-point rule on a rectangle.** Let `F` have continuous pure derivatives of
order eight in each variable on `[a,b] × [c,d]`, bounded by `Cx` and `Cy`. Then the composite
seven-point rule on `N0` panels in `x` and `N1` panels in `y`, with `hx = (b-a)/(6 N0)` and
`hy = (d-c)/(6 N1)`, has error at most `(3/2800) (b-a) (d-c) (hx⁸ Cx + hy⁸ Cy)`. On `[0,π/2]²`
the constant is `3π²/11200`. -/
theorem abs_integral_integral_sub_tensor_le {F : ℝ → ℝ → ℝ} {a b c d Cx Cy : ℝ} {N0 N1 : ℕ}
    (hab : a < b) (hcd : c < d) (hN0 : 0 < N0) (hN1 : 0 < N1)
    (hFx : ∀ y ∈ Icc c d, ContDiffOn ℝ 8 (fun x ↦ F x y) (Icc a b))
    (hFy : ∀ x ∈ Icc a b, ContDiffOn ℝ 8 (F x) (Icc c d))
    (hAint : IntervalIntegrable (fun x ↦ ∫ y in c..d, F x y) volume a b)
    (hCx : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b,
      ‖iteratedDerivWithin 8 (fun x ↦ F x y) (Icc a b) x‖ ≤ Cx)
    (hCy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ‖iteratedDerivWithin 8 (F x) (Icc c d) y‖ ≤ Cy) :
    |(∫ x in a..b, ∫ y in c..d, F x y) -
        uniformCompositeValue newtonCotesSevenRule
          (fun x ↦ uniformCompositeValue newtonCotesSevenRule (F x) N1 c d) N0 a b| ≤
      3 / 2800 * (b - a) * (d - c) *
        (((b - a) / (6 * N0)) ^ 8 * Cx + ((d - c) / (6 * N1)) ^ 8 * Cy) := by
  refine (CAS.Continuum.abs_integral_integral_sub_tensor_le weights_nonneg
    (exactUpTo_seven 0 (by norm_num) |>.trans (by norm_num)) hab.le hcd.le hN1
    (fun y hy ↦ ((hFx y hy).continuousOn).intervalIntegrable_of_Icc hab.le) hAint
    (fun y hy ↦ norm_integral_sub_composite_le hab hN0 (hFx y hy) (hCx y hy))
    (fun x hx ↦ norm_integral_sub_composite_le hcd hN1 (hFy x hx) (hCy x hx))).trans_eq ?_
  ring

end newtonCotesSevenRule

end CAS.Continuum
