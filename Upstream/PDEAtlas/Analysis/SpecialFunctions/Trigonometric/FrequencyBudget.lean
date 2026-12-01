/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.ArctanTrigBounds
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Budgets of the coefficients of a trigonometric sum by frequency

## Motivation

A quadrature rule in the radius `r` needs a bound of a derivative of high order of
`r ↦ cos β · g (β)`, `β = arctan (r / κ)`, where `g` is a trigonometric sum in `β` of high
degree whose coefficients of high frequency are small. One rate for all coefficients, the
bound `‖g‖₁ ∏_{t<n} (D + 2t) / κ` with the degree `D` of `g`, is far too large. Which bound
does the `n`-th derivative have, if a proof knows only how much the coefficients of `g` add up
to at each frequency, and `g` is built from sums and products of such functions?

## The idea

A trigonometric sum of degree at most `d` whose coefficients add up to at most `A` in absolute
value (`IsTrigSumLE g d A`) is bounded by `A`. By the product-to-sum identities the product of
two such sums has degree at most `d + e` and coefficient sum at most `A B`.

Along `β = arctan (r / κ)` one has `dβ/dr = cos² β / κ`. So the derivative in `r` of `g (β)`
is `cos² β · g' (β) / κ` (`derivAlongArctan`), again a trigonometric sum in `β`: its degree is
at most `d + 2` and its coefficient sum at most `(d / κ) A`. By induction the `n`-th derivative
is a sum of degree at most `d + 2n` with coefficient sum at most `A ∏_{t<n} (d + 2t) / κ`, and
this bounds its values. A coefficient of frequency `k` costs the rates `(k + 2t) / κ`, not
those of the largest frequency.

A budget is a polynomial `S` with real coefficients: `g` is a finite sum of pieces, the piece
`k` a trigonometric sum of degree at most `k` with coefficient sum at most `S.coeff k`
(`HasFrequencyBudget g S`). The exponent is a bound of the frequency, so mass may be moved to
a higher exponent (`HasFrequencyBudget.raise`). The pieces are the coefficients of a
polynomial over the ring of functions, and `g` is its value at `1`
(`hasFrequencyBudget_iff_exists_polynomial`). Sums and products of these polynomials give the
pieces of sums and products, so budgets add and multiply as polynomials. The bound of the
derivatives is taken piece by piece: it is the moment
`budgetMoment κ d n S = ∑_k S_k ∏_{t<n} (k + d + 2t) / κ`, with the shift `d` for a factor of
degree `d` such as `cos β`.

A row of functions has the budget `S` if its entries have budgets that add up to at most `S`,
coefficient by coefficient (`HasRowBudget`). Sums, multiples, convolutions and shifts of rows
have the budgets `S + T`, `Z S`, `S T` and `S`, and a series `∑_q φ_q w_q` with weights of
absolute value at most `1` has the budget of the row.

## Main results

* `IsTrigSumLE`, `IsTrigSumLE.mono`, `add`, `sum`, `const_mul`, `mul`, `abs_apply_le`,
  `isTrigSumLE_term`, `isTrigSumLE_const`, `isTrigSumLE_cos`, `isTrigSumLE_sin` (scope: all
  trigonometric sums with real coefficients, all degrees and bounds).
* `derivAlongArctan`, `hasDerivAt_comp_arctan_div` (all differentiable `g`, all `κ`),
  `isTrigSumLE_iterate_derivAlongArctan`, `iteratedDeriv_sum_comp_arctan_div`,
  `iteratedDerivBoundOn_sum_comp_arctan_div` (all finite families of trigonometric sums, all
  `κ ≥ 0`, all orders, all sets): the `n`-th derivative in `r` of `∑_k G_k (arctan (r / κ))`
  is at most `∑_k A_k ∏_{t<n} (D_k + 2t) / κ`.
* `HasFrequencyBudget`, `hasFrequencyBudget_iff_exists_polynomial`,
  `IsTrigSumLE.hasFrequencyBudget`, `hasFrequencyBudget_zero`, `hasFrequencyBudget_const`,
  `hasFrequencyBudget_cos`, `hasFrequencyBudget_sin`, `HasFrequencyBudget.add`, `sum`,
  `const_mul`, `mul`, `mono`, `raise`, `abs_apply_le` (all functions with a budget).
* `budgetMoment`, `budgetMoment_le_budgetMoment`, `budgetMoment_le_eval_one_mul_pow`,
  `budgetMoment_add`, `budgetMoment_monomial`, `budgetMoment_X_pow_mul`,
  `HasFrequencyBudget.iteratedDerivBoundOn_mul_comp_arctan_div`,
  `iteratedDerivBoundOn_comp_arctan_div`, `iteratedDerivBoundOn_cos_mul_comp_arctan_div`,
  `contDiff_comp_arctan_div`, `contDiff_cos_mul_comp_arctan_div` (all functions with a
  budget, all factors that are trigonometric sums, all `κ ≥ 0`, all sets): for `g` with the
  budget `S`, the `n`-th derivative of `cos (arctan (r / κ)) · g (arctan (r / κ))` is at most
  `budgetMoment κ 1 n S`, and that of `g (arctan (r / κ))` at most `budgetMoment κ 0 n S`.
* `HasRowBudget`, `HasRowBudget.add`, `mul_left`, `convolution`, `shift`, `of_le`,
  `hasFrequencyBudget_sum_mul` (all rows of functions with a budget).
* `isTrigSumLE_trigTermsEval` (all sparse sums of PDEAtlas): a list of terms is a
  trigonometric sum with its degree and its coefficient norm.

## Relations

`IteratedDerivBoundOn` (`PDE/Analysis/Calculus/IteratedDerivBound.lean`) is the form of the
bounds. `iteratedDerivBoundOn_trigTermsEval_arctan` (`ArctanTrigBounds.lean`) is the case of
one piece with rational coefficients and a positive rational scale: the `example` at the end of
this module derives its statement from `IsTrigSumLE.iteratedDerivBoundOn_comp_arctan_div`.
`Forcing.ArctanMode` of the paper-exact formalization of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/Forcing/CrossRadialField.lean`) is the case `κ = 22` of one
piece of bound `1`, and `Forcing.prod_arctanRate_le_pow` (`SeparatedLeibniz.lean`) is the step
from the rates to a power inside `budgetMoment_le_eval_one_mul_pow`. `RowExprBudget.lean` gives
the budget of a row expression of SymLean from the rules for rows, and band lists with
rational entries for the numbers.

## What stays open

The bounds use sums of absolute values of coefficients, so they do not see cancellation
between the pieces of a sum or of a product. The frequencies are natural numbers. PDEAtlas's
`iteratedDerivBoundOn_trigTermsEval_arctan` keeps its own proof; it can become a corollary
when this module moves into PDEAtlas.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset
open scoped ContDiff

/-! ### Trigonometric sums with a bound of the coefficient sum -/

/-- `g` is a trigonometric sum of degree at most `d` whose coefficients add up to at most `A` in
absolute value: `g x = ∑_{k ≤ d} (c k cos (k x) + s k sin (k x))` for all `x`, with
`∑_{k ≤ d} (|c k| + |s k|) ≤ A`. -/
def IsTrigSumLE (g : ℝ → ℝ) (d : ℕ) (A : ℝ) : Prop :=
  ∃ c s : ℕ → ℝ,
    (∀ x, g x = ∑ k ∈ range (d + 1), (c k * Real.cos (k * x) + s k * Real.sin (k * x))) ∧
      ∑ k ∈ range (d + 1), (|c k| + |s k|) ≤ A

variable {f g : ℝ → ℝ} {d e : ℕ} {A B : ℝ}

/-- The bound of the coefficient sum of a trigonometric sum is nonnegative. -/
theorem IsTrigSumLE.nonneg (h : IsTrigSumLE g d A) : 0 ≤ A := by
  obtain ⟨c, s, -, hA⟩ := h
  exact (sum_nonneg fun k _ ↦ add_nonneg (abs_nonneg (c k)) (abs_nonneg (s k))).trans hA

/-- A function that agrees everywhere with a trigonometric sum is one, with the same degree and
the same bound. -/
theorem IsTrigSumLE.congr (h : IsTrigSumLE f d A) (hgf : ∀ x, g x = f x) :
    IsTrigSumLE g d A := by
  obtain ⟨c, s, hf, hA⟩ := h
  exact ⟨c, s, fun x ↦ (hgf x).trans (hf x), hA⟩

/-- The values of a trigonometric sum are at most the bound of its coefficient sum:
`|g x| ≤ A` for every `x`. -/
theorem IsTrigSumLE.abs_apply_le (h : IsTrigSumLE g d A) (x : ℝ) : |g x| ≤ A := by
  obtain ⟨c, s, hg, hA⟩ := h
  rw [hg x]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ ↦ ?_).trans hA)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- The zero function is a trigonometric sum of every degree with the bound `0`. -/
theorem isTrigSumLE_zero (d : ℕ) : IsTrigSumLE (fun _ ↦ 0) d 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun x ↦ by simp, by simp⟩

/-- **One frequency.** For `k ≤ d` the function `a cos (k x) + b sin (k x)` is a trigonometric
sum of degree at most `d` with the bound `|a| + |b|`. -/
theorem isTrigSumLE_term (a b : ℝ) {k d : ℕ} (hk : k ≤ d) :
    IsTrigSumLE (fun x ↦ a * Real.cos (k * x) + b * Real.sin (k * x)) d (|a| + |b|) := by
  have hmem : k ∈ range (d + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
  have hfun : ∀ x : ℝ, a * Real.cos (k * x) + b * Real.sin (k * x) =
      ∑ j ∈ range (d + 1), ((if j = k then a else 0) * Real.cos (j * x) +
        (if j = k then b else 0) * Real.sin (j * x)) := fun x ↦ by
    rw [sum_eq_single_of_mem k hmem fun j _ hj ↦ by
      rw [ite_eq_right hj, ite_eq_right hj, zero_mul, zero_mul, add_zero]]
    rw [ite_eq_left rfl, ite_eq_left rfl]
  have hbound : ∑ j ∈ range (d + 1), (|if j = k then a else 0| + |if j = k then b else 0|) =
      |a| + |b| := by
    rw [sum_eq_single_of_mem k hmem fun j _ hj ↦ by
      rw [ite_eq_right hj, ite_eq_right hj, abs_zero, add_zero]]
    rw [ite_eq_left rfl, ite_eq_left rfl]
  exact ⟨fun j ↦ if j = k then a else 0, fun j ↦ if j = k then b else 0, hfun, le_of_eq hbound⟩

/-- A trigonometric sum of degree at most `d` with the bound `A` is one of every degree
`e ≥ d` with every bound `B ≥ A`. -/
theorem IsTrigSumLE.mono (h : IsTrigSumLE g d A) (hd : d ≤ e) (hA : A ≤ B) :
    IsTrigSumLE g e B := by
  obtain ⟨c, s, hg, hcs⟩ := h
  have hsub : range (d + 1) ⊆ range (e + 1) := range_subset_range.2 (Nat.succ_le_succ hd)
  have hin : ∀ k ∈ range (d + 1), k ≤ d := fun k hk ↦ Nat.le_of_lt_succ (mem_range.mp hk)
  have hout : ∀ k ∈ range (e + 1), k ∉ range (d + 1) → ¬k ≤ d := fun k _ hk hkd ↦
    hk (mem_range.mpr (Nat.lt_succ_of_le hkd))
  have hfun : ∀ x, g x = ∑ k ∈ range (e + 1), ((if k ≤ d then c k else 0) * Real.cos (k * x) +
      (if k ≤ d then s k else 0) * Real.sin (k * x)) := fun x ↦ by
    rw [hg x, ← sum_subset hsub fun k hk hk' ↦ by
      rw [ite_eq_right (hout k hk hk'), ite_eq_right (hout k hk hk'), zero_mul, zero_mul,
        add_zero]]
    exact sum_congr rfl fun k hk ↦ by rw [ite_eq_left (hin k hk), ite_eq_left (hin k hk)]
  have hbound : ∑ k ∈ range (e + 1),
      (|if k ≤ d then c k else 0| + |if k ≤ d then s k else 0|) =
      ∑ k ∈ range (d + 1), (|c k| + |s k|) := by
    rw [← sum_subset hsub fun k hk hk' ↦ by
      rw [ite_eq_right (hout k hk hk'), ite_eq_right (hout k hk hk'), abs_zero, add_zero]]
    exact sum_congr rfl fun k hk ↦ by rw [ite_eq_left (hin k hk), ite_eq_left (hin k hk)]
  exact ⟨fun k ↦ if k ≤ d then c k else 0, fun k ↦ if k ≤ d then s k else 0, hfun,
    le_of_eq_of_le hbound (hcs.trans hA)⟩

/-- The sum of two trigonometric sums of degree at most `d`: the bounds add. -/
theorem IsTrigSumLE.add (hf : IsTrigSumLE f d A) (hg : IsTrigSumLE g d B) :
    IsTrigSumLE (fun x ↦ f x + g x) d (A + B) := by
  obtain ⟨c, s, hf, hA⟩ := hf
  obtain ⟨c', s', hg, hB⟩ := hg
  have hfun : ∀ x, f x + g x = ∑ k ∈ range (d + 1),
      ((c k + c' k) * Real.cos (k * x) + (s k + s' k) * Real.sin (k * x)) := fun x ↦ by
    rw [hf x, hg x, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have hbound : ∑ k ∈ range (d + 1), (|c k + c' k| + |s k + s' k|) ≤ A + B := by
    refine le_trans ?_ (add_le_add hA hB)
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    have h1 := abs_add_le (c k) (c' k)
    have h2 := abs_add_le (s k) (s' k)
    linarith
  exact ⟨fun k ↦ c k + c' k, fun k ↦ s k + s' k, hfun, hbound⟩

/-- A finite sum of trigonometric sums of degree at most `d`: the bounds add. -/
theorem IsTrigSumLE.sum {ι : Type*} {t : Finset ι} {F : ι → ℝ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ t, IsTrigSumLE (F i) d (a i)) :
    IsTrigSumLE (fun x ↦ ∑ i ∈ t, F i x) d (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isTrigSumLE_zero d
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- A constant multiple of a trigonometric sum: the bound is multiplied by `|r|`. -/
theorem IsTrigSumLE.const_mul (h : IsTrigSumLE g d A) (r : ℝ) :
    IsTrigSumLE (fun x ↦ r * g x) d (|r| * A) := by
  obtain ⟨c, s, hg, hA⟩ := h
  have hfun : ∀ x, r * g x = ∑ k ∈ range (d + 1),
      (r * c k * Real.cos (k * x) + r * s k * Real.sin (k * x)) := fun x ↦ by
    rw [hg x, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  have hbound : ∑ k ∈ range (d + 1), (|r * c k| + |r * s k|) ≤ |r| * A := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hA (abs_nonneg r))
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_mul, mul_add]
  exact ⟨fun k ↦ r * c k, fun k ↦ r * s k, hfun, hbound⟩

/-- **The product of two terms of one frequency each, for `j ≤ k`.** The product of
`a cos (k x) + b sin (k x)` and `a' cos (j x) + b' sin (j x)` is a trigonometric sum of degree
at most `k + j` with the bound `(|a| + |b|) (|a'| + |b'|)`: the four product-to-sum identities
give a term of the frequency `k + j` and a term of the frequency `k - j`. -/
theorem isTrigSumLE_term_mul_term_of_le (a b a' b' : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    IsTrigSumLE (fun x ↦ (a * Real.cos (k * x) + b * Real.sin (k * x)) *
      (a' * Real.cos (j * x) + b' * Real.sin (j * x))) (k + j) ((|a| + |b|) * (|a'| + |b'|)) := by
  have key : ∀ x : ℝ, (a * Real.cos (k * x) + b * Real.sin (k * x)) *
      (a' * Real.cos (j * x) + b' * Real.sin (j * x)) =
      1 / 2 * (a * a' - b * b') * Real.cos ((k + j : ℕ) * x) +
        1 / 2 * (a * b' + b * a') * Real.sin ((k + j : ℕ) * x) +
      (1 / 2 * (a * a' + b * b') * Real.cos ((k - j : ℕ) * x) +
        1 / 2 * (b * a' - a * b') * Real.sin ((k - j : ℕ) * x)) := fun x ↦ by
    have h₁ : ((k + j : ℕ) : ℝ) * x = k * x + j * x := by rw [Nat.cast_add, add_mul]
    have h₂ : ((k - j : ℕ) : ℝ) * x = k * x - j * x := by rw [Nat.cast_sub hjk, sub_mul]
    rw [h₁, h₂, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
    ring
  have hb : |1 / 2 * (a * a' - b * b')| + |1 / 2 * (a * b' + b * a')| +
      (|1 / 2 * (a * a' + b * b')| + |1 / 2 * (b * a' - a * b')|) ≤
      (|a| + |b|) * (|a'| + |b'|) := by
    have half : ∀ u : ℝ, |1 / 2 * u| = 1 / 2 * |u| := fun u ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := abs_sub (a * a') (b * b')
    have h2 := abs_add_le (a * b') (b * a')
    have h3 := abs_add_le (a * a') (b * b')
    have h4 := abs_sub (b * a') (a * b')
    rw [abs_mul, abs_mul] at h1 h2 h3 h4
    rw [half, half, half, half]
    linarith
  have t₁ := isTrigSumLE_term (1 / 2 * (a * a' - b * b')) (1 / 2 * (a * b' + b * a'))
    (le_refl (k + j))
  have t₂ := isTrigSumLE_term (1 / 2 * (a * a' + b * b')) (1 / 2 * (b * a' - a * b'))
    ((Nat.sub_le k j).trans (Nat.le_add_right k j))
  exact ((t₁.add t₂).mono le_rfl hb).congr key

/-- **The product of two terms of one frequency each.** For all frequencies `k` and `j` the
product of `a cos (k x) + b sin (k x)` and `a' cos (j x) + b' sin (j x)` is a trigonometric sum
of degree at most `k + j` with the bound `(|a| + |b|) (|a'| + |b'|)`. -/
theorem isTrigSumLE_term_mul_term (a b a' b' : ℝ) (k j : ℕ) :
    IsTrigSumLE (fun x ↦ (a * Real.cos (k * x) + b * Real.sin (k * x)) *
      (a' * Real.cos (j * x) + b' * Real.sin (j * x))) (k + j) ((|a| + |b|) * (|a'| + |b'|)) := by
  rcases le_total j k with h | h
  · exact isTrigSumLE_term_mul_term_of_le a b a' b' h
  · exact ((isTrigSumLE_term_mul_term_of_le a' b' a b h).mono (le_of_eq (Nat.add_comm j k))
      (le_of_eq (mul_comm _ _))).congr fun x ↦ mul_comm _ _

/-- **The product of two trigonometric sums** of degrees at most `d` and `e` is a trigonometric
sum of degree at most `d + e`, and the bounds multiply: frequencies add under products. -/
theorem IsTrigSumLE.mul (hf : IsTrigSumLE f d A) (hg : IsTrigSumLE g e B) :
    IsTrigSumLE (fun x ↦ f x * g x) (d + e) (A * B) := by
  obtain ⟨c, s, hf, hA⟩ := hf
  obtain ⟨c', s', hg, hB⟩ := hg
  have key : IsTrigSumLE (fun x ↦ ∑ k ∈ range (d + 1), ∑ j ∈ range (e + 1),
      (c k * Real.cos (k * x) + s k * Real.sin (k * x)) *
        (c' j * Real.cos (j * x) + s' j * Real.sin (j * x))) (d + e)
      (∑ k ∈ range (d + 1), ∑ j ∈ range (e + 1), (|c k| + |s k|) * (|c' j| + |s' j|)) :=
    IsTrigSumLE.sum fun k hk ↦ IsTrigSumLE.sum fun j hj ↦
      (isTrigSumLE_term_mul_term (c k) (s k) (c' j) (s' j) k j).mono
        (Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp hk))
          (Nat.le_of_lt_succ (mem_range.mp hj))) le_rfl
  have hfun : ∀ x, f x * g x = ∑ k ∈ range (d + 1), ∑ j ∈ range (e + 1),
      (c k * Real.cos (k * x) + s k * Real.sin (k * x)) *
        (c' j * Real.cos (j * x) + s' j * Real.sin (j * x)) := fun x ↦ by
    rw [hf x, hg x, sum_mul_sum]
  have hA0 : 0 ≤ A :=
    (sum_nonneg fun k _ ↦ add_nonneg (abs_nonneg (c k)) (abs_nonneg (s k))).trans hA
  have hb : ∑ k ∈ range (d + 1), ∑ j ∈ range (e + 1), (|c k| + |s k|) * (|c' j| + |s' j|) ≤
      A * B :=
    calc ∑ k ∈ range (d + 1), ∑ j ∈ range (e + 1), (|c k| + |s k|) * (|c' j| + |s' j|)
        = (∑ k ∈ range (d + 1), (|c k| + |s k|)) * ∑ j ∈ range (e + 1), (|c' j| + |s' j|) :=
          (sum_mul_sum _ _ _ _).symm
      _ ≤ A * B := mul_le_mul hA hB
          (sum_nonneg fun j _ ↦ add_nonneg (abs_nonneg (c' j)) (abs_nonneg (s' j))) hA0
  exact (key.mono le_rfl hb).congr hfun

/-- A constant `c` is a trigonometric sum of every degree with the bound `|c|`. -/
theorem isTrigSumLE_const (c : ℝ) (d : ℕ) : IsTrigSumLE (fun _ ↦ c) d |c| := by
  have hfun : ∀ x : ℝ, c = c * Real.cos ((0 : ℕ) * x) + 0 * Real.sin ((0 : ℕ) * x) :=
    fun x ↦ by simp
  have hb : |c| + |(0 : ℝ)| ≤ |c| := by simp
  exact ((isTrigSumLE_term c 0 (Nat.zero_le d)).mono le_rfl hb).congr hfun

/-- `cos (k x)` is a trigonometric sum of degree `k` with the bound `1`. -/
theorem isTrigSumLE_cos (k : ℕ) : IsTrigSumLE (fun x ↦ Real.cos (k * x)) k 1 := by
  have hfun : ∀ x : ℝ, Real.cos (k * x) = 1 * Real.cos (k * x) + 0 * Real.sin (k * x) :=
    fun x ↦ by simp
  have hb : |(1 : ℝ)| + |(0 : ℝ)| ≤ 1 := by simp
  exact ((isTrigSumLE_term 1 0 (le_refl k)).mono le_rfl hb).congr hfun

/-- `sin (k x)` is a trigonometric sum of degree `k` with the bound `1`. -/
theorem isTrigSumLE_sin (k : ℕ) : IsTrigSumLE (fun x ↦ Real.sin (k * x)) k 1 := by
  have hfun : ∀ x : ℝ, Real.sin (k * x) = 0 * Real.cos (k * x) + 1 * Real.sin (k * x) :=
    fun x ↦ by simp
  have hb : |(0 : ℝ)| + |(1 : ℝ)| ≤ 1 := by simp
  exact ((isTrigSumLE_term 0 1 (le_refl k)).mono le_rfl hb).congr hfun

/-- `cos² β = 1/2 + cos (2β) / 2` is a trigonometric sum of degree `2` with the bound `1`. -/
theorem isTrigSumLE_cos_sq : IsTrigSumLE (fun β : ℝ ↦ Real.cos β ^ 2) 2 1 := by
  have hfun : ∀ β : ℝ, Real.cos β ^ 2 = 1 / 2 + 1 / 2 * Real.cos ((2 : ℕ) * β) := fun β ↦ by
    rw [Real.cos_sq β, Nat.cast_ofNat]
    ring
  have hb : |(1 / 2 : ℝ)| + |(1 / 2 : ℝ)| * 1 ≤ 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  exact (((isTrigSumLE_const (1 / 2) 2).add ((isTrigSumLE_cos 2).const_mul (1 / 2))).mono le_rfl
    hb).congr hfun

/-! ### Derivatives of trigonometric sums -/

/-- **The derivative of a trigonometric sum.** A trigonometric sum `g` of degree at most `d`
with the bound `A` has a derivative at every point, and the derivative is a trigonometric sum
of degree at most `d` with the bound `d A`: a term of frequency `k` gains the factor `k`. -/
theorem IsTrigSumLE.exists_hasDerivAt (h : IsTrigSumLE g d A) :
    ∃ g' : ℝ → ℝ, IsTrigSumLE g' d (d * A) ∧ ∀ x, HasDerivAt g (g' x) x := by
  obtain ⟨c, s, hg, hA⟩ := h
  have hb : ∑ k ∈ range (d + 1), (|(k : ℝ) * s k| + |-((k : ℝ) * c k)|) ≤ d * A :=
    calc ∑ k ∈ range (d + 1), (|(k : ℝ) * s k| + |-((k : ℝ) * c k)|)
        ≤ ∑ k ∈ range (d + 1), (d : ℝ) * (|c k| + |s k|) := sum_le_sum fun k hk ↦ by
          have hk' : (k : ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hk))
          have h1 := mul_le_mul_of_nonneg_right hk' (abs_nonneg (s k))
          have h2 := mul_le_mul_of_nonneg_right hk' (abs_nonneg (c k))
          rw [abs_neg, abs_mul, abs_mul, Nat.abs_cast]
          linarith
      _ = (d : ℝ) * ∑ k ∈ range (d + 1), (|c k| + |s k|) := (mul_sum _ _ _).symm
      _ ≤ d * A := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg d)
  have hd : ∀ x, HasDerivAt g (∑ k ∈ range (d + 1),
      (k * s k * Real.cos (k * x) + -(k * c k) * Real.sin (k * x))) x := fun x ↦ by
    rw [funext hg]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * y) (k : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (k : ℝ)
    have hterm : HasDerivAt (fun y : ℝ ↦ c k * Real.cos (k * y) + s k * Real.sin (k * y))
        (c k * (-Real.sin (k * x) * k) + s k * (Real.cos (k * x) * k)) x :=
      (hk.cos.const_mul (c k)).add (hk.sin.const_mul (s k))
    exact hterm.congr_deriv (by ring)
  exact ⟨fun x ↦ ∑ k ∈ range (d + 1),
      (k * s k * Real.cos (k * x) + -(k * c k) * Real.sin (k * x)),
    ⟨fun k ↦ k * s k, fun k ↦ -(k * c k), fun _ ↦ rfl, hb⟩, hd⟩

/-- A trigonometric sum is differentiable on the line. -/
theorem IsTrigSumLE.differentiable (h : IsTrigSumLE g d A) : Differentiable ℝ g := by
  obtain ⟨g', -, hg'⟩ := h.exists_hasDerivAt
  exact fun x ↦ (hg' x).differentiableAt

/-- The derivative of a trigonometric sum of degree at most `d` with the bound `A` is a
trigonometric sum of degree at most `d` with the bound `d A`. -/
theorem isTrigSumLE_deriv (h : IsTrigSumLE g d A) : IsTrigSumLE (deriv g) d (d * A) := by
  obtain ⟨g', h', hg'⟩ := h.exists_hasDerivAt
  exact h'.congr fun x ↦ (hg' x).deriv

/-- A trigonometric sum is smooth on the line. -/
theorem IsTrigSumLE.contDiff (h : IsTrigSumLE g d A) : ContDiff ℝ ∞ g := by
  obtain ⟨c, s, hg, -⟩ := h
  rw [funext hg]
  exact ContDiff.sum fun k _ ↦ by fun_prop

/-! ### Derivatives along `β = arctan (r / κ)` -/

/-- The derivative in `r` of `g (arctan (r / κ))`, as a function of `β = arctan (r / κ)`:
`cos² β · g' (β) / κ`, since `dβ/dr = cos² β / κ`. -/
def derivAlongArctan (κ : ℝ) (g : ℝ → ℝ) (β : ℝ) : ℝ :=
  Real.cos β ^ 2 * deriv g β / κ

/-- **The chain rule along `β = arctan (r / κ)`.** For every differentiable `g` and all real
`κ` and `r`, the function `r ↦ g (arctan (r / κ))` has the derivative
`derivAlongArctan κ g (arctan (r / κ))` at `r`. -/
theorem hasDerivAt_comp_arctan_div (hg : Differentiable ℝ g) (κ r : ℝ) :
    HasDerivAt (fun r ↦ g (Real.arctan (r / κ)))
      (derivAlongArctan κ g (Real.arctan (r / κ))) r := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r / κ) (1 / κ) r := (hasDerivAt_id' r).div_const κ
  have hβ : HasDerivAt (fun r : ℝ ↦ Real.arctan (r / κ))
      (1 / (1 + (r / κ) ^ 2) * (1 / κ)) r := h1.arctan
  have h := (hg (Real.arctan (r / κ))).hasDerivAt.comp r hβ
  refine h.congr_deriv ?_
  rw [derivAlongArctan, Real.cos_sq_arctan]
  ring

/-- **One derivative along `arctan` of a trigonometric sum.** For `κ ≥ 0` and a trigonometric
sum `g` of degree at most `d` with the bound `A`, the function `derivAlongArctan κ g` is a
trigonometric sum of degree at most `d + 2` with the bound `(d / κ) A`: the derivative of `g`
costs the factor `d`, and `cos²` has degree `2` and bound `1`. -/
theorem isTrigSumLE_derivAlongArctan {κ : ℝ} (hκ : 0 ≤ κ) (h : IsTrigSumLE g d A) :
    IsTrigSumLE (derivAlongArctan κ g) (d + 2) (d / κ * A) := by
  have hfun : ∀ β, derivAlongArctan κ g β = 1 / κ * (Real.cos β ^ 2 * deriv g β) := fun β ↦ by
    rw [derivAlongArctan]
    ring
  have hb : |1 / κ| * (1 * (d * A)) = d / κ * A := by
    rw [abs_of_nonneg (div_nonneg zero_le_one hκ)]
    ring
  exact (((isTrigSumLE_cos_sq.mul (isTrigSumLE_deriv h)).const_mul (1 / κ)).mono
    (le_of_eq (Nat.add_comm 2 d)) (le_of_eq hb)).congr hfun

/-- **The `n`-th derivative along `arctan` of a trigonometric sum.** For `κ ≥ 0` and a
trigonometric sum `g` of degree at most `d` with the bound `A`, the `n`-th iterate of
`derivAlongArctan κ` on `g` is a trigonometric sum of degree at most `d + 2n` with the bound
`A ∏_{t<n} (d + 2t) / κ`. -/
theorem isTrigSumLE_iterate_derivAlongArctan {κ : ℝ} (hκ : 0 ≤ κ) (h : IsTrigSumLE g d A)
    (n : ℕ) :
    IsTrigSumLE ((derivAlongArctan κ)^[n] g) (d + 2 * n)
      (A * ∏ t ∈ range n, ((d + 2 * t : ℕ) : ℝ) / κ) := by
  induction n with
  | zero =>
    have hA : A * ∏ t ∈ range 0, ((d + 2 * t : ℕ) : ℝ) / κ = A := by
      rw [prod_range_zero, mul_one]
    rw [hA]
    exact h.mono (Nat.le_add_right d _) le_rfl
  | succ n ih =>
    have hd : d + 2 * n + 2 ≤ d + 2 * (n + 1) := by omega
    have hA : ((d + 2 * n : ℕ) : ℝ) / κ * (A * ∏ t ∈ range n, ((d + 2 * t : ℕ) : ℝ) / κ) =
        A * ∏ t ∈ range (n + 1), ((d + 2 * t : ℕ) : ℝ) / κ := by
      rw [prod_range_succ]
      ring
    rw [Function.iterate_succ_apply']
    exact (isTrigSumLE_derivAlongArctan hκ ih).mono hd (le_of_eq hA)

/-- **The derivatives in `r` of a finite sum of trigonometric sums in `β = arctan (r / κ)`.**
For `κ ≥ 0` and trigonometric sums `G k`, `k ∈ t`, the `n`-th derivative of
`r ↦ ∑_{k ∈ t} G k (arctan (r / κ))` is `∑_{k ∈ t}` of the `n`-th iterate of
`derivAlongArctan κ` on `G k`, at `arctan (r / κ)`. -/
theorem iteratedDeriv_sum_comp_arctan_div {κ : ℝ} (hκ : 0 ≤ κ) {ι : Type*} {t : Finset ι}
    {G : ι → ℝ → ℝ} {D : ι → ℕ} {a : ι → ℝ} (hG : ∀ k ∈ t, IsTrigSumLE (G k) (D k) (a k))
    (n : ℕ) :
    iteratedDeriv n (fun r ↦ ∑ k ∈ t, G k (Real.arctan (r / κ))) =
      fun r ↦ ∑ k ∈ t, (derivAlongArctan κ)^[n] (G k) (Real.arctan (r / κ)) := by
  induction n with
  | zero => exact iteratedDeriv_zero
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext r
    have hterm : ∀ k ∈ t,
        HasDerivAt (fun r ↦ (derivAlongArctan κ)^[n] (G k) (Real.arctan (r / κ)))
          ((derivAlongArctan κ)^[n + 1] (G k) (Real.arctan (r / κ))) r := fun k hk ↦ by
      rw [Function.iterate_succ_apply']
      exact hasDerivAt_comp_arctan_div
        (isTrigSumLE_iterate_derivAlongArctan hκ (hG k hk) n).differentiable κ r
    exact (HasDerivAt.fun_sum hterm).deriv

/-- **The derivatives along `arctan` of a finite sum of trigonometric sums, piece by piece.**
Let `κ ≥ 0` and let `G k`, `k ∈ t`, be trigonometric sums of degrees at most `D k` with the
bounds `a k`. On every set the `n`-th derivative of `r ↦ ∑_{k ∈ t} G k (arctan (r / κ))` is at
most `∑_{k ∈ t} a k ∏_{j<n} (D k + 2j) / κ` in absolute value: every piece has the rates of its
own degree. -/
theorem iteratedDerivBoundOn_sum_comp_arctan_div {κ : ℝ} (hκ : 0 ≤ κ) {ι : Type*}
    {t : Finset ι} {G : ι → ℝ → ℝ} {D : ι → ℕ} {a : ι → ℝ}
    (hG : ∀ k ∈ t, IsTrigSumLE (G k) (D k) (a k)) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ ∑ k ∈ t, G k (Real.arctan (r / κ))) s
      (fun n ↦ ∑ k ∈ t, a k * ∏ j ∈ range n, ((D k + 2 * j : ℕ) : ℝ) / κ) := by
  intro n r _
  rw [iteratedDeriv_sum_comp_arctan_div hκ hG n]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦
    (isTrigSumLE_iterate_derivAlongArctan hκ (hG k hk) n).abs_apply_le _)

/-- **The derivatives along `arctan` of one trigonometric sum.** For `κ ≥ 0` and a
trigonometric sum `g` of degree at most `d` with the bound `A`, on every set the `n`-th
derivative of `r ↦ g (arctan (r / κ))` is at most `A ∏_{j<n} (d + 2j) / κ` in absolute
value. -/
theorem IsTrigSumLE.iteratedDerivBoundOn_comp_arctan_div {κ : ℝ} (hκ : 0 ≤ κ)
    (h : IsTrigSumLE g d A) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ g (Real.arctan (r / κ))) s
      (fun n ↦ A * ∏ j ∈ range n, ((d + 2 * j : ℕ) : ℝ) / κ) := by
  have h1 := iteratedDerivBoundOn_sum_comp_arctan_div hκ (t := ({0} : Finset ℕ))
    (G := fun _ ↦ g) (D := fun _ ↦ d) (a := fun _ ↦ A) (fun _ _ ↦ h) s
  simp only [sum_singleton] at h1
  exact h1

/-- The function `r ↦ arctan (r / κ)` is smooth on the line, for every real `κ`. -/
theorem contDiff_arctan_div (κ : ℝ) : ContDiff ℝ ∞ fun r : ℝ ↦ Real.arctan (r / κ) :=
  Real.contDiff_arctan.comp (contDiff_id.div_const κ)

/-! ### Budgets by frequency -/

/-- **A frequency budget.** `g` is a finite sum of pieces `G k`, the piece `k` a trigonometric
sum of degree at most `k` whose coefficients add up to at most `S.coeff k` in absolute value.
The budget `S` is a polynomial with real coefficients; its exponents are bounds of the
frequencies. A piece whose coefficient of `S` is zero vanishes, so the sum over the exponents
up to the degree of `S` holds all pieces. -/
def HasFrequencyBudget (g : ℝ → ℝ) (S : Polynomial ℝ) : Prop :=
  ∃ G : ℕ → ℝ → ℝ, (∀ x, g x = ∑ k ∈ range (S.natDegree + 1), G k x) ∧
    ∀ k, IsTrigSumLE (G k) k (S.coeff k)

variable {S T : Polynomial ℝ}

/-- **The pieces of a budget as a polynomial over the ring of functions.** `g` has the budget
`S` if and only if `g` is the value at `1` of a polynomial `P` with coefficients in the ring of
functions whose coefficient `k` is a trigonometric sum of degree at most `k` with the bound
`S.coeff k`. Sums and products of such polynomials give the pieces of sums and products. -/
theorem hasFrequencyBudget_iff_exists_polynomial :
    HasFrequencyBudget g S ↔
      ∃ P : Polynomial (ℝ → ℝ), P.eval 1 = g ∧ ∀ k, IsTrigSumLE (P.coeff k) k (S.coeff k) := by
  constructor
  · rintro ⟨G, hg, hG⟩
    refine ⟨∑ k ∈ range (S.natDegree + 1), Polynomial.monomial k (G k), ?_, fun j ↦ ?_⟩
    · funext x
      rw [Polynomial.eval_finsetSum, Finset.sum_apply, hg x]
      exact sum_congr rfl fun k _ ↦ by rw [Polynomial.eval_monomial, one_pow, mul_one]
    · rw [Polynomial.finsetSum_coeff]
      by_cases hj : j ∈ range (S.natDegree + 1)
      · rw [sum_eq_single_of_mem j hj fun k _ hk ↦
          Polynomial.coeff_monomial_of_ne (G k) hk.symm, Polynomial.coeff_monomial_same]
        exact hG j
      · rw [sum_eq_zero fun k hk ↦
          Polynomial.coeff_monomial_of_ne (G k) (ne_of_mem_of_not_mem hk hj).symm]
        exact (isTrigSumLE_zero j).mono le_rfl (hG j).nonneg
  · rintro ⟨P, rfl, hP⟩
    have hzero : ∀ N, S.natDegree < N → P.coeff N = 0 := fun N hN ↦ by
      have h := hP N
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hN] at h
      exact funext fun x ↦ abs_nonpos_iff.mp (h.abs_apply_le x)
    have hdeg : P.natDegree < S.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hzero)
    have hfun : ∀ x, P.eval 1 x = ∑ k ∈ range (S.natDegree + 1), P.coeff k x := fun x ↦ by
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_apply]
      exact sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one]
    exact ⟨fun k ↦ P.coeff k, hfun, hP⟩

/-- **One piece.** A trigonometric sum of degree at most `d` with the bound `A` has the budget
`A X^d`. -/
theorem IsTrigSumLE.hasFrequencyBudget (h : IsTrigSumLE g d A) :
    HasFrequencyBudget g (Polynomial.monomial d A) := by
  refine hasFrequencyBudget_iff_exists_polynomial.mpr ⟨Polynomial.monomial d g, ?_, fun k ↦ ?_⟩
  · rw [Polynomial.eval_monomial, one_pow, mul_one]
  · rw [Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    split_ifs with hk
    · rw [← hk]
      exact h
    · exact isTrigSumLE_zero k

/-- The zero function has the budget `0`. -/
theorem hasFrequencyBudget_zero : HasFrequencyBudget (fun _ ↦ 0) 0 :=
  ⟨fun _ _ ↦ 0, fun x ↦ by simp, fun k ↦ by
    rw [Polynomial.coeff_zero]
    exact isTrigSumLE_zero k⟩

/-- A constant `c` has the budget `|c|`, at the exponent `0`. -/
theorem hasFrequencyBudget_const (c : ℝ) :
    HasFrequencyBudget (fun _ ↦ c) (Polynomial.C |c|) := by
  rw [← Polynomial.monomial_zero_left]
  exact (isTrigSumLE_const c 0).hasFrequencyBudget

/-- `cos (k x)` has the budget `X ^ k`. -/
theorem hasFrequencyBudget_cos (k : ℕ) :
    HasFrequencyBudget (fun x ↦ Real.cos (k * x)) (Polynomial.X ^ k) := by
  rw [Polynomial.X_pow_eq_monomial]
  exact (isTrigSumLE_cos k).hasFrequencyBudget

/-- `sin (k x)` has the budget `X ^ k`. -/
theorem hasFrequencyBudget_sin (k : ℕ) :
    HasFrequencyBudget (fun x ↦ Real.sin (k * x)) (Polynomial.X ^ k) := by
  rw [Polynomial.X_pow_eq_monomial]
  exact (isTrigSumLE_sin k).hasFrequencyBudget

/-- A function that agrees everywhere with a function with a budget has the same budget. -/
theorem HasFrequencyBudget.congr (h : HasFrequencyBudget f S) (hgf : ∀ x, g x = f x) :
    HasFrequencyBudget g S := by
  obtain ⟨G, hf, hG⟩ := h
  exact ⟨G, fun x ↦ (hgf x).trans (hf x), hG⟩

/-- The coefficients of a budget are nonnegative. -/
theorem HasFrequencyBudget.coeff_nonneg (h : HasFrequencyBudget g S) (k : ℕ) :
    0 ≤ S.coeff k := by
  obtain ⟨G, -, hG⟩ := h
  exact (hG k).nonneg

/-- A budget can be replaced by a polynomial that is at least as large, coefficient by
coefficient. -/
theorem HasFrequencyBudget.mono (h : HasFrequencyBudget g S)
    (hST : ∀ k, S.coeff k ≤ T.coeff k) : HasFrequencyBudget g T := by
  obtain ⟨P, hP, hc⟩ := hasFrequencyBudget_iff_exists_polynomial.mp h
  exact hasFrequencyBudget_iff_exists_polynomial.mpr
    ⟨P, hP, fun k ↦ (hc k).mono le_rfl (hST k)⟩

/-- The sum of two functions with budgets has the sum of the budgets. -/
theorem HasFrequencyBudget.add (hf : HasFrequencyBudget f S) (hg : HasFrequencyBudget g T) :
    HasFrequencyBudget (fun x ↦ f x + g x) (S + T) := by
  obtain ⟨P, rfl, hP⟩ := hasFrequencyBudget_iff_exists_polynomial.mp hf
  obtain ⟨Q, rfl, hQ⟩ := hasFrequencyBudget_iff_exists_polynomial.mp hg
  refine hasFrequencyBudget_iff_exists_polynomial.mpr ⟨P + Q, Polynomial.eval_add, fun k ↦ ?_⟩
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (hP k).add (hQ k)

/-- A finite sum of functions with budgets has the sum of the budgets. -/
theorem HasFrequencyBudget.sum {ι : Type*} {t : Finset ι} {F : ι → ℝ → ℝ}
    {U : ι → Polynomial ℝ} (h : ∀ i ∈ t, HasFrequencyBudget (F i) (U i)) :
    HasFrequencyBudget (fun x ↦ ∑ i ∈ t, F i x) (∑ i ∈ t, U i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasFrequencyBudget_zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **The product of two functions with budgets has the product of the budgets**: the piece
`n` of the product is the sum of the products of the pieces `i` and `j` with `i + j = n`, and
frequencies add under products. -/
theorem HasFrequencyBudget.mul (hf : HasFrequencyBudget f S) (hg : HasFrequencyBudget g T) :
    HasFrequencyBudget (fun x ↦ f x * g x) (S * T) := by
  obtain ⟨P, rfl, hP⟩ := hasFrequencyBudget_iff_exists_polynomial.mp hf
  obtain ⟨Q, rfl, hQ⟩ := hasFrequencyBudget_iff_exists_polynomial.mp hg
  refine hasFrequencyBudget_iff_exists_polynomial.mpr ⟨P * Q, Polynomial.eval_mul, fun k ↦ ?_⟩
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  have key : IsTrigSumLE (fun x ↦ ∑ p ∈ antidiagonal k, P.coeff p.1 x * Q.coeff p.2 x) k
      (∑ p ∈ antidiagonal k, S.coeff p.1 * T.coeff p.2) :=
    IsTrigSumLE.sum fun p hp ↦
      ((hP p.1).mul (hQ p.2)).mono (le_of_eq (mem_antidiagonal.mp hp)) le_rfl
  exact key.congr fun x ↦ Finset.sum_apply x _ _

/-- A constant multiple `c g` of a function with the budget `S` has the budget `|c| S`. -/
theorem HasFrequencyBudget.const_mul (h : HasFrequencyBudget g S) (c : ℝ) :
    HasFrequencyBudget (fun x ↦ c * g x) (Polynomial.C |c| * S) :=
  (hasFrequencyBudget_const c).mul h

/-- **Mass may be moved to a higher exponent.** If `g` has the budget `S` and `φ k ≥ k` for all
`k`, then `g` has the budget `∑_k S_k X^{φ k}`, the sum over the exponents `k` up to the degree
of `S`. This puts a fine budget into bands. -/
theorem HasFrequencyBudget.raise (h : HasFrequencyBudget g S) {φ : ℕ → ℕ}
    (hφ : ∀ k, k ≤ φ k) :
    HasFrequencyBudget g
      (∑ k ∈ range (S.natDegree + 1), Polynomial.monomial (φ k) (S.coeff k)) := by
  obtain ⟨G, hg, hG⟩ := h
  have hsum : HasFrequencyBudget (fun x ↦ ∑ k ∈ range (S.natDegree + 1), G k x)
      (∑ k ∈ range (S.natDegree + 1), Polynomial.monomial (φ k) (S.coeff k)) :=
    HasFrequencyBudget.sum fun k _ ↦ ((hG k).mono (hφ k) le_rfl).hasFrequencyBudget
  exact hsum.congr hg

/-- **The value of a function with a budget** is at most the sum of the coefficients of the
budget: `|g x| ≤ S.eval 1` for every `x`. -/
theorem HasFrequencyBudget.abs_apply_le (h : HasFrequencyBudget g S) (x : ℝ) :
    |g x| ≤ S.eval 1 := by
  obtain ⟨G, hg, hG⟩ := h
  rw [hg x, Polynomial.eval_eq_sum_range]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [one_pow, mul_one]
  exact (hG k).abs_apply_le x

/-- A function with a budget is smooth on the line. -/
theorem HasFrequencyBudget.contDiff (h : HasFrequencyBudget g S) : ContDiff ℝ ∞ g := by
  obtain ⟨G, hg, hG⟩ := h
  rw [funext hg]
  exact ContDiff.sum fun k _ ↦ (hG k).contDiff

/-! ### The moments of a budget and the derivatives along `arctan` -/

/-- The moment of order `n` of a budget, with the shift `d` and the scale `κ`:
`∑_k S_k ∏_{t<n} (k + d + 2t) / κ`, the sum over the exponents `k` up to the degree of `S`. It
bounds the `n`-th derivative in `r` of `u (β) g (β)`, `β = arctan (r / κ)`, for `g` with the
budget `S` and a factor `u` of degree `d` with the bound `1`. -/
def budgetMoment (κ : ℝ) (d n : ℕ) (S : Polynomial ℝ) : ℝ :=
  ∑ k ∈ range (S.natDegree + 1), S.coeff k * ∏ t ∈ range n, ((k + d + 2 * t : ℕ) : ℝ) / κ

/-- The moment of a budget as a sum over the support of the polynomial. -/
theorem budgetMoment_eq_polynomial_sum (κ : ℝ) (d n : ℕ) (S : Polynomial ℝ) :
    budgetMoment κ d n S =
      S.sum fun k a ↦ a * ∏ t ∈ range n, ((k + d + 2 * t : ℕ) : ℝ) / κ :=
  (Polynomial.sum_over_range S
    (f := fun k a ↦ a * ∏ t ∈ range n, ((k + d + 2 * t : ℕ) : ℝ) / κ) fun _ ↦ zero_mul _).symm

/-- The moment of a budget as a sum over every range of exponents beyond the degree. -/
theorem budgetMoment_eq_sum_range (κ : ℝ) (d n : ℕ) {S : Polynomial ℝ} {N : ℕ}
    (hN : S.natDegree < N) :
    budgetMoment κ d n S =
      ∑ k ∈ range N, S.coeff k * ∏ t ∈ range n, ((k + d + 2 * t : ℕ) : ℝ) / κ := by
  rw [budgetMoment_eq_polynomial_sum]
  exact Polynomial.sum_over_range' S
    (f := fun k a ↦ a * ∏ t ∈ range n, ((k + d + 2 * t : ℕ) : ℝ) / κ) (fun _ ↦ zero_mul _) N hN

/-- The moment of the zero budget is zero. -/
theorem budgetMoment_zero (κ : ℝ) (d n : ℕ) : budgetMoment κ d n 0 = 0 := by
  rw [budgetMoment_eq_polynomial_sum]
  exact Polynomial.sum_zero_index _

/-- The moment is additive in the budget. -/
theorem budgetMoment_add (κ : ℝ) (d n : ℕ) (S T : Polynomial ℝ) :
    budgetMoment κ d n (S + T) = budgetMoment κ d n S + budgetMoment κ d n T := by
  rw [budgetMoment_eq_polynomial_sum, budgetMoment_eq_polynomial_sum,
    budgetMoment_eq_polynomial_sum]
  exact Polynomial.sum_add_index S T _ (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

/-- The moment of the budget `a X^e` is `a ∏_{t<n} (e + d + 2t) / κ`. -/
theorem budgetMoment_monomial (κ : ℝ) (d n e : ℕ) (a : ℝ) :
    budgetMoment κ d n (Polynomial.monomial e a) =
      a * ∏ t ∈ range n, ((e + d + 2 * t : ℕ) : ℝ) / κ := by
  rw [budgetMoment_eq_polynomial_sum]
  exact Polynomial.sum_monomial_index a _ (zero_mul _)

/-- The moment of the constant budget `a` is `a ∏_{t<n} (d + 2t) / κ`. -/
theorem budgetMoment_C (κ : ℝ) (d n : ℕ) (a : ℝ) :
    budgetMoment κ d n (Polynomial.C a) = a * ∏ t ∈ range n, ((d + 2 * t : ℕ) : ℝ) / κ := by
  rw [← Polynomial.monomial_zero_left, budgetMoment_monomial]
  simp only [Nat.zero_add]

/-- **A factor `X^Δ` of the budget is a shift of the moment**:
`budgetMoment κ d n (X^Δ S) = budgetMoment κ (Δ + d) n S`. -/
theorem budgetMoment_X_pow_mul (κ : ℝ) (d n Δ : ℕ) (S : Polynomial ℝ) :
    budgetMoment κ d n (Polynomial.X ^ Δ * S) = budgetMoment κ (Δ + d) n S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, budgetMoment_add, budgetMoment_add, hp, hq]
  | monomial m a =>
    rw [Polynomial.X_pow_mul_monomial, budgetMoment_monomial, budgetMoment_monomial,
      Nat.add_assoc]

/-- At the order `0` the moment is the sum of the coefficients of the budget. -/
theorem budgetMoment_order_zero (κ : ℝ) (d : ℕ) (S : Polynomial ℝ) :
    budgetMoment κ d 0 S = S.eval 1 := by
  unfold budgetMoment
  rw [Polynomial.eval_eq_sum_range]
  exact sum_congr rfl fun k _ ↦ by rw [prod_range_zero, one_pow]

/-- **The moment is monotone in the budget**: for `κ ≥ 0`, if `S` is at most `T` coefficient by
coefficient, then `budgetMoment κ d n S ≤ budgetMoment κ d n T`. -/
theorem budgetMoment_le_budgetMoment {κ : ℝ} (hκ : 0 ≤ κ) (d n : ℕ) {S T : Polynomial ℝ}
    (h : ∀ k, S.coeff k ≤ T.coeff k) : budgetMoment κ d n S ≤ budgetMoment κ d n T := by
  rw [budgetMoment_eq_sum_range κ d n (Nat.lt_succ_of_le (le_max_left S.natDegree T.natDegree)),
    budgetMoment_eq_sum_range κ d n (Nat.lt_succ_of_le (le_max_right S.natDegree T.natDegree))]
  exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h k)
    (prod_nonneg fun t _ ↦ div_nonneg (Nat.cast_nonneg _) hκ)

/-- **The moment is of exponential type up to an order.** For `κ ≥ 0`, a budget `S` with
nonnegative coefficients and degree at most `D`, and `n ≤ N`,
`budgetMoment κ d n S ≤ S.eval 1 · ((D + d + 2 (N - 1)) / κ) ^ n`. -/
theorem budgetMoment_le_eval_one_mul_pow {κ : ℝ} (hκ : 0 ≤ κ) {S : Polynomial ℝ}
    (hS : ∀ k, 0 ≤ S.coeff k) {D : ℕ} (hD : S.natDegree ≤ D) (d : ℕ) {n N : ℕ} (hn : n ≤ N) :
    budgetMoment κ d n S ≤ S.eval 1 * (((D + d + 2 * (N - 1) : ℕ) : ℝ) / κ) ^ n := by
  unfold budgetMoment
  rw [Polynomial.eval_eq_sum_range, sum_mul]
  refine sum_le_sum fun k hk ↦ ?_
  rw [one_pow, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (hS k)
  have hk' : k ≤ D := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hD
  calc ∏ t ∈ range n, ((k + d + 2 * t : ℕ) : ℝ) / κ
      ≤ ∏ _t ∈ range n, ((D + d + 2 * (N - 1) : ℕ) : ℝ) / κ :=
        prod_le_prod₀ (fun t _ ↦ div_nonneg (Nat.cast_nonneg _) hκ) fun t ht ↦
          div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (by have := mem_range.mp ht; omega)) hκ
    _ = (((D + d + 2 * (N - 1) : ℕ) : ℝ) / κ) ^ n := by rw [prod_const, card_range]

/-- **The derivatives along `arctan` of a factor times a function with a budget.** Let
`κ ≥ 0`, let `u` be a trigonometric sum of degree at most `d` with the bound `B`, and let `g`
have the budget `S`. On every set the `n`-th derivative of
`r ↦ u (arctan (r / κ)) · g (arctan (r / κ))` is at most `B · budgetMoment κ d n S` in absolute
value: the piece `k` of `g` times `u` has the degree `k + d`. -/
theorem HasFrequencyBudget.iteratedDerivBoundOn_mul_comp_arctan_div {κ : ℝ} (hκ : 0 ≤ κ)
    {u : ℝ → ℝ} (hu : IsTrigSumLE u d B) (hg : HasFrequencyBudget g S) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ u (Real.arctan (r / κ)) * g (Real.arctan (r / κ))) s
      (fun n ↦ B * budgetMoment κ d n S) := by
  obtain ⟨G, hG, hGk⟩ := hg
  have hpiece : ∀ k ∈ range (S.natDegree + 1),
      IsTrigSumLE (fun x ↦ u x * G k x) (k + d) (B * S.coeff k) := fun k _ ↦
    (hu.mul (hGk k)).mono (le_of_eq (Nat.add_comm d k)) le_rfl
  have hb := iteratedDerivBoundOn_sum_comp_arctan_div hκ hpiece s
  have hfun : (fun r ↦ ∑ k ∈ range (S.natDegree + 1),
      u (Real.arctan (r / κ)) * G k (Real.arctan (r / κ))) =
      fun r ↦ u (Real.arctan (r / κ)) * g (Real.arctan (r / κ)) :=
    funext fun r ↦ by rw [hG, mul_sum]
  have hbound : ∀ n, ∑ k ∈ range (S.natDegree + 1),
      B * S.coeff k * ∏ j ∈ range n, ((k + d + 2 * j : ℕ) : ℝ) / κ =
      B * budgetMoment κ d n S := fun n ↦ by
    unfold budgetMoment
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  exact (hb.congr hfun).mono fun n ↦ le_of_eq (hbound n)

/-- **The derivatives of `g (arctan (r / κ))` from a budget of `g`.** For `κ ≥ 0` and `g` with
the budget `S`, on every set the `n`-th derivative of `r ↦ g (arctan (r / κ))` is at most
`budgetMoment κ 0 n S = ∑_k S_k ∏_{t<n} (k + 2t) / κ` in absolute value. -/
theorem HasFrequencyBudget.iteratedDerivBoundOn_comp_arctan_div {κ : ℝ} (hκ : 0 ≤ κ)
    (hg : HasFrequencyBudget g S) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ g (Real.arctan (r / κ))) s
      (fun n ↦ budgetMoment κ 0 n S) := by
  have h1 : IsTrigSumLE (fun _ : ℝ ↦ (1 : ℝ)) 0 1 :=
    (isTrigSumLE_const 1 0).mono le_rfl (le_of_eq abs_one)
  have h := hg.iteratedDerivBoundOn_mul_comp_arctan_div hκ h1 s
  exact (h.congr (funext fun r ↦ one_mul _)).mono fun n ↦ le_of_eq (one_mul _)

/-- **The derivatives of `cos β · g (β)`, `β = arctan (r / κ)`, from a budget of `g`.** For
`κ ≥ 0` and `g` with the budget `S`, on every set the `n`-th derivative of
`r ↦ cos (arctan (r / κ)) · g (arctan (r / κ))` is at most
`budgetMoment κ 1 n S = ∑_k S_k ∏_{t<n} (k + 1 + 2t) / κ` in absolute value. -/
theorem HasFrequencyBudget.iteratedDerivBoundOn_cos_mul_comp_arctan_div {κ : ℝ} (hκ : 0 ≤ κ)
    (hg : HasFrequencyBudget g S) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ Real.cos (Real.arctan (r / κ)) * g (Real.arctan (r / κ))) s
      (fun n ↦ budgetMoment κ 1 n S) := by
  have hcos : ∀ x : ℝ, Real.cos x = Real.cos ((1 : ℕ) * x) := fun x ↦ by
    rw [Nat.cast_one, one_mul]
  have h1 : IsTrigSumLE Real.cos 1 1 := (isTrigSumLE_cos 1).congr hcos
  have h := hg.iteratedDerivBoundOn_mul_comp_arctan_div hκ h1 s
  exact h.mono fun n ↦ le_of_eq (one_mul _)

/-- For `g` with a budget and every real `κ`, the function `r ↦ g (arctan (r / κ))` is smooth
on the line. -/
theorem HasFrequencyBudget.contDiff_comp_arctan_div (h : HasFrequencyBudget g S) (κ : ℝ) :
    ContDiff ℝ ∞ fun r ↦ g (Real.arctan (r / κ)) :=
  h.contDiff.comp (contDiff_arctan_div κ)

/-- For `g` with a budget and every real `κ`, the function
`r ↦ cos (arctan (r / κ)) · g (arctan (r / κ))` is smooth on the line. -/
theorem HasFrequencyBudget.contDiff_cos_mul_comp_arctan_div (h : HasFrequencyBudget g S)
    (κ : ℝ) :
    ContDiff ℝ ∞ fun r ↦ Real.cos (Real.arctan (r / κ)) * g (Real.arctan (r / κ)) :=
  (Real.contDiff_cos.comp (contDiff_arctan_div κ)).mul (h.contDiff_comp_arctan_div κ)

/-! ### Budgets of rows of functions -/

/-- Products of real polynomials with nonnegative coefficients are monotone, coefficient by
coefficient: if `p ≤ p'` and `q ≤ q'` coefficientwise and the coefficients of `p` and `q` are
nonnegative, then `p q ≤ p' q'` coefficientwise. -/
theorem coeff_mul_le_coeff_mul_of_nonneg {p p' q q' : Polynomial ℝ}
    (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k) (hpp : ∀ k, p.coeff k ≤ p'.coeff k)
    (hqq : ∀ k, q.coeff k ≤ q'.coeff k) (k : ℕ) : (p * q).coeff k ≤ (p' * q').coeff k := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  exact sum_le_sum fun x _ ↦
    mul_le_mul (hpp x.1) (hqq x.2) (hq x.2) ((hp x.1).trans (hpp x.1))

/-- The sum over the slots `q < n + m - 1` of the convolution of two rows of `n` and `m`
entries is the sum over all pairs: every pair `(i, j)` has its slot `i + j` in the range. -/
theorem sum_sum_sum_ite_add_eq {M : Type*} [AddCommMonoid M] (n m : ℕ) (F : ℕ → ℕ → M) :
    ∑ q ∈ range (n + m - 1), ∑ i ∈ range n, ∑ j ∈ range m, (if i + j = q then F i j else 0) =
      ∑ i ∈ range n, ∑ j ∈ range m, F i j := by
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_ite_eq, ite_eq_left]
  rw [mem_range] at hi hj ⊢
  omega

/-- The sum over the slots `q < n + d` of a row of `n` entries moved up by `d` slots is the sum
of the row. -/
theorem sum_range_add_ite_le_eq {M : Type*} [AddCommMonoid M] (n d : ℕ) (F : ℕ → M) :
    ∑ q ∈ range (n + d), (if d ≤ q then F (q - d) else 0) = ∑ q ∈ range n, F q := by
  rw [Nat.add_comm, sum_range_add, sum_eq_zero fun q hq ↦ by
    rw [ite_eq_right (not_le.mpr (mem_range.mp hq))], zero_add]
  exact sum_congr rfl fun q _ ↦ by
    rw [ite_eq_left (Nat.le_add_right d q), Nat.add_sub_cancel_left]

/-- A function that is `f` if `c` holds and zero otherwise has the budget `S` if `c` holds and
the budget `0` otherwise. -/
theorem hasFrequencyBudget_ite {c : Prop} [Decidable c] (h : c → HasFrequencyBudget f S) :
    HasFrequencyBudget (fun x ↦ if c then f x else 0) (if c then S else 0) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact h hc
  · simp only [hc, ↓reduceIte]
    exact hasFrequencyBudget_zero

/-- **A budget of a row of functions.** The row `φ` has the entries `fun x ↦ φ x q`, `q < n`.
It has the budget `S` if every entry has a budget `A q` and the budgets of the entries add up
to at most `S`, coefficient by coefficient. -/
def HasRowBudget (n : ℕ) (φ : ℝ → ℕ → ℝ) (S : Polynomial ℝ) : Prop :=
  ∃ A : ℕ → Polynomial ℝ, (∀ q < n, HasFrequencyBudget (fun x ↦ φ x q) (A q)) ∧
    ∀ k, (∑ q ∈ range n, A q).coeff k ≤ S.coeff k

variable {n : ℕ} {φ ψ : ℝ → ℕ → ℝ}

/-- A budget of a row can be replaced by a polynomial that is at least as large, coefficient by
coefficient. -/
theorem HasRowBudget.mono (h : HasRowBudget n φ S) (hST : ∀ k, S.coeff k ≤ T.coeff k) :
    HasRowBudget n φ T := by
  obtain ⟨A, hA, hS⟩ := h
  exact ⟨A, hA, fun k ↦ (hS k).trans (hST k)⟩

/-- A row that agrees with a row with a budget on the slots `q < n` has the same budget. -/
theorem HasRowBudget.congr (h : HasRowBudget n φ S) (hψ : ∀ q < n, ∀ x, ψ x q = φ x q) :
    HasRowBudget n ψ S := by
  obtain ⟨A, hA, hS⟩ := h
  exact ⟨A, fun q hq ↦ (hA q hq).congr (hψ q hq), hS⟩

/-- The coefficients of a budget of a row are nonnegative. -/
theorem HasRowBudget.coeff_nonneg (h : HasRowBudget n φ S) (k : ℕ) : 0 ≤ S.coeff k := by
  obtain ⟨A, hA, hS⟩ := h
  exact ((HasFrequencyBudget.sum fun q hq ↦ hA q (mem_range.mp hq)).coeff_nonneg k).trans (hS k)

/-- **More slots.** A row with a budget on `m` slots whose slots from `m` to `n` vanish has the
same budget on `n ≥ m` slots. -/
theorem HasRowBudget.of_le {m : ℕ} (h : HasRowBudget m φ S) (hmn : m ≤ n)
    (h0 : ∀ q, m ≤ q → q < n → ∀ x, φ x q = 0) : HasRowBudget n φ S := by
  obtain ⟨A, hA, hS⟩ := h
  have h1 : ∑ q ∈ range m, (if q < m then A q else 0) =
      ∑ q ∈ range n, (if q < m then A q else 0) :=
    sum_subset (range_subset_range.2 hmn) fun q _ hq ↦
      ite_eq_right fun hqm ↦ hq (mem_range.mpr hqm)
  have h2 : ∑ q ∈ range m, (if q < m then A q else 0) = ∑ q ∈ range m, A q :=
    sum_congr rfl fun q hq ↦ ite_eq_left (mem_range.mp hq)
  have hentry : ∀ q < n, HasFrequencyBudget (fun x ↦ φ x q) (if q < m then A q else 0) :=
    fun q hq ↦ by
      by_cases hqm : q < m
      · simp only [hqm, ↓reduceIte]
        exact hA q hqm
      · simp only [hqm, ↓reduceIte]
        exact hasFrequencyBudget_zero.congr (h0 q (not_lt.mp hqm) hq)
  have hsum : ∀ k, (∑ q ∈ range n, (if q < m then A q else 0)).coeff k ≤ S.coeff k :=
    fun k ↦ by
      rw [← h1, h2]
      exact hS k
  exact ⟨fun q ↦ if q < m then A q else 0, hentry, hsum⟩

/-- The entrywise sum of two rows of `n` slots with budgets has the sum of the budgets. -/
theorem HasRowBudget.add (hφ : HasRowBudget n φ S) (hψ : HasRowBudget n ψ T) :
    HasRowBudget n (fun x q ↦ φ x q + ψ x q) (S + T) := by
  obtain ⟨A, hA, hS⟩ := hφ
  obtain ⟨C, hC, hT⟩ := hψ
  have hsum : ∀ k, (∑ q ∈ range n, (A q + C q)).coeff k ≤ (S + T).coeff k := fun k ↦ by
    rw [sum_add_distrib, Polynomial.coeff_add, Polynomial.coeff_add]
    exact add_le_add (hS k) (hT k)
  exact ⟨fun q ↦ A q + C q, fun q hq ↦ (hA q hq).add (hC q hq), hsum⟩

/-- **A row times a function with a budget.** If `z` has the budget `Z` and the row `φ` has the
budget `S`, the row of the entries `z x · φ x q` has the budget `Z S`. -/
theorem HasRowBudget.mul_left {z : ℝ → ℝ} {Z : Polynomial ℝ} (hz : HasFrequencyBudget z Z)
    (hφ : HasRowBudget n φ S) : HasRowBudget n (fun x q ↦ z x * φ x q) (Z * S) := by
  obtain ⟨A, hA, hS⟩ := hφ
  have hsum : ∀ k, (∑ q ∈ range n, Z * A q).coeff k ≤ (Z * S).coeff k := fun k ↦ by
    rw [← mul_sum]
    exact coeff_mul_le_coeff_mul_of_nonneg hz.coeff_nonneg
      (fun j ↦ (HasFrequencyBudget.sum fun q hq ↦ hA q (mem_range.mp hq)).coeff_nonneg j)
      (fun _ ↦ le_rfl) hS k
  exact ⟨fun q ↦ Z * A q, fun q hq ↦ hz.mul (hA q hq), hsum⟩

/-- **The convolution of two rows.** If the rows `φ` of `n` slots and `ψ` of `m` slots have the
budgets `S` and `T`, the row of the `n + m - 1` entries
`∑_{i<n} ∑_{j<m} [i + j = q] φ x i · ψ x j` has the budget `S T`. -/
theorem HasRowBudget.convolution {m : ℕ} (hφ : HasRowBudget n φ S) (hψ : HasRowBudget m ψ T) :
    HasRowBudget (n + m - 1)
      (fun x q ↦ ∑ i ∈ range n, ∑ j ∈ range m, if i + j = q then φ x i * ψ x j else 0)
      (S * T) := by
  obtain ⟨A, hA, hS⟩ := hφ
  obtain ⟨C, hC, hT⟩ := hψ
  have hentry : ∀ q < n + m - 1, HasFrequencyBudget
      (fun x ↦ ∑ i ∈ range n, ∑ j ∈ range m, if i + j = q then φ x i * ψ x j else 0)
      (∑ i ∈ range n, ∑ j ∈ range m, if i + j = q then A i * C j else 0) := fun q _ ↦
    HasFrequencyBudget.sum fun i hi ↦ HasFrequencyBudget.sum fun j hj ↦
      hasFrequencyBudget_ite fun _ ↦ (hA i (mem_range.mp hi)).mul (hC j (mem_range.mp hj))
  have hall : ∑ q ∈ range (n + m - 1), ∑ i ∈ range n, ∑ j ∈ range m,
      (if i + j = q then A i * C j else 0) = (∑ i ∈ range n, A i) * ∑ j ∈ range m, C j := by
    rw [sum_sum_sum_ite_add_eq n m fun i j ↦ A i * C j, sum_mul_sum]
  have hsum : ∀ k, (∑ q ∈ range (n + m - 1), ∑ i ∈ range n, ∑ j ∈ range m,
      (if i + j = q then A i * C j else 0)).coeff k ≤ (S * T).coeff k := fun k ↦ by
    rw [hall]
    exact coeff_mul_le_coeff_mul_of_nonneg
      (fun j ↦ (HasFrequencyBudget.sum fun q hq ↦ hA q (mem_range.mp hq)).coeff_nonneg j)
      (fun j ↦ (HasFrequencyBudget.sum fun q hq ↦ hC q (mem_range.mp hq)).coeff_nonneg j)
      hS hT k
  exact ⟨fun q ↦ ∑ i ∈ range n, ∑ j ∈ range m, if i + j = q then A i * C j else 0, hentry,
    hsum⟩

/-- **A row moved up by `d` slots** has the budget of the row: the row of the `n + d` entries
`φ x (q - d)` for `q ≥ d` and `0` for `q < d`. -/
theorem HasRowBudget.shift (hφ : HasRowBudget n φ S) (d : ℕ) :
    HasRowBudget (n + d) (fun x q ↦ if d ≤ q then φ x (q - d) else 0) S := by
  obtain ⟨A, hA, hS⟩ := hφ
  have hentry : ∀ q < n + d, HasFrequencyBudget (fun x ↦ if d ≤ q then φ x (q - d) else 0)
      (if d ≤ q then A (q - d) else 0) := fun q hq ↦
    hasFrequencyBudget_ite fun hdq ↦ hA (q - d) (by omega)
  have hsum : ∀ k, (∑ q ∈ range (n + d), (if d ≤ q then A (q - d) else 0)).coeff k ≤
      S.coeff k := fun k ↦ by
    rw [sum_range_add_ite_le_eq n d A]
    exact hS k
  exact ⟨fun q ↦ if d ≤ q then A (q - d) else 0, hentry, hsum⟩

/-- **The series of a row with a budget.** If the row `φ` of `n` slots has the budget `S` and
the weights `w q`, `q < n`, are at most `1` in absolute value, then
`x ↦ ∑_{q<n} φ x q · w q` has the budget `S`. With `w q = cos (m_q θ)` or `sin (m_q θ)` this is
the budget of a table at every `θ`. -/
theorem HasRowBudget.hasFrequencyBudget_sum_mul (hφ : HasRowBudget n φ S) {w : ℕ → ℝ}
    (hw : ∀ q < n, |w q| ≤ 1) : HasFrequencyBudget (fun x ↦ ∑ q ∈ range n, φ x q * w q) S := by
  obtain ⟨A, hA, hS⟩ := hφ
  have hsum : HasFrequencyBudget (fun x ↦ ∑ q ∈ range n, φ x q * w q)
      (∑ q ∈ range n, Polynomial.C |w q| * A q) :=
    HasFrequencyBudget.sum fun q hq ↦
      ((hA q (mem_range.mp hq)).const_mul (w q)).congr fun x ↦ mul_comm _ _
  refine hsum.mono fun k ↦ le_trans ?_ (hS k)
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine sum_le_sum fun q hq ↦ ?_
  rw [Polynomial.coeff_C_mul]
  exact mul_le_of_le_one_left ((hA q (mem_range.mp hq)).coeff_nonneg k)
    (hw q (mem_range.mp hq))

/-! ### The sparse sums of PDEAtlas -/

/-- **One integer frequency.** For every integer `m` the function `a cos (m x) + b sin (m x)`
is a trigonometric sum of degree `|m|` with the bound `|a| + |b|`. -/
theorem isTrigSumLE_term_int (a b : ℝ) (m : ℤ) :
    IsTrigSumLE (fun x ↦ a * Real.cos (m * x) + b * Real.sin (m * x)) m.natAbs (|a| + |b|) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, m = k ∨ m = -k := ⟨m.natAbs, Int.natAbs_eq m⟩
  · have hfun : ∀ x : ℝ, a * Real.cos (((k : ℤ) : ℝ) * x) + b * Real.sin (((k : ℤ) : ℝ) * x) =
        a * Real.cos (k * x) + b * Real.sin (k * x) := fun x ↦ by rw [Int.cast_natCast]
    exact (isTrigSumLE_term a b (le_of_eq (Int.natAbs_natCast k).symm)).congr hfun
  · have hfun : ∀ x : ℝ, a * Real.cos (((-(k : ℤ) : ℤ) : ℝ) * x) +
        b * Real.sin (((-(k : ℤ) : ℤ) : ℝ) * x) =
        a * Real.cos (k * x) + -b * Real.sin (k * x) := fun x ↦ by
      rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, Real.sin_neg]
      ring
    have hdeg : k ≤ (-(k : ℤ)).natAbs := le_of_eq (by rw [Int.natAbs_neg, Int.natAbs_natCast])
    exact ((isTrigSumLE_term a (-b) hdeg).mono le_rfl (le_of_eq (by rw [abs_neg]))).congr hfun

/-- The value of a term `c cos (f θ)` or `c sin (f θ)` of PDEAtlas, with a rational coefficient
and an integer frequency, is a trigonometric sum of degree `|f|` with the bound `|c|`. -/
theorem isTrigSumLE_trigTerm_eval (t : TrigTerm) :
    IsTrigSumLE t.eval t.freq.natAbs |(t.coeff : ℝ)| := by
  rcases t with ⟨c, m, b⟩
  cases b
  · have hfun : ∀ x : ℝ, TrigTerm.eval ⟨c, m, false⟩ x =
        (c : ℝ) * Real.cos (m * x) + 0 * Real.sin (m * x) := fun x ↦ by simp [TrigTerm.eval]
    have hb : |(c : ℝ)| + |(0 : ℝ)| ≤ |(c : ℝ)| := by simp
    exact ((isTrigSumLE_term_int (c : ℝ) 0 m).mono le_rfl hb).congr hfun
  · have hfun : ∀ x : ℝ, TrigTerm.eval ⟨c, m, true⟩ x =
        0 * Real.cos (m * x) + (c : ℝ) * Real.sin (m * x) := fun x ↦ by simp [TrigTerm.eval]
    have hb : |(0 : ℝ)| + |(c : ℝ)| ≤ |(c : ℝ)| := by simp
    exact ((isTrigSumLE_term_int 0 (c : ℝ) m).mono le_rfl hb).congr hfun

/-- **A sparse sum of PDEAtlas is a trigonometric sum** of its degree `trigTermsDegree l` with
its coefficient norm `trigTermsNorm l` as the bound, for every list of terms. -/
theorem isTrigSumLE_trigTermsEval (l : List TrigTerm) :
    IsTrigSumLE (trigTermsEval l) (trigTermsDegree l) (trigTermsNorm l) := by
  induction l with
  | nil =>
    exact ((isTrigSumLE_zero (trigTermsDegree [])).mono le_rfl
      (by exact_mod_cast trigTermsNorm_nonneg [])).congr fun x ↦ trigTermsEval_nil x
  | cons t l ih =>
    have h1 : t.freq.natAbs ≤ trigTermsDegree (t :: l) :=
      natAbs_freq_le_trigTermsDegree List.mem_cons_self
    have h2 : trigTermsDegree l ≤ trigTermsDegree (t :: l) :=
      trigTermsDegree_le fun u hu ↦ natAbs_freq_le_trigTermsDegree (List.mem_cons_of_mem _ hu)
    have hb : |(t.coeff : ℝ)| + (trigTermsNorm l : ℝ) = (trigTermsNorm (t :: l) : ℝ) := by
      rw [trigTermsNorm_cons, Rat.cast_add, Rat.cast_abs]
    exact ((((isTrigSumLE_trigTerm_eval t).mono h1 le_rfl).add (ih.mono h2 le_rfl)).mono le_rfl
      (le_of_eq hb)).congr fun x ↦ trigTermsEval_cons t l x

/-- The bound of PDEAtlas for a sparse sum with rational coefficients and a positive rational
scale, `iteratedDerivBoundOn_trigTermsEval_arctan`, is the case of one piece of
`IsTrigSumLE.iteratedDerivBoundOn_comp_arctan_div`. The type is that of PDEAtlas's theorem. -/
example : type_of% @iteratedDerivBoundOn_trigTermsEval_arctan := fun ha l s ↦
  (isTrigSumLE_trigTermsEval l).iteratedDerivBoundOn_comp_arctan_div
    (Rat.cast_nonneg.mpr ha.le) s

end PDE.Analysis
