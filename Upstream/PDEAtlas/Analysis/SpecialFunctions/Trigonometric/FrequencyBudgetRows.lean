/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.RowExprBudget

/-!
# Budgets of rows: finite sums, products with a fixed row, pairings, and band lists

## Motivation

A table in two angles is a finite sum of functions of `β` times fixed rows in `θ`, and a
pairing of two tables is a double sum of products of their entries with bounded weights. Which
frequency budgets do such rows and such pairings have, in terms of the budgets of their parts,
and when is a budget with real masses at the exponents `b Δ` at most a band list?

## The idea

A row budget (`HasRowBudget`, `FrequencyBudget.lean`) is a family of budgets of the entries
whose sum is at most the budget of the row, coefficient by coefficient. Finite sums of rows add
the families. The row `g x · r q` of a function with the budget `U` and a fixed row `r` has the
entry budgets `|r q| U`, which add up to `(∑_q |r q|) U`. An entry of a row has the budget of
the row, because the budgets of the other entries have nonnegative coefficients. A series
`∑_q φ x q · z q x` against functions of a common budget `Z` has the entry budgets `A q · Z`,
which add up to `(∑_q A q) Z`, at most `S Z`. With `z q` a series of a second row this is the
pairing of two rows through a matrix of weights.

`bandPoly Δ L` is the sum of the monomials `L_b X^(b Δ)`. So two polynomials with masses at
the exponents `b Δ` compare coefficient by coefficient as soon as the masses compare band by
band, with no condition on the signs and for every `Δ`.

## Main results

* `hasRowBudget_zero`, `HasRowBudget.sum` (scope: all finite families of rows with budgets).
* `HasFrequencyBudget.hasRowBudget_mul_const` (all functions with a budget, all real rows):
  the row `g x · r q` has the budget `(∑_{q<n} |r q|) U`.
* `HasRowBudget.hasFrequencyBudget_apply` (all rows with a budget): an entry has the budget of
  the row.
* `HasRowBudget.hasFrequencyBudget_sum_mul_fun` (all rows with a budget, all functions of a
  common budget with nonnegative coefficients): the series `∑_q φ x q · z q x` has the budget
  `S Z`.
* `HasRowBudget.hasFrequencyBudget_sum_mul_mul`,
  `HasRowBudget.hasFrequencyBudget_sum_sum_mul_mul` (all pairs of rows with budgets, all
  weights of absolute value at most `1`): the pairings `∑_q φ x q · ψ x q · w q` and
  `∑_q ∑_p φ x q · ψ x p · w q p` have the budget `S T`.
* `bandPoly_eq_sum_range`, `bandPoly_eq_sum`, `coeff_sum_monomial_le_coeff_bandPoly`,
  `coeff_bandPoly_le_coeff_bandPoly`, `HasFrequencyBudget.mono_bandPoly`,
  `HasRowBudget.mono_bandPoly` (all lists of rational numbers, all band widths).

## Relations

`HasFrequencyBudget`, `HasRowBudget`, `HasRowBudget.add`, `HasFrequencyBudget.sum`, `mul`,
`const_mul`, `mono`, `coeff_mul_le_coeff_mul_of_nonneg`,
`HasRowBudget.hasFrequencyBudget_sum_mul` (`FrequencyBudget.lean`): the series with constant
weights of absolute value at most `1` is the case of `hasFrequencyBudget_sum_mul_fun` with
constant functions. `bandPoly` (`RowExprBudget.lean`). The first users are the budgets of the
residual tables of the stored odd fields and the radial function of a pairing of two tables in
the paper-exact formalization of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/OddBall/`).

## What stays open

The comparison of two band lists is stated with `List.getD` for every index; a test that a
kernel evaluates on two given lists is not written.
-/

@[expose] public section

namespace PDE.Analysis

open Finset

variable {g : ℝ → ℝ} {S T : Polynomial ℝ} {n : ℕ} {φ ψ : ℝ → ℕ → ℝ}

/-! ### Finite sums of rows -/

/-- The zero row has the budget `0`, on every number of slots. -/
theorem hasRowBudget_zero (n : ℕ) : HasRowBudget n (fun _ _ ↦ 0) 0 :=
  ⟨fun _ ↦ 0, fun _ _ ↦ hasFrequencyBudget_zero, fun k ↦ by simp⟩

/-- A finite sum of rows of `n` slots with budgets has the sum of the budgets. -/
theorem HasRowBudget.sum {ι : Type*} {t : Finset ι} {Φ : ι → ℝ → ℕ → ℝ} {U : ι → Polynomial ℝ}
    (h : ∀ i ∈ t, HasRowBudget n (Φ i) (U i)) :
    HasRowBudget n (fun x q ↦ ∑ i ∈ t, Φ i x q) (∑ i ∈ t, U i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasRowBudget_zero n
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-! ### A function with a budget times a fixed row -/

/-- **A function with a budget times a fixed row.** If `g` has the budget `U` and `r` is a row
of real numbers, the row of the entries `g x · r q`, `q < n`, has the budget
`(∑_{q<n} |r q|) U`. -/
theorem HasFrequencyBudget.hasRowBudget_mul_const {U : Polynomial ℝ}
    (hg : HasFrequencyBudget g U) (n : ℕ) (r : ℕ → ℝ) :
    HasRowBudget n (fun x q ↦ g x * r q) (Polynomial.C (∑ q ∈ range n, |r q|) * U) := by
  have hentry : ∀ q < n, HasFrequencyBudget (fun x ↦ g x * r q) (Polynomial.C |r q| * U) :=
    fun q _ ↦ (hg.const_mul (r q)).congr fun x ↦ mul_comm _ _
  have hpoly : ∑ q ∈ range n, Polynomial.C |r q| * U =
      Polynomial.C (∑ q ∈ range n, |r q|) * U := by
    rw [map_sum, sum_mul]
  exact ⟨fun q ↦ Polynomial.C |r q| * U, hentry, fun k ↦ le_of_eq (by rw [hpoly])⟩

/-! ### Entries, series with function weights, pairings -/

/-- Every entry of a row with the budget `S` has the budget `S`: the budgets of the other
entries have nonnegative coefficients. -/
theorem HasRowBudget.hasFrequencyBudget_apply (h : HasRowBudget n φ S) {q : ℕ} (hq : q < n) :
    HasFrequencyBudget (fun x ↦ φ x q) S := by
  obtain ⟨A, hA, hS⟩ := h
  refine (hA q hq).mono fun k ↦ le_trans ?_ (hS k)
  rw [Polynomial.finsetSum_coeff]
  exact single_le_sum (f := fun j ↦ (A j).coeff k)
    (fun j hj ↦ (hA j (mem_range.mp hj)).coeff_nonneg k) (mem_range.mpr hq)

/-- **The series of a row against functions of a common budget.** If the row `φ` of `n` slots
has the budget `S` and the functions `z q`, `q < n`, have the budget `Z`, whose coefficients
are nonnegative, then `x ↦ ∑_{q<n} φ x q · z q x` has the budget `S Z`. Without the condition
on `Z` the statement fails for `n = 0`. -/
theorem HasRowBudget.hasFrequencyBudget_sum_mul_fun (hφ : HasRowBudget n φ S) {z : ℕ → ℝ → ℝ}
    {Z : Polynomial ℝ} (hz : ∀ q < n, HasFrequencyBudget (z q) Z) (hZ : ∀ k, 0 ≤ Z.coeff k) :
    HasFrequencyBudget (fun x ↦ ∑ q ∈ range n, φ x q * z q x) (S * Z) := by
  obtain ⟨A, hA, hS⟩ := hφ
  have hsum : HasFrequencyBudget (fun x ↦ ∑ q ∈ range n, φ x q * z q x)
      (∑ q ∈ range n, A q * Z) :=
    HasFrequencyBudget.sum fun q hq ↦ (hA q (mem_range.mp hq)).mul (hz q (mem_range.mp hq))
  refine hsum.mono fun k ↦ ?_
  rw [← sum_mul]
  exact coeff_mul_le_coeff_mul_of_nonneg
    (fun j ↦ (HasFrequencyBudget.sum fun q hq ↦ hA q (mem_range.mp hq)).coeff_nonneg j) hZ hS
    (fun _ ↦ le_rfl) k

/-- **The pairing of two rows slot by slot.** If the rows `φ` and `ψ` of `n` slots have the
budgets `S` and `T` and the weights `w q`, `q < n`, are at most `1` in absolute value, then
`x ↦ ∑_{q<n} φ x q · ψ x q · w q` has the budget `S T`. -/
theorem HasRowBudget.hasFrequencyBudget_sum_mul_mul (hφ : HasRowBudget n φ S)
    (hψ : HasRowBudget n ψ T) {w : ℕ → ℝ} (hw : ∀ q < n, |w q| ≤ 1) :
    HasFrequencyBudget (fun x ↦ ∑ q ∈ range n, φ x q * ψ x q * w q) (S * T) := by
  have hz : ∀ q < n, HasFrequencyBudget (fun x ↦ ψ x q * w q) T := fun q hq ↦ by
    have h1 : HasFrequencyBudget (fun x ↦ ψ x q * w q) (Polynomial.C |w q| * T) :=
      ((hψ.hasFrequencyBudget_apply hq).const_mul (w q)).congr fun x ↦ mul_comm _ _
    refine h1.mono fun k ↦ ?_
    rw [Polynomial.coeff_C_mul]
    exact mul_le_of_le_one_left (hψ.coeff_nonneg k) (hw q hq)
  have hfun : ∀ x, ∑ q ∈ range n, φ x q * ψ x q * w q =
      ∑ q ∈ range n, φ x q * (ψ x q * w q) := fun x ↦
    sum_congr rfl fun q _ ↦ mul_assoc _ _ _
  exact (hφ.hasFrequencyBudget_sum_mul_fun hz hψ.coeff_nonneg).congr hfun

/-- **The pairing of two rows through a matrix of weights.** If the row `φ` of `n` slots has
the budget `S`, the row `ψ` of `m` slots has the budget `T`, and the weights `w q p`, `q < n`,
`p < m`, are at most `1` in absolute value, then `x ↦ ∑_{q<n} ∑_{p<m} φ x q · ψ x p · w q p`
has the budget `S T`. -/
theorem HasRowBudget.hasFrequencyBudget_sum_sum_mul_mul {m : ℕ} (hφ : HasRowBudget n φ S)
    (hψ : HasRowBudget m ψ T) {w : ℕ → ℕ → ℝ} (hw : ∀ q < n, ∀ p < m, |w q p| ≤ 1) :
    HasFrequencyBudget (fun x ↦ ∑ q ∈ range n, ∑ p ∈ range m, φ x q * ψ x p * w q p)
      (S * T) := by
  have hz : ∀ q < n, HasFrequencyBudget (fun x ↦ ∑ p ∈ range m, ψ x p * w q p) T :=
    fun q hq ↦ hψ.hasFrequencyBudget_sum_mul (hw q hq)
  have hfun : ∀ x, ∑ q ∈ range n, ∑ p ∈ range m, φ x q * ψ x p * w q p =
      ∑ q ∈ range n, φ x q * ∑ p ∈ range m, ψ x p * w q p := fun x ↦
    sum_congr rfl fun q _ ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun p _ ↦ mul_assoc _ _ _
  exact (hφ.hasFrequencyBudget_sum_mul_fun hz hψ.coeff_nonneg).congr hfun

/-! ### Band lists as sums of monomials -/

/-- **A band list as a sum of monomials.** `bandPoly Δ L` is the sum of the monomials
`L_b X^(b Δ)` over every range `b < N` that holds the indices of the list; `L.getD b 0` is the
entry `b` of the list, and `0` past its end. -/
theorem bandPoly_eq_sum_range (Δ : ℕ) {L : List ℚ} {N : ℕ} (hN : L.length ≤ N) :
    bandPoly Δ L = ∑ b ∈ range N, Polynomial.monomial (b * Δ) ((L.getD b 0 : ℚ) : ℝ) := by
  induction L generalizing N with
  | nil =>
    simp only [bandPoly, List.getD_nil, Rat.cast_zero, Polynomial.monomial_zero_right,
      sum_const_zero]
  | cons a L ih =>
    cases N with
    | zero =>
      rw [List.length_cons] at hN
      omega
    | succ N =>
      have hL : L.length ≤ N := by
        rw [List.length_cons] at hN
        omega
      rw [bandPoly, ih hL, sum_range_succ', mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.zero_mul,
        Polynomial.monomial_zero_left, Polynomial.X_pow_mul_monomial, add_mul, one_mul]
      exact add_comm _ _

/-- `bandPoly Δ L` is the sum of the monomials `L_b X^(b Δ)` over the indices `b` of the
list. -/
theorem bandPoly_eq_sum (Δ : ℕ) (L : List ℚ) :
    bandPoly Δ L =
      ∑ b ∈ range L.length, Polynomial.monomial (b * Δ) ((L.getD b 0 : ℚ) : ℝ) :=
  bandPoly_eq_sum_range Δ le_rfl

/-- **Real masses below a band list.** If the real masses `s b`, `b < N`, are at most the
entries of the band list `L`, whose indices are below `N`, then the polynomial with the mass
`s b` at the exponent `b Δ` is at most `bandPoly Δ L`, coefficient by coefficient. -/
theorem coeff_sum_monomial_le_coeff_bandPoly (Δ : ℕ) {L : List ℚ} {N : ℕ} (hN : L.length ≤ N)
    {s : ℕ → ℝ} (h : ∀ b < N, s b ≤ ((L.getD b 0 : ℚ) : ℝ)) (k : ℕ) :
    (∑ b ∈ range N, Polynomial.monomial (b * Δ) (s b)).coeff k ≤ (bandPoly Δ L).coeff k := by
  rw [bandPoly_eq_sum_range Δ hN, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine sum_le_sum fun b hb ↦ ?_
  rw [Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
  split_ifs
  · exact h b (mem_range.mp hb)
  · exact le_rfl

/-- **Band lists compare entry by entry.** If every entry of the band list `L` is at most the
entry of `M` at the same index, an entry past the end of a list being `0`, then
`bandPoly Δ L` is at most `bandPoly Δ M`, coefficient by coefficient. The two lists may have
different lengths. -/
theorem coeff_bandPoly_le_coeff_bandPoly (Δ : ℕ) {L M : List ℚ}
    (h : ∀ b, L.getD b 0 ≤ M.getD b 0) (k : ℕ) :
    (bandPoly Δ L).coeff k ≤ (bandPoly Δ M).coeff k := by
  rw [bandPoly_eq_sum_range Δ (le_max_left L.length M.length)]
  exact coeff_sum_monomial_le_coeff_bandPoly Δ (le_max_right L.length M.length)
    (s := fun b ↦ ((L.getD b 0 : ℚ) : ℝ)) (fun b _ ↦ Rat.cast_le.mpr (h b)) k

/-- A function with the budget of a band list has the budget of every band list that is at
least as large, entry by entry. -/
theorem HasFrequencyBudget.mono_bandPoly {Δ : ℕ} {L M : List ℚ}
    (hg : HasFrequencyBudget g (bandPoly Δ L)) (h : ∀ b, L.getD b 0 ≤ M.getD b 0) :
    HasFrequencyBudget g (bandPoly Δ M) :=
  hg.mono (coeff_bandPoly_le_coeff_bandPoly Δ h)

/-- A row with the budget of a band list has the budget of every band list that is at least
as large, entry by entry. -/
theorem HasRowBudget.mono_bandPoly {Δ : ℕ} {L M : List ℚ}
    (hφ : HasRowBudget n φ (bandPoly Δ L)) (h : ∀ b, L.getD b 0 ≤ M.getD b 0) :
    HasRowBudget n φ (bandPoly Δ M) :=
  hφ.mono (coeff_bandPoly_le_coeff_bandPoly Δ h)

end PDE.Analysis
