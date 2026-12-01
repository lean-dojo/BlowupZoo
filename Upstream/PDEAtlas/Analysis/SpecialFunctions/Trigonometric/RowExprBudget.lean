/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.FrequencyBudget
public import Upstream.SymLean.Numerics.RowExpr

/-!
# The frequency budget of a row expression, and band lists for the numbers

## Motivation

A row of a certificate is a row expression (`CAS.Numerics.RowExpr`): sums, multiples by scalars,
convolutions and shifts of rows of leaves. When the entries of the leaves and the scalars are
trigonometric sums in `β = arctan (r / κ)`, a radial quadrature rule needs a bound of a
derivative of high order in `r` of a series of the entries of the expression. Which frequency
budget does the row of an expression have, in terms of budgets of its leaves and scalars, and
how does a kernel compute the moment of that budget?

## The idea

The budget of a row (`HasRowBudget`, `FrequencyBudget.lean`) goes through the four operations
of an expression: budgets add under sums and multiply under multiples and convolutions, and a
shift keeps the budget. So the budget of an expression is the recursion of `RowExpr.size` with
polynomials in place of real numbers (`RowExpr.budget`, in any commutative semiring), and the
statement is one induction on the expression. At the exponent zero only, the budget is the
size: the value at `1` of the budget is `RowExpr.size` of the values at `1`.

For the numbers a budget is given by a list of rational masses, one for each band of width
`Δ` of exponents: `bandPoly Δ [a₀, a₁, …] = a₀ + a₁ X^Δ + a₂ X^{2Δ} + …`. Sums and
convolutions of lists are sums and products of these polynomials, so the same recursion on
lists (`RowExpr.bandBudget`) gives the budget of the expression. The moment of a band list is
a rational number by a recursion on the list (`bandMoment`), because a factor `X^Δ` shifts the
moment (`budgetMoment_X_pow_mul`).

## Main results

* `bandPoly`, `bandAdd`, `bandMul`, `bandSingle`, `bandPoly_bandAdd`, `bandPoly_bandMul`,
  `bandPoly_bandSingle` (scope: all lists of rational numbers, all band widths).
* `arctanRate`, `bandMoment`, `budgetMoment_bandPoly` (all lists, all rational scales, all
  shifts and orders): `budgetMoment σ d n (bandPoly Δ L)` is the rational number
  `bandMoment σ n Δ d L`.
* `RowExpr.budget`, `RowExpr.map_budget`, `RowExpr.size_eq_budget`, `RowExpr.eval_budget`,
  `RowExpr.eval_one_budget`, `RowExpr.size_eq_eval_one_budget_C` (all expressions, all
  commutative semirings): the budget, its naturality, and `RowExpr.size` as the budget
  without frequencies.
* `RowExpr.hasRowBudget_coeff` (all expressions, all leaves and scalars with budgets): the row
  of the entries of an expression has the budget `RowExpr.budget S Z e`.
* `RowExpr.bandBudget`, `RowExpr.bandPoly_bandBudget` (all expressions, all band lists).
* `RowExpr.iteratedDerivBoundOn_cos_mul_sum_coeff_mul` (all expressions with leaves and
  scalars with band budgets, all weights of absolute value at most `1`, all rational scales
  `σ ≥ 0`, all sets): the `m`-th derivative in `r` of `cos β` times a series of the entries
  of the expression at `β = arctan (r / σ)` is at most
  `bandMoment σ m Δ 1 (RowExpr.bandBudget SL ZL e)`.

## Relations

`HasRowBudget`, `HasRowBudget.add`, `mul_left`, `convolution`, `shift`, `of_le`,
`hasFrequencyBudget_sum_mul`, `budgetMoment`, `budgetMoment_add`, `budgetMoment_C`,
`budgetMoment_X_pow_mul`, `HasFrequencyBudget.iteratedDerivBoundOn_cos_mul_comp_arctan_div`
(`FrequencyBudget.lean`); `CAS.Numerics.RowExpr`, `RowExpr.coeff`, `RowExpr.len`,
`RowExpr.size`, `RowExpr.coeff_eq_zero` (`Upstream/SymLean/Numerics/RowExpr.lean`).
`RowExpr.budget`, `RowExpr.map_budget` and `RowExpr.size_eq_budget` use SymLean only and
belong next to `RowExpr.size`; they are declared in its namespace. The first user is the
radial rule of the odd residual columns of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) in
BlowupZoo (`NavierStokes/Nonuniqueness/Exact/OddBall/`).

## What stays open

The budgets of the leaves are hypotheses here. A band list for a leaf with stored
coefficients is built with `bandSingle` and `bandAdd` from the masses of its entries; that
statement belongs to the user. The band lists have rational entries; a version with natural
numerators over a common denominator is not written.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

/-! ### Band lists -/

/-- The budget of a list of band masses for the band width `Δ`:
`bandPoly Δ [a₀, a₁, a₂, …] = a₀ + a₁ X^Δ + a₂ X^{2Δ} + …`. The entry `b` of the list is the
mass at the exponent `b Δ`. -/
def bandPoly (Δ : ℕ) : List ℚ → Polynomial ℝ
  | [] => 0
  | a :: L => Polynomial.C (a : ℝ) + Polynomial.X ^ Δ * bandPoly Δ L

/-- The entrywise sum of two band lists. The longer list gives the length. -/
def bandAdd : List ℚ → List ℚ → List ℚ
  | [], M => M
  | a :: L, [] => a :: L
  | a :: L, b :: M => (a + b) :: bandAdd L M

/-- The convolution of two band lists: the entry `b` is the sum of `L i · M j` over
`i + j = b`. -/
def bandMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: L, M => bandAdd (M.map fun b ↦ a * b) (0 :: bandMul L M)

/-- The band list with the one mass `a` in the band `b`. -/
def bandSingle : ℕ → ℚ → List ℚ
  | 0, a => [a]
  | b + 1, a => 0 :: bandSingle b a

/-- The budget of the entrywise sum of two band lists is the sum of the budgets. -/
theorem bandPoly_bandAdd (Δ : ℕ) (L M : List ℚ) :
    bandPoly Δ (bandAdd L M) = bandPoly Δ L + bandPoly Δ M := by
  induction L generalizing M with
  | nil => simp only [bandAdd, bandPoly, zero_add]
  | cons a L ih =>
    cases M with
    | nil => simp only [bandAdd, bandPoly, add_zero]
    | cons b M =>
      simp only [bandAdd, bandPoly, ih, Rat.cast_add, Polynomial.C_add]
      ring

/-- The budget of a band list with all entries multiplied by `a` is `a` times the budget. -/
theorem bandPoly_map_mul (Δ : ℕ) (a : ℚ) (M : List ℚ) :
    bandPoly Δ (M.map fun b ↦ a * b) = Polynomial.C (a : ℝ) * bandPoly Δ M := by
  induction M with
  | nil => simp only [List.map_nil, bandPoly, mul_zero]
  | cons b M ih =>
    simp only [List.map_cons, bandPoly, ih, Rat.cast_mul, Polynomial.C_mul]
    ring

/-- The budget of the convolution of two band lists is the product of the budgets: the
exponents `i Δ` and `j Δ` add to `(i + j) Δ`. -/
theorem bandPoly_bandMul (Δ : ℕ) (L M : List ℚ) :
    bandPoly Δ (bandMul L M) = bandPoly Δ L * bandPoly Δ M := by
  induction L with
  | nil => simp only [bandMul, bandPoly, zero_mul]
  | cons a L ih =>
    simp only [bandMul, bandPoly_bandAdd, bandPoly_map_mul, bandPoly, ih, Rat.cast_zero,
      Polynomial.C_0]
    ring

/-- The budget of the band list `bandSingle b a` is `a X^{b Δ}`. -/
theorem bandPoly_bandSingle (Δ b : ℕ) (a : ℚ) :
    bandPoly Δ (bandSingle b a) = Polynomial.monomial (b * Δ) (a : ℝ) := by
  induction b with
  | zero =>
    simp only [bandSingle, bandPoly, mul_zero, add_zero, Nat.zero_mul,
      Polynomial.monomial_zero_left]
  | succ b ih =>
    simp only [bandSingle, bandPoly, ih, Rat.cast_zero, Polynomial.C_0, zero_add,
      Polynomial.X_pow_mul_monomial, add_mul, one_mul]

/-! ### The moment of a band list -/

/-- The rate of the exponent `e` at the order `n` for the scale `σ`, as a rational number:
`∏_{t<n} (e + 2t) / σ`. -/
def arctanRate (σ : ℚ) (e : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => arctanRate σ e n * ((e + 2 * n : ℕ) : ℚ) / σ

/-- The rational rate `arctanRate σ e n` is the real product `∏_{t<n} (e + 2t) / σ`. -/
theorem cast_arctanRate (σ : ℚ) (e n : ℕ) :
    ((arctanRate σ e n : ℚ) : ℝ) = ∏ t ∈ range n, ((e + 2 * t : ℕ) : ℝ) / (σ : ℝ) := by
  induction n with
  | zero => simp only [arctanRate, Rat.cast_one, prod_range_zero]
  | succ n ih =>
    simp only [arctanRate, prod_range_succ, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, ih]
    ring

/-- The moment of order `n` of a band list for the band width `Δ`, with the shift `d` and the
scale `σ`, as a rational number: the entry `b` has the mass `L b` and the rate of the exponent
`b Δ + d`. -/
def bandMoment (σ : ℚ) (n Δ : ℕ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | d, a :: L => a * arctanRate σ d n + bandMoment σ n Δ (Δ + d) L

/-- **The moment of the budget of a band list is the rational number `bandMoment`**, for every
list, every rational scale, every shift and every order:
`budgetMoment σ d n (bandPoly Δ L) = bandMoment σ n Δ d L`. -/
theorem budgetMoment_bandPoly (σ : ℚ) (d n Δ : ℕ) (L : List ℚ) :
    budgetMoment (σ : ℝ) d n (bandPoly Δ L) = ((bandMoment σ n Δ d L : ℚ) : ℝ) := by
  induction L generalizing d with
  | nil => rw [bandPoly, bandMoment, budgetMoment_zero, Rat.cast_zero]
  | cons a L ih =>
    rw [bandPoly, bandMoment, budgetMoment_add, budgetMoment_C, budgetMoment_X_pow_mul, ih,
      Rat.cast_add, Rat.cast_mul, cast_arctanRate]

end PDE.Analysis

namespace CAS.Numerics.RowExpr

open PDE.Analysis Finset

variable {ι κ : Type}

/-! ### The budget of an expression -/

/-- The budget of the row of an expression from budgets `S i` of the leaves and `Z k` of the
scalars: the recursion of `RowExpr.size` in any commutative semiring. Budgets add under sums
and multiply under multiples and products; a shift keeps the budget. -/
def budget {R : Type*} [CommSemiring R] (S : ι → R) (Z : κ → R) : RowExpr ι κ → R
  | leaf i => S i
  | add a b => budget S Z a + budget S Z b
  | smul k a => Z k * budget S Z a
  | mul a b => budget S Z a * budget S Z b
  | shift _ a => budget S Z a

/-- **The budget is natural in the semiring**: a homomorphism `f` of commutative semirings maps
the budget of an expression to the budget at the images of the budgets of the leaves and of
the scalars. -/
theorem map_budget {R R' : Type*} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (S : ι → R) (Z : κ → R) (e : RowExpr ι κ) :
    f (budget S Z e) = budget (fun i ↦ f (S i)) (fun k ↦ f (Z k)) e := by
  induction e with
  | leaf i => simp only [budget]
  | add a b iha ihb => simp only [budget, _root_.map_add, iha, ihb]
  | smul k a ih => simp only [budget, _root_.map_mul, ih]
  | mul a b iha ihb => simp only [budget, _root_.map_mul, iha, ihb]
  | shift d a ih => simp only [budget, ih]

/-- **The size of an expression is its budget over the real numbers**: `RowExpr.size` is
`RowExpr.budget` in the semiring `ℝ`, the budget without frequencies. -/
theorem size_eq_budget (S : ι → ℝ) (Z : κ → ℝ) (e : RowExpr ι κ) :
    size S Z e = budget S Z e := by
  induction e with
  | leaf i => simp only [size, budget]
  | add a b iha ihb => simp only [size, budget, iha, ihb]
  | smul k a ih => simp only [size, budget, ih]
  | mul a b iha ihb => simp only [size, budget, iha, ihb]
  | shift d a ih => simp only [size, budget, ih]

/-- The value at `x` of the budget of an expression with polynomial budgets is the budget of
the values at `x`, over every commutative semiring. -/
theorem eval_budget {R : Type*} [CommSemiring R] (x : R) (S : ι → Polynomial R)
    (Z : κ → Polynomial R) (e : RowExpr ι κ) :
    (budget S Z e).eval x = budget (fun i ↦ (S i).eval x) (fun k ↦ (Z k).eval x) e :=
  map_budget (Polynomial.evalRingHom x) S Z e

/-- **The sum of the coefficients of the budget of an expression is the size at the sums of the
coefficients of the budgets**: for real polynomial budgets, the value at `1` of
`RowExpr.budget S Z e` is `RowExpr.size` at the values at `1` of the budgets `S i` of the
leaves and `Z k` of the scalars. -/
theorem eval_one_budget (S : ι → Polynomial ℝ) (Z : κ → Polynomial ℝ) (e : RowExpr ι κ) :
    (budget S Z e).eval 1 = size (fun i ↦ (S i).eval 1) (fun k ↦ (Z k).eval 1) e := by
  rw [size_eq_budget]
  exact eval_budget 1 S Z e

/-- **The size as the budget at the exponent zero**: for real bounds `S i` and `Z k`,
`RowExpr.size S Z e` is the value at `1` of the budget of the expression at the constant
polynomials `S i` and `Z k`. -/
theorem size_eq_eval_one_budget_C (S : ι → ℝ) (Z : κ → ℝ) (e : RowExpr ι κ) :
    size S Z e =
      (budget (fun i ↦ Polynomial.C (S i)) (fun k ↦ Polynomial.C (Z k)) e).eval 1 := by
  rw [eval_one_budget]
  simp only [Polynomial.eval_C]

/-- **The budget of the row of an expression.** Let every leaf `i` be a row of `n i` functions
with the budget `S i` and every scalar `k` a function with the budget `Z k`. Then the row of
the entries of the expression, as functions of the variable, has the budget
`RowExpr.budget S Z e` on its `RowExpr.len n e` slots. -/
theorem hasRowBudget_coeff {n : ι → ℕ} {c : ι → ℝ → ℕ → ℝ} {z : κ → ℝ → ℝ}
    {S : ι → Polynomial ℝ} {Z : κ → Polynomial ℝ} (hc : ∀ i, HasRowBudget (n i) (c i) (S i))
    (hz : ∀ k, HasFrequencyBudget (z k) (Z k)) (e : RowExpr ι κ) :
    HasRowBudget (len n e) (fun x ↦ coeff n (fun i ↦ c i x) (fun k ↦ z k x) e)
      (budget S Z e) := by
  induction e with
  | leaf i =>
    simp only [len, budget]
    exact (hc i).congr fun q hq x ↦ by
      simp only [coeff]
      rw [ite_eq_left hq]
  | add a b iha ihb =>
    simp only [len, budget]
    have ha := iha.of_le (le_max_left (len n a) (len n b)) fun q hq _ x ↦
      coeff_eq_zero n (fun i ↦ c i x) (fun k ↦ z k x) a hq
    have hb := ihb.of_le (le_max_right (len n a) (len n b)) fun q hq _ x ↦
      coeff_eq_zero n (fun i ↦ c i x) (fun k ↦ z k x) b hq
    exact (ha.add hb).congr fun q _ x ↦ by simp only [coeff]
  | smul k a ih =>
    simp only [len, budget]
    exact (ih.mul_left (hz k)).congr fun q _ x ↦ by simp only [coeff]
  | mul a b iha ihb =>
    simp only [len, budget]
    exact (iha.convolution ihb).congr fun q _ x ↦ by simp only [coeff]
  | shift d a ih =>
    simp only [len, budget]
    exact (ih.shift d).congr fun q _ x ↦ by simp only [coeff]

/-! ### Band lists of an expression -/

/-- The band list of the budget of an expression from band lists `S i` of the leaves and `Z k`
of the scalars: the recursion of `RowExpr.budget` with the sum and the convolution of band
lists. -/
def bandBudget (S : ι → List ℚ) (Z : κ → List ℚ) : RowExpr ι κ → List ℚ
  | leaf i => S i
  | add a b => bandAdd (bandBudget S Z a) (bandBudget S Z b)
  | smul k a => bandMul (Z k) (bandBudget S Z a)
  | mul a b => bandMul (bandBudget S Z a) (bandBudget S Z b)
  | shift _ a => bandBudget S Z a

/-- **The band list of an expression gives its budget**: `bandPoly Δ` of `bandBudget S Z e` is
the budget of the expression at the budgets `bandPoly Δ (S i)` and `bandPoly Δ (Z k)`. -/
theorem bandPoly_bandBudget (Δ : ℕ) (S : ι → List ℚ) (Z : κ → List ℚ) (e : RowExpr ι κ) :
    bandPoly Δ (bandBudget S Z e) =
      budget (fun i ↦ bandPoly Δ (S i)) (fun k ↦ bandPoly Δ (Z k)) e := by
  induction e with
  | leaf i => simp only [bandBudget, budget]
  | add a b iha ihb => simp only [bandBudget, budget, bandPoly_bandAdd, iha, ihb]
  | smul k a ih => simp only [bandBudget, budget, bandPoly_bandMul, ih]
  | mul a b iha ihb => simp only [bandBudget, budget, bandPoly_bandMul, iha, ihb]
  | shift d a ih => simp only [bandBudget, budget, ih]

/-- **The derivatives along `arctan` of a series of the row of an expression, in rational
numbers.** Let the leaves and the scalars have the budgets of the band lists `SL i` and `ZL k`
for the band width `Δ`, let the weights `w q` be at most `1` in absolute value on the slots of
the expression, and let `σ ≥ 0` be rational. On every set the `m`-th derivative in `r` of
`cos β · ∑_q coeff_q (β) w q`, `β = arctan (r / σ)`, is at most the rational number
`bandMoment σ m Δ 1 (bandBudget SL ZL e)` in absolute value. -/
theorem iteratedDerivBoundOn_cos_mul_sum_coeff_mul {n : ι → ℕ} {c : ι → ℝ → ℕ → ℝ}
    {z : κ → ℝ → ℝ} {Δ : ℕ} {SL : ι → List ℚ} {ZL : κ → List ℚ}
    (hc : ∀ i, HasRowBudget (n i) (c i) (bandPoly Δ (SL i)))
    (hz : ∀ k, HasFrequencyBudget (z k) (bandPoly Δ (ZL k))) (e : RowExpr ι κ) {w : ℕ → ℝ}
    (hw : ∀ q < len n e, |w q| ≤ 1) {σ : ℚ} (hσ : 0 ≤ σ) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ Real.cos (Real.arctan (r / σ)) *
        ∑ q ∈ range (len n e), coeff n (fun i ↦ c i (Real.arctan (r / σ)))
          (fun k ↦ z k (Real.arctan (r / σ))) e q * w q) s
      (fun m ↦ ((bandMoment σ m Δ 1 (bandBudget SL ZL e) : ℚ) : ℝ)) := by
  have hrow : HasRowBudget (len n e) (fun x ↦ coeff n (fun i ↦ c i x) (fun k ↦ z k x) e)
      (bandPoly Δ (bandBudget SL ZL e)) := by
    rw [bandPoly_bandBudget]
    exact hasRowBudget_coeff hc hz e
  have hb := (hrow.hasFrequencyBudget_sum_mul hw).iteratedDerivBoundOn_cos_mul_comp_arctan_div
    (Rat.cast_nonneg.mpr hσ) s
  exact hb.mono fun m ↦ le_of_eq (budgetMoment_bandPoly σ 1 m Δ (bandBudget SL ZL e))

end CAS.Numerics.RowExpr
