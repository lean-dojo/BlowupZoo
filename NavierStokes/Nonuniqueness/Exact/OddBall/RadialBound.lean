/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.RadialFunction
public import NavierStokes.Nonuniqueness.Exact.Forcing.SeparatedLeibniz
public import NavierStokes.Nonuniqueness.Exact.Forcing.ShiftBudget
public import NavierStokes.Nonuniqueness.Ball.QGram.QFrameDerivs
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.BudgetWeightedSum

/-!
# Derivative bounds of the radial function of two fields "table plus modes", from budgets

## Motivation

The rule of the ball for the pairings of the raw residual columns of (4.78) of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 43) has a remainder given by bounds of the derivatives of orders
`64` and `1` of the radial function `tableModeRadialFun` on `[0, 32]`. The tables have the
degree `2007` in `β`, and one rate for all their coefficients gives a bound that no number of
panels can pay. Which bound follows if a proof knows only how much the coefficients of each
table add up to at each frequency?

## The idea

The radial function has four parts (`tableModeRadialFun_eq`).

The pairing of the two table parts is, for each frame component, the integral over `θ` of
`22² cos² β · pa_i (β, θ) pb_i (β, θ) sin θ` with `β = arctan (r / 22)`. At every `θ` the
product of the two tables has the product of their frequency budgets, so its derivative of
order `n` in `r` is at most `22²` times the moment `budgetMoment 22 2 n (Sa_i Sb_i)`; the
derivative passes under the integral because the integrand is a finite separated sum, and
`∫₀^π sin θ dθ = 2`.

The pairing of a table part with a mode part is a finite sum of products of `r` times a radial
factor of `Q ψ`, which has a bound of exponential type, and the integral of the table against
the angular factor of the term times `sin θ`, which has the bound
`22 · budgetMoment 22 1 n S_i · √2 ‖A‖` with the norm of the angular factor in
`L²(sin θ dθ)`. Leibniz's rule gives a binomial sum. Up to the order `64` the products of the
moment are powers of `(k + 127) / 22`, the binomial sum is the power of the sum of the two
rates, and the weights of the terms of one radial mode of `Q` add up to the row budget times
the amplitude of `ψ`. The result is `∑_k S_k ∑_m q_m (1/32 + ρ₀ + (k + 127)/22 + μ_m) ^ n`,
a weighted sum of the budget whose weight at each exponent is a single sum over the radial
modes of `Q`.

The pairing of the two mode parts is the radial integrand of the Gram matrix of the fields
`Q ψ`, whose bound is known.

## Main results

The scope of all statements: every expansion `Q`, every finite family of Bessel modes, all
tables with a frequency budget at every angle, all weights.

* `tableTableBound`, `modeTableWeight`, `modeTableMoment`, `modeTableBound`, `modeModeBound`:
  the three parts as functions of the budgets and of the order.
* `iteratedDerivBoundOn_tableMoment`, `iteratedDerivBoundOn_tableTablePairing` (all orders,
  all sets): the integral of a table against a weight, and the pairing of two table parts.
* `iteratedDerivBoundOn_tableModePairing` (all orders, on `[0, 32]`) and
  `abs_iteratedDeriv_tableModePairing_le` (orders `n ≤ 64`): the pairing of a table part with a
  mode part, as binomial sums and as `modeTableBound`.
* `abs_iteratedDeriv_tableModeRadialFun_le`, `abs_deriv_tableModeRadialFun_le` (orders
  `n ≤ 64`, all `x ∈ [0, 32]`): the bound of the radial function by the three parts.
* `tableTableBound_le_tableTableBound`, `modeTableMoment_le_modeTableMoment`,
  `modeTableBound_le_modeTableBound`, `modeModeBound_le_modeModeBound`: the parts are monotone
  in the budgets, in the amplitudes and, for the last one, in the row budgets and in the bound
  of the rates.
* `budgetMoment_bandPoly_mul`, `modeTableMoment_bandPoly`, `modeTableWeight_le_of_nat`: the
  parts for band lists, and the weight of a band from a natural-number check.
* `sum_choose_mul_pow_mul_budgetMoment_le` (all budgets with nonnegative coefficients, all
  rates `ρ ≥ 0`, orders `n ≤ N + 1`): the binomial sum of a power with the moments of a budget.
* `hasFrequencyBudget_eval_zero`, `gramAmplitude_zero`: the budget `0` of the zero tables and
  the amplitude `0` of the weights `0`, for a field without a table or without modes.

## Relations

Uses `HasFrequencyBudget.iteratedDerivBoundOn_mul_comp_arctan_div`,
`iteratedDerivBoundOn_cos_mul_comp_arctan_div`, `HasFrequencyBudget.mul`, `budgetMoment`,
`budgetMoment_le_budgetMoment`, `coeff_mul_le_coeff_mul_of_nonneg` (`FrequencyBudget.lean`),
`bandPoly`, `bandMul`, `bandMoment`, `budgetMoment_bandPoly` (`RowExprBudget.lean`),
`budgetWeightedSum` with its rules (`BudgetWeightedSum.lean`),
`TrigPoly2.abs_iteratedDeriv_integral_mul_eval_comp_mul_le` (`SeparatedIntegral.lean`), all
staged; `Expansion.iteratedDerivBoundOn_mul_gramRadialTerm`
(`Exact/Forcing/CrossRadialBounds.lean`), `Expansion.iteratedDerivBoundOn_gramRadialFunction`,
`Expansion.gramTermWeight`, `Expansion.sum_gramTermWeight_le` (`Exact/Forcing/GramRemainder.lean`),
`Forcing.sum_choose_mul_mul_le_pow`, `Forcing.prod_arctanRate_le_pow`
(`Exact/Forcing/SeparatedLeibniz.lean`), `Forcing.tableShift_le_of_nat`
(`Exact/Forcing/ShiftBudget.lean`), level 8's `sum_mul_weight_le`,
`abs_integral_mul_mul_sin_le`, `integral_sq_mul_sin_le_two`, `IteratedDerivBoundOn.finsetSum`.
`modeModeBound` is the bound of `Expansion.iteratedDerivBoundOn_gramRadialFunction`; the sums
of `Forcing.GramBudgets` are its sums at the orders `1` and `64`. The models with one rate for
all coefficients are `November.inverseRadialBound_le_of_budgets`
(`Exact/InverseResidual/BallRadialBudget.lean`) and
`Forcing.abs_iteratedDeriv_crossRadialFun_le` (`Exact/Forcing/CrossRadialSums.lean`).

## What stays open

The numbers. The budgets of the tables at every angle are hypotheses; they follow from row
budgets by `HasRowBudget.hasFrequencyBudget_sum_mul`. The bound of the part "modes times
table" is for the orders `n ≤ 64`; `iteratedDerivBoundOn_tableModePairing` holds at all orders
with binomial sums in the place of powers. `sum_choose_mul_pow_mul_budgetMoment_le` is about
real numbers and is a candidate for PDEAtlas, with the two lemmas of `SeparatedLeibniz.lean`
that it uses.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open PDE.Analysis PDE.Fluid.Stokes.Ball PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Ball (compensationSlot BasisParameters combinationFrame
  basisRadialRate basisRadialRate_nonneg basisRadialAmplitude basisRadialAmplitude_nonneg
  angularNormSq gramAmplitude gramAmplitude_nonneg abs_integral_mul_mul_sin_le
  integral_sq_mul_sin_le_two sum_mul_weight_le)
open NavierStokes.Nonuniqueness.Exact.Forcing (sum_choose_mul_mul_le_pow prod_arctanRate_le_pow
  tableShiftNat tableBudget tableShift_le_of_nat)
open scoped ContDiff

namespace NavierStokes.Nonuniqueness.Exact.OddBall

variable {M L : ℕ} (Q : Expansion M L) {ι : Type*} [Fintype ι] {Dβ Dθ Eβ Eθ : ℕ}

/-! ### Two integrals against `sin θ` -/

/-- `∫₀^π |sin θ| dθ = 2`. -/
theorem integral_abs_sin : ∫ θ in (0 : ℝ)..π, |sin θ| = 2 := by
  have h : ∫ θ in (0 : ℝ)..π, |sin θ| = ∫ θ in (0 : ℝ)..π, sin θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le pi_pos.le] at hθ
      exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  rw [h, integral_sin, cos_zero, cos_pi]
  norm_num

/-- **The integral of `|g sin θ|` over `[0, π]` is at most `√2` times the norm of `g` in
`L²(sin θ dθ)`**, for every continuous `g`: the inequality of Cauchy and Schwarz with the
constant function `1`, whose squared norm is `2`. -/
theorem integral_abs_mul_sin_le {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..π, |g θ * sin θ| ≤ √(∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ) * √2 := by
  have h1 : ∫ θ in (0 : ℝ)..π, |g θ * sin θ| = ∫ θ in (0 : ℝ)..π, |g θ| * 1 * sin θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le pi_pos.le] at hθ
      rw [abs_mul, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2), mul_one]
  have h2 := abs_integral_mul_mul_sin_le (f := fun θ ↦ |g θ|) (g := fun _ : ℝ ↦ (1 : ℝ)) hg.abs
    continuous_const
  have h3 : ∫ θ in (0 : ℝ)..π, |g θ| ^ 2 * sin θ = ∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [sq_abs]
  have h4 : ∫ θ in (0 : ℝ)..π, (1 : ℝ) ^ 2 * sin θ ≤ 2 :=
    integral_sq_mul_sin_le_two (Θ := fun _ : ℝ ↦ (1 : ℝ)) continuous_const
      fun _ ↦ le_of_eq abs_one
  rw [h3] at h2
  rw [h1]
  exact (le_abs_self _).trans (h2.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _)))

/-! ### A function with a budget along `β = arctan (r / 22)` -/

/-- **The derivatives of `22 cos β · g (β)`, `β = arctan (r / 22)`, from a budget of `g`**: at
most `22 · budgetMoment 22 1 n S`, at every order and on every set. -/
theorem iteratedDerivBoundOn_mul_cos_mul_comp_arctan {g : ℝ → ℝ} {S : Polynomial ℝ}
    (hg : HasFrequencyBudget g S) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ 22 * cos (arctan (r / 22)) * g (arctan (r / 22))) s
      fun n ↦ 22 * budgetMoment 22 1 n S :=
  (((hg.iteratedDerivBoundOn_cos_mul_comp_arctan_div (κ := 22) (by norm_num) s).const_mul
    22).congr (funext fun r ↦ (mul_assoc _ _ _).symm)).mono fun n ↦ le_of_eq (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 22)])

/-- **The derivatives of `22² cos² β · g (β)`, `β = arctan (r / 22)`, from a budget of `g`**:
at most `22² · budgetMoment 22 2 n S`, at every order and on every set. The factor `cos² β` is
a trigonometric sum of degree `2` with the bound `1`. -/
theorem iteratedDerivBoundOn_sq_mul_cos_sq_mul_comp_arctan {g : ℝ → ℝ} {S : Polynomial ℝ}
    (hg : HasFrequencyBudget g S) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ 22 ^ 2 * cos (arctan (r / 22)) ^ 2 * g (arctan (r / 22))) s
      fun n ↦ 22 ^ 2 * budgetMoment 22 2 n S :=
  (((hg.iteratedDerivBoundOn_mul_comp_arctan_div (κ := 22) (by norm_num) isTrigSumLE_cos_sq
    s).const_mul (22 ^ 2)).congr (funext fun r ↦ (mul_assoc _ _ _).symm)).mono fun n ↦
      le_of_eq (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 22 ^ 2), one_mul])

/-! ### The integral of a table against a weight, and the pairing of two table parts -/

/-- **The derivatives of the integral of a table along `β = arctan (r / 22)` against a
weight.** Let the table `P` have the frequency budget `S` at every angle, let `χ` be continuous
and `∫₀^π |χ| ≤ W`. Then at every order `n` and on every set the derivative of
`tableMoment P χ` is at most `22 · budgetMoment 22 1 n S · W` in absolute value. -/
theorem iteratedDerivBoundOn_tableMoment {P : TrigPoly2 Dβ Dθ ℝ} {S : Polynomial ℝ}
    (hS : ∀ θ, HasFrequencyBudget (fun β ↦ P.eval β θ) S) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {W : ℝ} (hW : ∫ θ in (0 : ℝ)..π, |χ θ| ≤ W) (s : Set ℝ) :
    IteratedDerivBoundOn (tableMoment P χ) s fun n ↦ 22 * budgetMoment 22 1 n S * W := by
  intro n x _
  have hB : ∀ θ ∈ Icc (0 : ℝ) π,
      |iteratedDeriv n (fun r ↦ 22 * cos (arctan (r / 22)) * P.eval (arctan (r / 22)) θ) x| ≤
        22 * budgetMoment 22 1 n S := fun θ _ ↦
    iteratedDerivBoundOn_mul_cos_mul_comp_arctan (hS θ) Set.univ n x (Set.mem_univ x)
  have h := P.abs_iteratedDeriv_integral_mul_eval_comp_mul_le contDiff_mul_cos_arctan
    (contDiff_arctan_div 22) hχ pi_pos.le hB
  have hB0 : 0 ≤ 22 * budgetMoment 22 1 n S :=
    (abs_nonneg _).trans (hB 0 ⟨le_rfl, pi_pos.le⟩)
  exact h.trans (mul_le_mul_of_nonneg_left hW hB0)

/-- **The part "table times table"** of the bound of the derivative of order `n` of the radial
function: `2 · 22² ∑_i budgetMoment 22 2 n (Sa_i Sb_i)`, with the products of the budgets of
the tables of the two fields in the three frame components. The factor `2` is
`∫₀^π sin θ dθ`. -/
def tableTableBound (Sa Sb : Fin 3 → Polynomial ℝ) (n : ℕ) : ℝ :=
  2 * 22 ^ 2 * ∑ i, budgetMoment 22 2 n (Sa i * Sb i)

/-- **The derivatives of the pairing of two table parts.** Let the tables `pa i`, `pb i` have
the frequency budgets `Sa i`, `Sb i` at every angle. Then at every order `n` and on every set
the derivative of `tableTablePairing pa pb` is at most `tableTableBound Sa Sb n` in absolute
value. At every angle the product of the two tables has the product of the budgets. -/
theorem iteratedDerivBoundOn_tableTablePairing {pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ}
    {pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ} {Sa Sb : Fin 3 → Polynomial ℝ}
    (hSa : ∀ i θ, HasFrequencyBudget (fun β ↦ (pa i).eval β θ) (Sa i))
    (hSb : ∀ i θ, HasFrequencyBudget (fun β ↦ (pb i).eval β θ) (Sb i)) (s : Set ℝ) :
    IteratedDerivBoundOn (tableTablePairing pa pb) s (tableTableBound Sa Sb) := by
  have hterm : ∀ i : Fin 3, IteratedDerivBoundOn (fun r ↦ ∫ θ in (0 : ℝ)..π,
      22 ^ 2 * cos (arctan (r / 22)) ^ 2 * ((pa i).mul (pb i)).eval (arctan (r / 22)) θ *
        sin θ) s fun n ↦ 22 ^ 2 * budgetMoment 22 2 n (Sa i * Sb i) * 2 := fun i n x _ ↦ by
    have hB : ∀ θ ∈ Icc (0 : ℝ) π, |iteratedDeriv n (fun r ↦ 22 ^ 2 *
        cos (arctan (r / 22)) ^ 2 * ((pa i).mul (pb i)).eval (arctan (r / 22)) θ) x| ≤
        22 ^ 2 * budgetMoment 22 2 n (Sa i * Sb i) := fun θ _ ↦
      iteratedDerivBoundOn_sq_mul_cos_sq_mul_comp_arctan
        (((hSa i θ).mul (hSb i θ)).congr fun β ↦ TrigPoly2.eval_mul (pa i) (pb i) β θ)
        Set.univ n x (Set.mem_univ x)
    have h := ((pa i).mul (pb i)).abs_iteratedDeriv_integral_mul_eval_comp_mul_le
      contDiff_sq_mul_cos_sq_arctan (contDiff_arctan_div 22) continuous_sin pi_pos.le hB
    rw [integral_abs_sin] at h
    exact h
  have hsmooth : ∀ i : Fin 3, ContDiff ℝ ∞ fun r ↦ ∫ θ in (0 : ℝ)..π,
      22 ^ 2 * cos (arctan (r / 22)) ^ 2 * ((pa i).mul (pb i)).eval (arctan (r / 22)) θ *
        sin θ := fun i ↦
    ((pa i).mul (pb i)).contDiff_integral_mul_eval_comp_mul contDiff_sq_mul_cos_sq_arctan
      (contDiff_arctan_div 22) continuous_sin 0 π
  have hsum := NavierStokes.Nonuniqueness.Ball.IteratedDerivBoundOn.finsetSum
    (t := Finset.univ)
    (f := fun (i : Fin 3) r ↦ ∫ θ in (0 : ℝ)..π, 22 ^ 2 * cos (arctan (r / 22)) ^ 2 *
      ((pa i).mul (pb i)).eval (arctan (r / 22)) θ * sin θ)
    (fun i _ ↦ hsmooth i) fun i _ ↦ hterm i
  refine (hsum.congr (funext fun r ↦ (tableTablePairing_eq_sum pa pb r).symm)).mono
    fun n ↦ le_of_eq ?_
  unfold tableTableBound
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### The binomial sum of a power with the moments of a budget -/

/-- **Leibniz's convolution of a power with the moments of a budget, up to an order.** For a
scale `κ > 0`, a budget `S` with nonnegative coefficients, a rate `ρ ≥ 0` and `n ≤ N + 1`,

`∑_{j ≤ n} C(n, j) ρ^j · budgetMoment κ d (n - j) S ≤ ∑_k S_k (ρ + (k + d + 2N) / κ) ^ n`.

Each coefficient of the budget has the products of its own frequency, which are at most powers
of `(k + d + 2N) / κ` up to the order `N + 1`, and the binomial sum is then the power of the
sum of the two rates. -/
theorem sum_choose_mul_pow_mul_budgetMoment_le {κ : ℝ} (hκ : 0 < κ) {S : Polynomial ℝ}
    (hS : ∀ k, 0 ≤ S.coeff k) (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) {n N : ℕ} (hn : n ≤ N + 1) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ρ ^ j * budgetMoment κ d (n - j) S ≤
      budgetWeightedSum (fun e ↦ (ρ + ((e + 2 * N : ℕ) : ℝ) / κ) ^ n) d S := by
  have hk : ∀ k : ℕ, ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ρ ^ j *
      ∏ t ∈ Finset.range (n - j), ((k + d + 2 * t : ℕ) : ℝ) / κ ≤
      (ρ + ((k + d + 2 * N : ℕ) : ℝ) / κ) ^ n := fun k ↦ by
    have h := sum_choose_mul_mul_le_pow (n := n) (A := fun e ↦ ρ ^ e)
      (B := fun e ↦ ∏ t ∈ Finset.range e, ((k + d + 2 * t : ℕ) : ℝ) / κ) (a := 1) (b := 1)
      (ρ := ρ) (σ := ((k + d + 2 * N : ℕ) : ℝ) / κ) (fun e _ ↦ pow_nonneg hρ e)
      (fun e _ ↦ Finset.prod_nonneg fun t _ ↦ div_nonneg (Nat.cast_nonneg _) hκ.le)
      (fun e _ ↦ le_of_eq (one_mul _).symm)
      (fun e he ↦ le_of_le_of_eq (prod_arctanRate_le_pow (k + d) hκ (he.trans hn))
        (one_mul _).symm)
    exact h.trans (le_of_eq (by rw [one_mul, one_mul]))
  unfold budgetMoment budgetWeightedSum
  calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ρ ^ j *
        ∑ k ∈ Finset.range (S.natDegree + 1), S.coeff k *
          ∏ t ∈ Finset.range (n - j), ((k + d + 2 * t : ℕ) : ℝ) / κ
      = ∑ k ∈ Finset.range (S.natDegree + 1), S.coeff k *
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ρ ^ j *
            ∏ t ∈ Finset.range (n - j), ((k + d + 2 * t : ℕ) : ℝ) / κ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ k ∈ Finset.range (S.natDegree + 1), S.coeff k *
          (ρ + ((k + d + 2 * N : ℕ) : ℝ) / κ) ^ n :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hk k) (hS k)

/-- The binomial sum of the bounds of one term of the pairing of a table part with a mode part,
up to the order `64`: for nonnegative `X`, `V`, a rate `ρ ≥ 0` and a budget `S` with
nonnegative coefficients, the convolution of `32 X ρ^j` with `22 · budgetMoment 22 1 · V` is at
most `32 · 22 · X V ∑_k S_k (ρ + (k + 127) / 22) ^ n`. -/
theorem sum_choose_mul_mul_budgetMoment_le {S : Polynomial ℝ} (hS : ∀ k, 0 ≤ S.coeff k)
    {X V ρ : ℝ} (hX : 0 ≤ X) (hV : 0 ≤ V) (hρ : 0 ≤ ρ) {n : ℕ} (hn : n ≤ 64) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (32 * X * ρ ^ j) *
        (22 * budgetMoment 22 1 (n - j) S * V) ≤
      32 * 22 * (X * V) *
        budgetWeightedSum (fun e ↦ (ρ + ((e + 2 * 63 : ℕ) : ℝ) / 22) ^ n) 1 S := by
  have h := sum_choose_mul_pow_mul_budgetMoment_le (κ := 22) (by norm_num) hS 1 hρ (n := n)
    (N := 63) (show n ≤ 63 + 1 from hn)
  have e : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (32 * X * ρ ^ j) *
        (22 * budgetMoment 22 1 (n - j) S * V) =
      32 * 22 * (X * V) * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ρ ^ j * budgetMoment 22 1 (n - j) S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (mul_nonneg hX hV))

/-- The bound of `sum_choose_mul_mul_budgetMoment_le` for a term of `Q ψ`: with the rate
`1/32 + (r₁ + μ)` of the term, `0 ≤ r₁ ≤ ρ₀` the rate of its ball mode and `μ ≥ 0` the rate of
its radial mode of `Q`, and the weight `V √2`, the binomial sum is at most
`32 · 22 · √2 · X V ∑_k S_k (1/32 + ρ₀ + (k + 127) / 22 + μ) ^ n`, for `n ≤ 64`. -/
theorem sum_choose_mul_mul_budgetMoment_le_of_rate_le {S : Polynomial ℝ}
    (hS : ∀ k, 0 ≤ S.coeff k) {X V r₁ ρ₀ μ : ℝ} (hX : 0 ≤ X) (hV : 0 ≤ V) (hr₁ : 0 ≤ r₁)
    (hr : r₁ ≤ ρ₀) (hμ : 0 ≤ μ) {n : ℕ} (hn : n ≤ 64) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (32 * X * (1 / 32 + (r₁ + μ)) ^ j) *
        (22 * budgetMoment 22 1 (n - j) S * (V * √2)) ≤
      32 * 22 * √2 * (X * V * budgetWeightedSum
        (fun e ↦ (1 / 32 + ρ₀ + ((e + 2 * 63 : ℕ) : ℝ) / 22 + μ) ^ n) 1 S) := by
  have hρ : (0 : ℝ) ≤ 1 / 32 + (r₁ + μ) := add_nonneg (by norm_num) (add_nonneg hr₁ hμ)
  have h1 := sum_choose_mul_mul_budgetMoment_le hS hX (mul_nonneg hV (Real.sqrt_nonneg 2)) hρ hn
  have h2 : budgetWeightedSum
        (fun e ↦ (1 / 32 + (r₁ + μ) + ((e + 2 * 63 : ℕ) : ℝ) / 22) ^ n) 1 S ≤
      budgetWeightedSum (fun e ↦ (1 / 32 + ρ₀ + ((e + 2 * 63 : ℕ) : ℝ) / 22 + μ) ^ n) 1 S :=
    budgetWeightedSum_mono_weight 1 hS fun e ↦
      pow_le_pow_left₀ (add_nonneg hρ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
        (by linarith [hr]) n
  calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (32 * X * (1 / 32 + (r₁ + μ)) ^ j) *
        (22 * budgetMoment 22 1 (n - j) S * (V * √2))
      ≤ 32 * 22 * (X * (V * √2)) * budgetWeightedSum
          (fun e ↦ (1 / 32 + (r₁ + μ) + ((e + 2 * 63 : ℕ) : ℝ) / 22) ^ n) 1 S := h1
    _ ≤ 32 * 22 * (X * (V * √2)) * budgetWeightedSum
          (fun e ↦ (1 / 32 + ρ₀ + ((e + 2 * 63 : ℕ) : ℝ) / 22 + μ) ^ n) 1 S :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num)
          (mul_nonneg hX (mul_nonneg hV (Real.sqrt_nonneg 2))))
    _ = 32 * 22 * √2 * (X * V * budgetWeightedSum
          (fun e ↦ (1 / 32 + ρ₀ + ((e + 2 * 63 : ℕ) : ℝ) / 22 + μ) ^ n) 1 S) := by ring

/-- **The collection of weighted sums of a budget over the terms of an expansion.** Let the
weights `X (m, t)` of the terms of one radial mode `m` add up to at most `qw m · A`, let
`Z m e ≥ 0` and let `S` have nonnegative coefficients. Then
`∑_p X_p ∑_k S_k Z_{m(p)} (k + d) ≤ A ∑_k S_k ∑_m qw_m Z_m (k + d)`. -/
theorem sum_mul_budgetWeightedSum_le {T : Type*} [Fintype T] (X : Fin M × T → ℝ)
    (Z : Fin M → ℕ → ℝ) (qw : Fin M → ℝ) {A : ℝ} (hZ : ∀ m e, 0 ≤ Z m e)
    (hA : ∀ m, ∑ t, X (m, t) ≤ qw m * A) (d : ℕ) {S : Polynomial ℝ}
    (hS : ∀ k, 0 ≤ S.coeff k) :
    ∑ p, X p * budgetWeightedSum (Z p.1) d S ≤
      A * budgetWeightedSum (fun e ↦ ∑ m, qw m * Z m e) d S := by
  unfold budgetWeightedSum
  calc ∑ p, X p * ∑ k ∈ Finset.range (S.natDegree + 1), S.coeff k * Z p.1 (k + d)
      = ∑ k ∈ Finset.range (S.natDegree + 1), S.coeff k * ∑ p, X p * Z p.1 (k + d) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ ∑ k ∈ Finset.range (S.natDegree + 1), S.coeff k * (A * ∑ m, qw m * Z m (k + d)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (sum_mul_weight_le X (fun m ↦ Z m (k + d)) qw (fun m ↦ hZ m (k + d)) hA) (hS k)
    _ = A * ∑ k ∈ Finset.range (S.natDegree + 1), S.coeff k * ∑ m, qw m * Z m (k + d) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### The pairing of a table part with a mode part -/

/-- **The bound of the derivative of order `n` of one term of the pairing of a table part with
a mode part**: the binomial convolution of the bounds `32 |w| |q| a (1/32 + ρ + μ_m)^j` of `r`
times the radial factor of the term `t = (m, j, a, n)` of row `i` of `Q ψ` with the bounds
`22 · budgetMoment 22 1 · ‖A‖ √2` of the integral of the table against the angular factor of
the term. -/
def tableModeTermBound (S : Polynomial ℝ) (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ)
    (i : Fin 3) (t : Fin M × Fin 3 × ι × Fin L) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
    (32 * (|w t.2.2.1| * |Q.coefficient (compensationSlot i t.2.1) t.1 t.2.2.2| *
        basisRadialAmplitude (k t.2.2.1) (l t.2.2.1) (α t.2.2.1) t.2.1) *
      (1 / 32 + (basisRadialRate 32 (l t.2.2.1) (α t.2.2.1) +
        (2 * (t.1 : ℝ) + 2) * π / 64)) ^ j) *
    (22 * budgetMoment 22 1 (n - j) S * (√(angularNormSq (k t.2.2.1) (l t.2.2.1) t.2.1) * √2))

omit [Fintype ι] in
/-- **The derivatives of one term of the pairing of a table part with a mode part on
`[0, 32]`**, at all orders: for a table `P` with the frequency budget `S` at every angle, the
product of `r` times the radial factor of the term `t` of row `i` of `Q ψ` and the integral of
`P` against the angular factor of the term times `sin θ` has the bounds
`tableModeTermBound Q S k l α w i t`. It is Leibniz's rule for the two factors. -/
theorem iteratedDerivBoundOn_mul_gramRadialTerm_mul_tableMoment {P : TrigPoly2 Dβ Dθ ℝ}
    {S : Polynomial ℝ} (hS : ∀ θ, HasFrequencyBudget (fun β ↦ P.eval β θ) S) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3) (t : Fin M × Fin 3 × ι × Fin L) :
    IteratedDerivBoundOn (fun r ↦ r * Q.gramRadialTerm k l α w i t r *
        tableMoment P (fun θ ↦ Q.gramAngularTerm k l i t θ * sin θ) r) (Icc 0 32)
      (tableModeTermBound Q S k l α w i t) := by
  have hχ : Continuous fun θ ↦ Q.gramAngularTerm k l i t θ * sin θ :=
    (Q.continuous_gramAngularTerm k l i t).mul continuous_sin
  have hW : ∫ θ in (0 : ℝ)..π, |Q.gramAngularTerm k l i t θ * sin θ| ≤
      √(angularNormSq (k t.2.2.1) (l t.2.2.1) t.2.1) * √2 :=
    (integral_abs_mul_sin_le (Q.continuous_gramAngularTerm k l i t)).trans
      (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (Q.integral_gramAngularTerm_sq_le k l i t)) (Real.sqrt_nonneg _))
  exact (Q.iteratedDerivBoundOn_mul_gramRadialTerm k l α w i t).mul
    (contDiff_id.mul (Q.contDiff_gramRadialTerm k l α w i t)) (contDiff_tableMoment P hχ)
    (iteratedDerivBoundOn_tableMoment hS hχ hW (Icc 0 32))

/-- **The derivatives of the pairing of a table part with a mode part on `[0, 32]`, at all
orders.** Let the tables `p i` have the frequency budgets `S i` at every angle. Then the
derivative of order `n` of `tableModePairing Q p k l α w` is at most the sum over the frame
components and the terms of `Q ψ` of `tableModeTermBound`. -/
theorem iteratedDerivBoundOn_tableModePairing {p : Fin 3 → TrigPoly2 Dβ Dθ ℝ}
    {S : Fin 3 → Polynomial ℝ}
    (hS : ∀ i θ, HasFrequencyBudget (fun β ↦ (p i).eval β θ) (S i)) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) :
    IteratedDerivBoundOn (tableModePairing Q p k l α w) (Icc 0 32) fun n ↦
      ∑ i, ∑ t : Fin M × Fin 3 × ι × Fin L, tableModeTermBound Q (S i) k l α w i t n := by
  have hc : ∀ (i : Fin 3) (t : Fin M × Fin 3 × ι × Fin L), ContDiff ℝ ∞ fun r ↦
      r * Q.gramRadialTerm k l α w i t r *
        tableMoment (p i) (fun θ ↦ Q.gramAngularTerm k l i t θ * sin θ) r := fun i t ↦
    (contDiff_id.mul (Q.contDiff_gramRadialTerm k l α w i t)).mul
      (contDiff_tableMoment (p i) ((Q.continuous_gramAngularTerm k l i t).mul continuous_sin))
  have hsum := NavierStokes.Nonuniqueness.Ball.IteratedDerivBoundOn.finsetSum
    (t := Finset.univ)
    (f := fun (i : Fin 3) r ↦ ∑ t : Fin M × Fin 3 × ι × Fin L,
      r * Q.gramRadialTerm k l α w i t r *
        tableMoment (p i) (fun θ ↦ Q.gramAngularTerm k l i t θ * sin θ) r)
    (fun i _ ↦ ContDiff.sum fun t _ ↦ hc i t)
    fun i _ ↦ NavierStokes.Nonuniqueness.Ball.IteratedDerivBoundOn.finsetSum
      (t := Finset.univ)
      (f := fun (t : Fin M × Fin 3 × ι × Fin L) r ↦ r * Q.gramRadialTerm k l α w i t r *
        tableMoment (p i) (fun θ ↦ Q.gramAngularTerm k l i t θ * sin θ) r)
      (fun t _ ↦ hc i t)
      fun t _ ↦ iteratedDerivBoundOn_mul_gramRadialTerm_mul_tableMoment Q (hS i) k l α w i t
  exact hsum.congr (funext fun r ↦ (tableModePairing_eq_sum Q p k l α w r).symm)

/-- **The weight of the exponent `e` of a budget in the part "modes times table"**, at the
order `n`: `∑_m qw_m (1/32 + ρ₀ + (e + 126) / 22 + (2m + 2) π / 64) ^ n`, a single sum over the
radial modes of `Q` with the row budgets `qw` at the base rate `1/32 + ρ₀ + (e + 126) / 22`. -/
def modeTableWeight (qw : Fin M → ℝ) (ρ₀ : ℝ) (n e : ℕ) : ℝ :=
  ∑ m : Fin M, qw m *
    (1 / 32 + ρ₀ + ((e + 2 * 63 : ℕ) : ℝ) / 22 + (2 * (m : ℝ) + 2) * π / 64) ^ n

/-- **The weighted sum of a budget in the part "modes times table"**:
`∑_k S_k ∑_m qw_m (1/32 + ρ₀ + (k + 127) / 22 + (2m + 2) π / 64) ^ n`, the sum of the
coefficients of `S` with the weights `modeTableWeight` at the exponents `k + 1`. -/
def modeTableMoment (qw : Fin M → ℝ) (ρ₀ : ℝ) (n : ℕ) (S : Polynomial ℝ) : ℝ :=
  budgetWeightedSum (modeTableWeight qw ρ₀ n) 1 S

/-- **The part "modes times table"** of the bound of the derivative of order `n ≤ 64` of the
radial function, for the mode part of one field with the amplitude `A` and the table part of
the other with the budgets `S i`: `32 · 22 · √2 · A ∑_i modeTableMoment qw ρ₀ n (S i)`. -/
def modeTableBound (qw : Fin M → ℝ) (ρ₀ A : ℝ) (S : Fin 3 → Polynomial ℝ) (n : ℕ) : ℝ :=
  32 * 22 * √2 * (A * ∑ i, modeTableMoment qw ρ₀ n (S i))

/-- **The part "modes times modes"** of the bound of the derivative of order `n` of the radial
function, for the amplitudes `Aa`, `Ab` of the two combinations: the bound
`3 · 32² Aa Ab ∑_{m, m'} qw_m qw_m' (2/32 + R + (2m + 2) π / 64 + (2m' + 2) π / 64) ^ n` of the
radial integrand of the Gram matrix of the fields `Q ψ`. -/
def modeModeBound (qw : Fin M → ℝ) (R Aa Ab : ℝ) (n : ℕ) : ℝ :=
  3 * 32 ^ 2 * (Aa * Ab) * ∑ m : Fin M, ∑ m' : Fin M, qw m * qw m' *
    (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ n

/-- The weights of the part "modes times table" are nonnegative, for nonnegative row budgets
and `ρ₀ ≥ 0`. -/
theorem modeTableWeight_nonneg {qw : Fin M → ℝ} (hqw : ∀ m, 0 ≤ qw m) {ρ₀ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (n e : ℕ) : 0 ≤ modeTableWeight qw ρ₀ n e := by
  unfold modeTableWeight
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hqw m) (pow_nonneg
    (add_nonneg (add_nonneg (add_nonneg (by norm_num) hρ₀) (by positivity)) (by positivity)) n)

omit [Fintype ι] in
/-- **Up to the order `64` the bound of one term is a weighted sum of the budget.** For a
budget `S` with nonnegative coefficients, modes with rates at most `ρ₀` and `n ≤ 64`, the
bound `tableModeTermBound` of the term `t` of row `i` is at most `32 · 22 · √2` times the
weight `gramTermWeight` of the term times
`∑_k S_k (1/32 + ρ₀ + (k + 127) / 22 + (2m + 2) π / 64) ^ n`, with `m` the radial mode of the
term. -/
theorem tableModeTermBound_le {S : Polynomial ℝ} (hS : ∀ k', 0 ≤ S.coeff k')
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) {ρ₀ : ℝ}
    (hρ : ∀ a, basisRadialRate 32 (l a) (α a) ≤ ρ₀) (i : Fin 3)
    (t : Fin M × Fin 3 × ι × Fin L) {n : ℕ} (hn : n ≤ 64) :
    tableModeTermBound Q S k l α w i t n ≤
      32 * 22 * √2 * (Q.gramTermWeight k l α w i t * budgetWeightedSum (fun e ↦
        (1 / 32 + ρ₀ + ((e + 2 * 63 : ℕ) : ℝ) / 22 + (2 * (t.1 : ℝ) + 2) * π / 64) ^ n) 1 S) := by
  have hX : 0 ≤ |w t.2.2.1| * |Q.coefficient (compensationSlot i t.2.1) t.1 t.2.2.2| *
      basisRadialAmplitude (k t.2.2.1) (l t.2.2.1) (α t.2.2.1) t.2.1 :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (basisRadialAmplitude_nonneg _ _ _ _)
  have hμ : (0 : ℝ) ≤ (2 * (t.1 : ℝ) + 2) * π / 64 := by positivity
  exact sum_choose_mul_mul_budgetMoment_le_of_rate_le hS hX (Real.sqrt_nonneg _)
    (basisRadialRate_nonneg (by norm_num) _ _) (hρ t.2.2.1) hμ hn

/-- **The sum of the bounds of the terms up to the order `64`.** For budgets `S i` with
nonnegative coefficients, row budgets `∑_n |q_{smn}| ≤ qw m` of `Q`, modes with rates at most
`ρ₀ ≥ 0` and `n ≤ 64`, the sum over the frame components and the terms of `Q ψ` of
`tableModeTermBound` is at most `modeTableBound qw ρ₀ A S n`, with the amplitude `A` of the
combination. The weights of the terms of one radial mode add up to at most `qw m · A`. -/
theorem sum_tableModeTermBound_le {S : Fin 3 → Polynomial ℝ}
    (hS : ∀ i k', 0 ≤ (S i).coeff k') (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ)
    {qw : Fin M → ℝ} (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ∀ a, basisRadialRate 32 (l a) (α a) ≤ ρ₀) {n : ℕ} (hn : n ≤ 64) :
    ∑ i, ∑ t : Fin M × Fin 3 × ι × Fin L, tableModeTermBound Q (S i) k l α w i t n ≤
      modeTableBound qw ρ₀ (gramAmplitude k l α w) S n := by
  have hZ : ∀ (m : Fin M) (e : ℕ), 0 ≤
      (1 / 32 + ρ₀ + ((e + 2 * 63 : ℕ) : ℝ) / 22 + (2 * (m : ℝ) + 2) * π / 64) ^ n :=
    fun m e ↦ pow_nonneg
      (add_nonneg (add_nonneg (add_nonneg (by norm_num) hρ₀) (by positivity)) (by positivity)) n
  have hi : ∀ i : Fin 3,
      ∑ t : Fin M × Fin 3 × ι × Fin L, tableModeTermBound Q (S i) k l α w i t n ≤
        32 * 22 * √2 * (gramAmplitude k l α w * modeTableMoment qw ρ₀ n (S i)) := fun i ↦ by
    have h1 : ∑ t : Fin M × Fin 3 × ι × Fin L, tableModeTermBound Q (S i) k l α w i t n ≤
        ∑ t : Fin M × Fin 3 × ι × Fin L, 32 * 22 * √2 * (Q.gramTermWeight k l α w i t *
          budgetWeightedSum (fun e ↦ (1 / 32 + ρ₀ + ((e + 2 * 63 : ℕ) : ℝ) / 22 +
            (2 * (t.1 : ℝ) + 2) * π / 64) ^ n) 1 (S i)) :=
      Finset.sum_le_sum fun t _ ↦ tableModeTermBound_le Q (hS i) k l α w hρ i t hn
    have h2 := sum_mul_budgetWeightedSum_le (Q.gramTermWeight k l α w i)
      (fun (m : Fin M) (e : ℕ) ↦
        (1 / 32 + ρ₀ + ((e + 2 * 63 : ℕ) : ℝ) / 22 + (2 * (m : ℝ) + 2) * π / 64) ^ n) qw hZ
      (fun m ↦ Q.sum_gramTermWeight_le k l α w hqw i m) 1 (hS i)
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  unfold modeTableBound
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hi i

/-- **The derivatives of the pairing of a table part with a mode part up to the order `64`.**
Let the tables `p i` have the frequency budgets `S i` at every angle, let `qw` be row budgets
of `Q`, and let the modes have rates at most `ρ₀ ≥ 0`. Then for `n ≤ 64` and `x ∈ [0, 32]` the
derivative of order `n` of `tableModePairing Q p k l α w` at `x` is at most
`modeTableBound qw ρ₀ A S n` in absolute value, with the amplitude `A` of the combination. -/
theorem abs_iteratedDeriv_tableModePairing_le {p : Fin 3 → TrigPoly2 Dβ Dθ ℝ}
    {S : Fin 3 → Polynomial ℝ}
    (hS : ∀ i θ, HasFrequencyBudget (fun β ↦ (p i).eval β θ) (S i)) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) {qw : Fin M → ℝ}
    (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ∀ a, basisRadialRate 32 (l a) (α a) ≤ ρ₀) {n : ℕ} (hn : n ≤ 64) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv n (tableModePairing Q p k l α w) x| ≤
      modeTableBound qw ρ₀ (gramAmplitude k l α w) S n :=
  (iteratedDerivBoundOn_tableModePairing Q hS k l α w n x hx).trans
    (sum_tableModeTermBound_le Q (fun i ↦ (hS i 0).coeff_nonneg) k l α w hqw hρ₀ hρ hn)

/-! ### The radial function -/

/-- **The derivatives of the radial function of two fields "table plus modes" up to the order
`64`.** Let the tables `pa i`, `pb i` of the two fields have the frequency budgets `Sa i`,
`Sb i` at every angle, let `qw` be row budgets of `Q`, let the modes have rates at most
`ρ₀ ≥ 0` and let the rates of two modes add up to at most `R`. Then for `n ≤ 64` and
`x ∈ [0, 32]` the derivative of order `n` of `tableModeRadialFun Q pa pb k l α wa wb` at `x` is
at most

`tableTableBound Sa Sb n + modeTableBound qw ρ₀ A_b Sa n + modeTableBound qw ρ₀ A_a Sb n +
  modeModeBound qw R A_a A_b n`

in absolute value, with the amplitudes `A_c = gramAmplitude k l α w_c` of the two combinations.
Nothing is assumed about the size of the tables: a field whose table part is not bounded near
the origin is allowed. -/
theorem abs_iteratedDeriv_tableModeRadialFun_le {pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ}
    {pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ} {Sa Sb : Fin 3 → Polynomial ℝ}
    (hSa : ∀ i θ, HasFrequencyBudget (fun β ↦ (pa i).eval β θ) (Sa i))
    (hSb : ∀ i θ, HasFrequencyBudget (fun β ↦ (pb i).eval β θ) (Sb i)) (k : ι → ModeKind)
    (l : ι → ℕ) (α wa wb : ι → ℝ) {qw : Fin M → ℝ}
    (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m) {ρ₀ R : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ∀ a, basisRadialRate 32 (l a) (α a) ≤ ρ₀) (hR0 : 0 ≤ R)
    (hR : ∀ a b, basisRadialRate 32 (l a) (α a) + basisRadialRate 32 (l b) (α b) ≤ R) {n : ℕ}
    (hn : n ≤ 64) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv n (tableModeRadialFun Q pa pb k l α wa wb) x| ≤
      tableTableBound Sa Sb n + modeTableBound qw ρ₀ (gramAmplitude k l α wb) Sa n +
        modeTableBound qw ρ₀ (gramAmplitude k l α wa) Sb n +
        modeModeBound qw R (gramAmplitude k l α wa) (gramAmplitude k l α wb) n := by
  have c1 := contDiff_tableTablePairing pa pb
  have c2 := contDiff_tableModePairing Q pa k l α wb
  have c3 := contDiff_tableModePairing Q pb k l α wa
  have c4 := Q.contDiff_gramRadialFunction_combination k l α wa k l α wb
  have c12 : ContDiff ℝ ∞ fun r ↦
      tableTablePairing pa pb r + tableModePairing Q pa k l α wb r := c1.add c2
  have c123 : ContDiff ℝ ∞ fun r ↦ tableTablePairing pa pb r +
      tableModePairing Q pa k l α wb r + tableModePairing Q pb k l α wa r := c12.add c3
  have hle : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiffAt ℝ n f x := fun hf ↦
    hf.contDiffAt.of_le (by exact_mod_cast le_top)
  have e : iteratedDeriv n (tableModeRadialFun Q pa pb k l α wa wb) x =
      iteratedDeriv n (tableTablePairing pa pb) x +
        iteratedDeriv n (tableModePairing Q pa k l α wb) x +
        iteratedDeriv n (tableModePairing Q pb k l α wa) x +
        iteratedDeriv n (Q.gramRadialFunction 32 (combinationFrame k l α wa)
          (combinationFrame k l α wb)) x := by
    rw [show tableModeRadialFun Q pa pb k l α wa wb = _ from
        funext (tableModeRadialFun_eq Q pa pb k l α wa wb),
      iteratedDeriv_fun_add (hle c123) (hle c4), iteratedDeriv_fun_add (hle c12) (hle c3),
      iteratedDeriv_fun_add (hle c1) (hle c2)]
  have t1 := iteratedDerivBoundOn_tableTablePairing hSa hSb (Icc 0 32) n x hx
  have t2 := abs_iteratedDeriv_tableModePairing_le Q hSa k l α wb hqw hρ₀ hρ hn hx
  have t3 := abs_iteratedDeriv_tableModePairing_le Q hSb k l α wa hqw hρ₀ hρ hn hx
  have t4 := Q.iteratedDerivBoundOn_gramRadialFunction k l α wa k l α wb hR0 hR hqw n x hx
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)

/-- **The first derivative of the radial function of two fields "table plus modes"**, under
the hypotheses of `abs_iteratedDeriv_tableModeRadialFun_le`: on `[0, 32]` it is at most the sum
of the three parts at the order `1`. This is the bound `D` of the rule of the ball. -/
theorem abs_deriv_tableModeRadialFun_le {pa : Fin 3 → TrigPoly2 Dβ Dθ ℝ}
    {pb : Fin 3 → TrigPoly2 Eβ Eθ ℝ} {Sa Sb : Fin 3 → Polynomial ℝ}
    (hSa : ∀ i θ, HasFrequencyBudget (fun β ↦ (pa i).eval β θ) (Sa i))
    (hSb : ∀ i θ, HasFrequencyBudget (fun β ↦ (pb i).eval β θ) (Sb i)) (k : ι → ModeKind)
    (l : ι → ℕ) (α wa wb : ι → ℝ) {qw : Fin M → ℝ}
    (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m) {ρ₀ R : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ∀ a, basisRadialRate 32 (l a) (α a) ≤ ρ₀) (hR0 : 0 ≤ R)
    (hR : ∀ a b, basisRadialRate 32 (l a) (α a) + basisRadialRate 32 (l b) (α b) ≤ R) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 32) :
    |deriv (tableModeRadialFun Q pa pb k l α wa wb) x| ≤
      tableTableBound Sa Sb 1 + modeTableBound qw ρ₀ (gramAmplitude k l α wb) Sa 1 +
        modeTableBound qw ρ₀ (gramAmplitude k l α wa) Sb 1 +
        modeModeBound qw R (gramAmplitude k l α wa) (gramAmplitude k l α wb) 1 := by
  rw [← iteratedDeriv_one]
  exact abs_iteratedDeriv_tableModeRadialFun_le Q hSa hSb k l α wa wb hqw hρ₀ hρ hR0 hR
    (by norm_num) hx

/-! ### The parts are monotone in the budgets -/

/-- **The part "table times table" is monotone in the budgets**: if the budgets `Sa i`, `Sb i`
have nonnegative coefficients and are at most `Ta i`, `Tb i` coefficient by coefficient, then
`tableTableBound Sa Sb n ≤ tableTableBound Ta Tb n`. -/
theorem tableTableBound_le_tableTableBound {Sa Sb Ta Tb : Fin 3 → Polynomial ℝ}
    (hSa : ∀ i k, 0 ≤ (Sa i).coeff k) (hSb : ∀ i k, 0 ≤ (Sb i).coeff k)
    (ha : ∀ i k, (Sa i).coeff k ≤ (Ta i).coeff k) (hb : ∀ i k, (Sb i).coeff k ≤ (Tb i).coeff k)
    (n : ℕ) : tableTableBound Sa Sb n ≤ tableTableBound Ta Tb n := by
  unfold tableTableBound
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    budgetMoment_le_budgetMoment (by norm_num) 2 n
      (coeff_mul_le_coeff_mul_of_nonneg (hSa i) (hSb i) (ha i) (hb i))) (by norm_num)

/-- **The weighted sum of the part "modes times table" is monotone in the budget**, for
nonnegative row budgets and `ρ₀ ≥ 0`. -/
theorem modeTableMoment_le_modeTableMoment {qw : Fin M → ℝ} (hqw : ∀ m, 0 ≤ qw m) {ρ₀ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (n : ℕ) {S T : Polynomial ℝ} (h : ∀ k, S.coeff k ≤ T.coeff k) :
    modeTableMoment qw ρ₀ n S ≤ modeTableMoment qw ρ₀ n T :=
  budgetWeightedSum_le_budgetWeightedSum (W := modeTableWeight qw ρ₀ n)
    (modeTableWeight_nonneg hqw hρ₀ n) 1 h

/-- **The part "modes times table" is monotone in the budgets and in the amplitude**: for
nonnegative row budgets, `ρ₀ ≥ 0`, `0 ≤ A ≤ A'`, and budgets `S i` with nonnegative
coefficients that are at most `T i` coefficient by coefficient,
`modeTableBound qw ρ₀ A S n ≤ modeTableBound qw ρ₀ A' T n`. -/
theorem modeTableBound_le_modeTableBound {qw : Fin M → ℝ} (hqw : ∀ m, 0 ≤ qw m) {ρ₀ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) {A A' : ℝ} (hA : 0 ≤ A) (hAA : A ≤ A') {S T : Fin 3 → Polynomial ℝ}
    (hS : ∀ i k, 0 ≤ (S i).coeff k) (h : ∀ i k, (S i).coeff k ≤ (T i).coeff k) (n : ℕ) :
    modeTableBound qw ρ₀ A S n ≤ modeTableBound qw ρ₀ A' T n := by
  have h0 : 0 ≤ ∑ i, modeTableMoment qw ρ₀ n (S i) := Finset.sum_nonneg fun i _ ↦
    budgetWeightedSum_nonneg (modeTableWeight_nonneg hqw hρ₀ n) 1 (hS i)
  have hsum : ∑ i, modeTableMoment qw ρ₀ n (S i) ≤ ∑ i, modeTableMoment qw ρ₀ n (T i) :=
    Finset.sum_le_sum fun i _ ↦ modeTableMoment_le_modeTableMoment hqw hρ₀ n (h i)
  unfold modeTableBound
  exact mul_le_mul_of_nonneg_left (mul_le_mul hAA hsum h0 (hA.trans hAA))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- **The part "modes times modes" is monotone in the row budgets, in the bound of the rates
and in the amplitudes**: for `0 ≤ qw m ≤ qw' m`, `0 ≤ R ≤ R'`, `0 ≤ Aa ≤ Aa'` and
`0 ≤ Ab ≤ Ab'`, `modeModeBound qw R Aa Ab n ≤ modeModeBound qw' R' Aa' Ab' n`. -/
theorem modeModeBound_le_modeModeBound {qw qw' : Fin M → ℝ} (hqw : ∀ m, 0 ≤ qw m)
    (hqq : ∀ m, qw m ≤ qw' m) {R R' : ℝ} (hR : 0 ≤ R) (hRR : R ≤ R') {Aa Ab Aa' Ab' : ℝ}
    (ha : 0 ≤ Aa) (hb : 0 ≤ Ab) (haa : Aa ≤ Aa') (hbb : Ab ≤ Ab') (n : ℕ) :
    modeModeBound qw R Aa Ab n ≤ modeModeBound qw' R' Aa' Ab' n := by
  have hbase : ∀ m m' : Fin M, (0 : ℝ) ≤
      2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64 := fun m m' ↦
    add_nonneg (add_nonneg (add_nonneg (by norm_num) hR) (by positivity)) (by positivity)
  have hterm : ∀ m m' : Fin M, qw m * qw m' *
      (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ n ≤
      qw' m * qw' m' *
        (2 / 32 + R' + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ n :=
    fun m m' ↦ mul_le_mul
      (mul_le_mul (hqq m) (hqq m') (hqw m') ((hqw m).trans (hqq m)))
      (pow_le_pow_left₀ (hbase m m') (by linarith [hRR]) n) (pow_nonneg (hbase m m') n)
      (mul_nonneg ((hqw m).trans (hqq m)) ((hqw m').trans (hqq m')))
  have h0 : 0 ≤ ∑ m : Fin M, ∑ m' : Fin M, qw m * qw m' *
      (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ n :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun m' _ ↦
      mul_nonneg (mul_nonneg (hqw m) (hqw m')) (pow_nonneg (hbase m m') n)
  unfold modeModeBound
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul haa hbb hb (ha.trans haa)) (by norm_num))
    (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun m' _ ↦ hterm m m') h0
    (mul_nonneg (by norm_num) (mul_nonneg (ha.trans haa) (hb.trans hbb)))

/-! ### Band lists -/

/-- **The moment of the product of the budgets of two band lists is a rational number**: for
band lists `La`, `Lb` of the width `Δ`,
`budgetMoment 22 2 n (bandPoly Δ La · bandPoly Δ Lb) = bandMoment 22 n Δ 2 (bandMul La Lb)`.
This evaluates the part "table times table" for budgets given by band lists. -/
theorem budgetMoment_bandPoly_mul (n Δ : ℕ) (La Lb : List ℚ) :
    budgetMoment 22 2 n (bandPoly Δ La * bandPoly Δ Lb) =
      ((bandMoment 22 n Δ 2 (bandMul La Lb) : ℚ) : ℝ) := by
  have h := budgetMoment_bandPoly 22 2 n Δ (bandMul La Lb)
  rw [bandPoly_bandMul, Rat.cast_ofNat] at h
  exact h

/-- **The weighted sum of the part "modes times table" on a band list**: for a band list `L` of
the width `Δ`, `modeTableMoment qw ρ₀ n (bandPoly Δ L)` is the sum over the bands `b` of the
mass `L b` times the weight `modeTableWeight qw ρ₀ n (b Δ + 1)`, as the recursion
`bandWeightedSum`. -/
theorem modeTableMoment_bandPoly (qw : Fin M → ℝ) (ρ₀ : ℝ) (n Δ : ℕ) (L : List ℚ) :
    modeTableMoment qw ρ₀ n (bandPoly Δ L) =
      bandWeightedSum (modeTableWeight qw ρ₀ n) Δ 1 L :=
  budgetWeightedSum_bandPoly (modeTableWeight qw ρ₀ n) 1 Δ L

/-- **The weight of an exponent from a natural-number check.** For a table `T` of `M` row
budgets in units of `2 ^ (-40)`, `ρ₀ ≥ 0` and a numerator `r` with
`1/32 + ρ₀ + (e + 126) / 22 ≤ r / 40000`: if `tableShiftNat T r n ≤ B · 2 ^ 40 · 40000 ^ n`,
then the weight `modeTableWeight` of the exponent `e` at the order `n`, with the row budgets of
the table, is at most `B`. It is `Forcing.tableShift_le_of_nat` at the base rate of the
exponent. -/
theorem modeTableWeight_le_of_nat {T : List ℕ} (hT : T.length = M) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    {e r n B : ℕ} (hr : 1 / 32 + ρ₀ + ((e + 2 * 63 : ℕ) : ℝ) / 22 ≤ (r : ℝ) / 40000)
    (h : tableShiftNat T r n ≤ B * 2 ^ 40 * 40000 ^ n) :
    modeTableWeight (fun m : Fin M ↦ tableBudget T m) ρ₀ n e ≤ (B : ℝ) :=
  tableShift_le_of_nat hT
    (add_nonneg (add_nonneg (by norm_num) hρ₀) (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    hr h

/-! ### A field without a table, a field without modes -/

/-- **The zero tables have the zero budget at every angle.** This is the hypothesis on the
tables for a field without a table part, a field `Q ψ`. -/
theorem hasFrequencyBudget_eval_zero (i : Fin 3) (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ ((0 : Fin 3 → TrigPoly2 Dβ Dθ ℝ) i).eval β θ) 0 :=
  hasFrequencyBudget_zero.congr fun β ↦ TrigPoly2.eval_zero β θ

/-- **The amplitude of the combination with the weights `0` is `0`.** For a field without
modes the parts of the bound that carry the amplitude of its mode part vanish. -/
theorem gramAmplitude_zero (k : ι → ModeKind) (l : ι → ℕ) (α : ι → ℝ) :
    gramAmplitude k l α 0 = 0 := by
  simp [gramAmplitude]

end NavierStokes.Nonuniqueness.Exact.OddBall
