/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallRadialTerms
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.GramBudget

/-!
# The finite sum in the derivative bounds of the radial function, from four budgets

## Motivation

The derivative of order `n ≤ 64` of the radial function of the pairing of two fields
`P_c + Q ψ̄_c` of the certificate of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
is at most `inverseRadialBound a b n`, a sum over the pairs of terms of the two fields
(`abs_iteratedDeriv_inverseRadialFun_le`). The sum has more than `10^16` terms. Which few
numbers bound it?

## The idea

The angular integral of two terms is at most the product of the norms of their angular factors
in `L²(sin θ dθ)` (Cauchy and Schwarz); the norm of a mode of the table is at most `√2` and the
norm of a term of `Q ψ̄` is that of its ball mode. So every term has a weight, and the sum is at
most the sum of the products of two weights times the power of the sum of the two rates. It
splits into three kinds of pairs.

* Two table coefficients: the rates are `727 / 22`, so the part is
  `968 (1454 / 22) ^ n S^a_k S^b_k` with the sums `S^c_k` of the absolute values of the
  coefficients.
* A table coefficient and a term of `Q ψ̄`: the rate of the ball mode is at most `25 / 4`, and
  the weights of the terms of one radial mode `m` of `Q` add up to at most `q_m A`, with the
  row budget `q_m` and the amplitude `A` of the eigenfunction. The part is at most
  `704 √2 S^a_k A_b ∑_m q_m (727 / 22 + 1 / 32 + 25 / 4 + (2m + 2) π / 64) ^ n`.
* Two terms of `Q ψ̄`: the part is the bound of the Gram integrand of `⟨Q ψ̄_a, Q ψ̄_b⟩`,
  `3 · 32² A_a A_b ∑_{m, m'} q_m q_m' (2 / 32 + 25 / 2 + (2m + 2) π / 64 + (2m' + 2) π / 64) ^ n`.

## Main results

* `Forcing.sum_sum_sumType` (all functions on two sum types): a double sum over two sum types
  is the sum of the four double sums over the summands.
* `inverseAngularNormSq`, `abs_integral_inverseAngularTerm_le` (one example, all pairs of
  terms): the bound of the angular integrals.
* `inverseTermWeight`, `inverseRadialBound_le_weights` (one example, all `n`): the sum is at
  most the sum of the products of the weights.
* `inverseCoefSum`, `inverseCrossWeight`, `inverseGramWeight` (one example): the three kinds of
  budgets; `inverseGramWeight_one_le`, `inverseGramWeight_64_le`: the third is at most `2400`
  for `n = 1` and `45 · 10^108` for `n = 64`.
* `inverseRadialBound_le` (one example, all `n`): the bound of the finite sum by the budgets.
* `inverseRadialBound_le_of_budgets` (one example, all `n`, all bounds `S`, `W`, `K` of the
  three kinds of budgets): `inverseRadialBound a b n ≤ 3 (968 (1454 / 22) ^ n S² +
  2 · 704 √2 S · 4500 W) + 32² · 3 · 4500² K`.

## Relations

`inverseRadialBound`, `inverseTermAmp`, `inverseTermRate` (`BallRadialTerms.lean`); level 8's
`abs_integral_mul_mul_sin_le`, `integral_sq_mul_sin_le_two`, `abs_thetaMode_le`,
`sum_mul_weight_le`, `sum_sum_sum_weight_le`, `evenRate_le`; this library's
`Expansion.integral_gramAngularTerm_sq_le`, `Expansion.gramTermWeight`,
`Expansion.sum_gramTermWeight_le`, `evenMode_rate_add_le`, `evenPsi_gramAmplitude_le`,
`gramBudgets_compensation`. The third part is the bound of
`Expansion.iteratedDerivBoundOn_gramRadialFunction`, derived again here from the weights,
because the three parts come from one sum. Level 8 bounds the radial function of its own table
in three separate parts (`Profile/FiniteRank/IntermediateBallRemainder.lean`).

## What stays open

The numbers are not here. `inverseCoefSum c k` is bounded by the kernel sums of the stored
table (`ExactCert/InverseResidualTable/CoefSums.lean`, `BallEntries.lean`: at most `33/100`),
and `inverseCrossWeight n` for `n = 1` and `n = 64` by two kernel evaluations of a single sum
over the table of row budgets of the November `Q` (`Exact/Forcing/ShiftBudget.lean`,
`ExactCert/Forcing/CrossBudget.lean`, `BallRadialNumbers.lean`). With them,
`abs_integral_ball_inversePairing_sub_le_of_radialBound` gives the Gram entries.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open NavierStokes.Nonuniqueness.Ball (compensationSlot evenMode evenRoot basisRadialAmplitude
  basisRadialRate basisRadialRate_nonneg basisRadialAmplitude_nonneg angularNormSq
  gramAmplitude gramAmplitude_nonneg abs_integral_mul_mul_sin_le integral_sq_mul_sin_le_two
  sum_mul_weight_le sum_sum_sum_weight_le evenRate_le)
open NavierStokes.Nonuniqueness.FiniteRank (thetaMode continuous_thetaMode abs_thetaMode_le)

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- **A double sum over two sum types is the sum of the four double sums over the summands.**
-/
theorem sum_sum_sumType {S₁ S₂ T₁ T₂ M : Type*} [Fintype S₁] [Fintype S₂] [Fintype T₁]
    [Fintype T₂] [AddCommMonoid M] (F : S₁ ⊕ S₂ → T₁ ⊕ T₂ → M) :
    ∑ s, ∑ t, F s t =
      ∑ s, ∑ t, F (Sum.inl s) (Sum.inl t) + ∑ s, ∑ t, F (Sum.inl s) (Sum.inr t) +
        (∑ s, ∑ t, F (Sum.inr s) (Sum.inl t) + ∑ s, ∑ t, F (Sum.inr s) (Sum.inr t)) := by
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The angular integrals -/

/-- **A bound of the squared norm in `L²(sin θ dθ)` of the angular factor of a term**: `2` for
a mode of the table, the squared norm of the angular factor of the ball mode for a term of
`Q ψ̄`. -/
def inverseAngularNormSq (s : InverseTerm) : ℝ :=
  Sum.elim (fun _ : Fin (300 + 1) × Fin 150 ↦ (2 : ℝ))
    (fun p : Fin 300 × Fin 3 × Fin 1257 × Fin 150 ↦
      angularNormSq (evenMode p.2.2.1).kind (evenMode p.2.2.1).degree p.2.1) s

/-- The squared norm of the angular factor of a term is at most `inverseAngularNormSq`. -/
theorem integral_inverseAngularTerm_sq_le (k : Fin 3) (s : InverseTerm) :
    ∫ θ in (0 : ℝ)..π, inverseAngularTerm k s θ ^ 2 * sin θ ≤ inverseAngularNormSq s := by
  rcases s with ml | p
  · change ∫ θ in (0 : ℝ)..π, thetaMode k ml.2 θ ^ 2 * sin θ ≤ 2
    exact integral_sq_mul_sin_le_two (continuous_thetaMode k ml.2) (abs_thetaMode_le k ml.2)
  · change ∫ θ in (0 : ℝ)..π, compensation.gramAngularTerm
      (fun m : Fin 1257 ↦ (evenMode m).kind) (fun m : Fin 1257 ↦ (evenMode m).degree) k p θ ^ 2 *
        sin θ ≤ angularNormSq (evenMode p.2.2.1).kind (evenMode p.2.2.1).degree p.2.1
    exact compensation.integral_gramAngularTerm_sq_le _ _ k p

/-- **The angular integral of two terms** is at most the product of the bounds of the norms of
their angular factors, by the inequality of Cauchy and Schwarz. -/
theorem abs_integral_inverseAngularTerm_le (k : Fin 3) (s t : InverseTerm) :
    |∫ θ in (0 : ℝ)..π, inverseAngularTerm k s θ * inverseAngularTerm k t θ * sin θ| ≤
      √(inverseAngularNormSq s) * √(inverseAngularNormSq t) :=
  (abs_integral_mul_mul_sin_le (continuous_inverseAngularTerm k s)
    (continuous_inverseAngularTerm k t)).trans
    (mul_le_mul (Real.sqrt_le_sqrt (integral_inverseAngularTerm_sq_le k s))
      (Real.sqrt_le_sqrt (integral_inverseAngularTerm_sq_le k t)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))

/-! ### The weights of the terms -/

/-- The amplitude of the retained even eigenfunction `c` in the derivative bounds of the fields
`Q ψ̄_c` (`evenPsi_gramAmplitude_le`: at most `4500`). -/
abbrev evenPsiAmplitude (c : Fin 18) : ℝ :=
  gramAmplitude (fun m : Fin 1257 ↦ (evenMode m).kind) (fun m : Fin 1257 ↦ (evenMode m).degree)
    evenRoot (fun m ↦ evenCoeff m c)

/-- The weight of the term `p` of row `k` of `Q ψ̄_c`: `Expansion.gramTermWeight` for the
November `Q` and the retained even eigenfunction `c`. -/
abbrev evenPsiTermWeight (c : Fin 18) (k : Fin 3)
    (p : Fin 300 × Fin 3 × Fin 1257 × Fin 150) : ℝ :=
  compensation.gramTermWeight (fun m : Fin 1257 ↦ (evenMode m).kind)
    (fun m : Fin 1257 ↦ (evenMode m).degree) evenRoot (fun m ↦ evenCoeff m c) k p

/-- **The weight of a term**: the amplitude of the derivative bounds of its radial factor times
the bound of the norm of its angular factor. -/
def inverseTermWeight (c : Fin 18) (k : Fin 3) (s : InverseTerm) : ℝ :=
  inverseTermAmp c k s * √(inverseAngularNormSq s)

/-- The weight of a table coefficient is `22 √2 |c_{k m l}|`. -/
theorem inverseTermWeight_inl (c : Fin 18) (k : Fin 3) (ml : Fin (300 + 1) × Fin 150) :
    inverseTermWeight c k (Sum.inl ml) =
      22 * |tableCoeffs inverseTableLayout inverseTableRow c k ml.1 ml.2| * √2 :=
  rfl

/-- The weight of a term of `Q ψ̄_c` is `32` times its weight in the Gram integrand. -/
theorem inverseTermWeight_inr (c : Fin 18) (k : Fin 3)
    (p : Fin 300 × Fin 3 × Fin 1257 × Fin 150) :
    inverseTermWeight c k (Sum.inr p) = 32 * evenPsiTermWeight c k p := by
  simp only [inverseTermWeight, inverseTermAmp, inverseAngularNormSq, Sum.elim_inr,
    evenPsiTermWeight, Expansion.gramTermWeight]
  ring

/-- The rate of a table coefficient is `727 / 22`. -/
theorem inverseTermRate_inl (ml : Fin (300 + 1) × Fin 150) :
    inverseTermRate (Sum.inl ml) = 727 / 22 :=
  rfl

/-- The rate of a term of `Q ψ̄` is `1 / 32 + ρ + (2m + 2) π / 64`. -/
theorem inverseTermRate_inr (p : Fin 300 × Fin 3 × Fin 1257 × Fin 150) :
    inverseTermRate (Sum.inr p) =
      1 / 32 + (basisRadialRate 32 (evenMode p.2.2.1).degree (evenRoot p.2.2.1) +
        (2 * (p.1 : ℝ) + 2) * π / 64) :=
  rfl

/-- The amplitudes of the terms are not negative. -/
theorem inverseTermAmp_nonneg (c : Fin 18) (k : Fin 3) (s : InverseTerm) :
    0 ≤ inverseTermAmp c k s := by
  rcases s with ml | p
  · change 0 ≤ 22 * |tableCoeffs inverseTableLayout inverseTableRow c k ml.1 ml.2|
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  · change 0 ≤ 32 * (|evenCoeff p.2.2.1 c| *
      |compensation.coefficient (compensationSlot k p.2.1) p.1 p.2.2.2| *
      basisRadialAmplitude (evenMode p.2.2.1).kind (evenMode p.2.2.1).degree
        (evenRoot p.2.2.1) p.2.1)
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (basisRadialAmplitude_nonneg _ _ _ _))

/-- The rates of the terms are not negative. -/
theorem inverseTermRate_nonneg (s : InverseTerm) : 0 ≤ inverseTermRate s := by
  rcases s with ml | p
  · rw [inverseTermRate_inl]
    norm_num
  · rw [inverseTermRate_inr]
    have hρ := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) (evenMode p.2.2.1).degree
      (evenRoot p.2.2.1)
    have hμ : (0 : ℝ) ≤ (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64 := by positivity
    linarith

/-- **The finite sum is at most the sum of the products of the weights**, times the powers of
the sums of the rates. -/
theorem inverseRadialBound_le_weights (a b : Fin 18) (n : ℕ) :
    inverseRadialBound a b n ≤ ∑ k, ∑ s : InverseTerm, ∑ t : InverseTerm,
      inverseTermWeight a k s * inverseTermWeight b k t *
        (inverseTermRate s + inverseTermRate t) ^ n := by
  unfold inverseRadialBound
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun s _ ↦
    Finset.sum_le_sum fun t _ ↦ ?_
  have hI := abs_integral_inverseAngularTerm_le k s t
  have h0 : 0 ≤ inverseTermAmp a k s * inverseTermAmp b k t *
      (inverseTermRate s + inverseTermRate t) ^ n :=
    mul_nonneg (mul_nonneg (inverseTermAmp_nonneg a k s) (inverseTermAmp_nonneg b k t))
      (pow_nonneg (add_nonneg (inverseTermRate_nonneg s) (inverseTermRate_nonneg t)) n)
  calc |∫ θ in (0 : ℝ)..π, inverseAngularTerm k s θ * inverseAngularTerm k t θ * sin θ| *
        (inverseTermAmp a k s * inverseTermAmp b k t *
          (inverseTermRate s + inverseTermRate t) ^ n)
      ≤ √(inverseAngularNormSq s) * √(inverseAngularNormSq t) *
        (inverseTermAmp a k s * inverseTermAmp b k t *
          (inverseTermRate s + inverseTermRate t) ^ n) := mul_le_mul_of_nonneg_right hI h0
    _ = inverseTermWeight a k s * inverseTermWeight b k t *
        (inverseTermRate s + inverseTermRate t) ^ n := by
        unfold inverseTermWeight
        ring

/-! ### The budgets -/

/-- **The sum of the absolute values of the coefficients** of the component `k` of the stored
table of the field `c`: `S^c_k = ∑_{m, l} |c_{k m l}|`. -/
def inverseCoefSum (c : Fin 18) (k : Fin 3) : ℝ :=
  ∑ ml : Fin (300 + 1) × Fin 150,
    |tableCoeffs inverseTableLayout inverseTableRow c k ml.1 ml.2|

/-- The sums of the absolute values of the coefficients are not negative. -/
theorem inverseCoefSum_nonneg (c : Fin 18) (k : Fin 3) : 0 ≤ inverseCoefSum c k := by
  unfold inverseCoefSum
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The power `(727 / 22 + 1 / 32 + 25 / 4 + (2m + 2) π / 64) ^ n` of the sum of the rate of a
table coefficient and the largest rate of a term of the radial mode `m` of `Q`. -/
def inverseCrossRate (n : ℕ) (m : Fin 300) : ℝ :=
  (727 / 22 + 1 / 32 + 25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ^ n

/-- The powers of the rates of the mixed pairs are not negative. -/
theorem inverseCrossRate_nonneg (n : ℕ) (m : Fin 300) : 0 ≤ inverseCrossRate n m := by
  unfold inverseCrossRate
  positivity

/-- **The budget of the mixed pairs**: `∑_m q_m (727 / 22 + 1 / 32 + 25 / 4 + (2m + 2) π / 64) ^ n`
with the row budgets `q_m` of the November `Q`. -/
def inverseCrossWeight (n : ℕ) : ℝ :=
  ∑ m : Fin 300, tableBudget gramTable m * inverseCrossRate n m

/-- The budget of the mixed pairs is not negative. -/
theorem inverseCrossWeight_nonneg (n : ℕ) : 0 ≤ inverseCrossWeight n := by
  unfold inverseCrossWeight
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (by unfold tableBudget; positivity)
    (inverseCrossRate_nonneg n m)

/-- The power `(2 / 32 + 25 / 2 + (2m + 2) π / 64 + (2m' + 2) π / 64) ^ n` of the largest sum of
the rates of two terms of the radial modes `m`, `m'` of `Q`. -/
def inverseGramRate (n : ℕ) (m m' : Fin 300) : ℝ :=
  (2 / 32 + 25 / 2 + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ n

/-- The powers of the rates of the pairs of terms of `Q ψ̄` are not negative. -/
theorem inverseGramRate_nonneg (n : ℕ) (m m' : Fin 300) : 0 ≤ inverseGramRate n m m' := by
  unfold inverseGramRate
  positivity

/-- **The budget of the pairs of terms of `Q ψ̄`**: the double sum of the derivative bounds of
the Gram integrand of the November `Q`, of order `n`. -/
def inverseGramWeight (n : ℕ) : ℝ :=
  ∑ m : Fin 300, ∑ m' : Fin 300,
    tableBudget gramTable m * tableBudget gramTable m' * inverseGramRate n m m'

/-- The double sum of the Gram integrand is not negative. -/
theorem inverseGramWeight_nonneg (n : ℕ) : 0 ≤ inverseGramWeight n := by
  unfold inverseGramWeight
  exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun m' _ ↦
    mul_nonneg (mul_nonneg (by unfold tableBudget; positivity)
      (by unfold tableBudget; positivity)) (inverseGramRate_nonneg n m m')

/-- The double sum of order `1` is at most `2400` (`gramBudgets_compensation`). -/
theorem inverseGramWeight_one_le : inverseGramWeight 1 ≤ 2400 := by
  unfold inverseGramWeight inverseGramRate
  exact gramBudgets_compensation.slope

/-- The double sum of order `64` is at most `45 · 10^108` (`gramBudgets_compensation`). -/
theorem inverseGramWeight_64_le : inverseGramWeight 64 ≤ 45 * 10 ^ 108 := by
  unfold inverseGramWeight inverseGramRate
  exact gramBudgets_compensation.remainder

/-! ### The three kinds of pairs -/

/-- **The pairs of two table coefficients**: their part of the sum of the weights is
`968 (1454 / 22) ^ n S^a_k S^b_k`. -/
theorem sum_tableTerm_tableTerm_eq (a b : Fin 18) (k : Fin 3) (n : ℕ) :
    ∑ ml : Fin (300 + 1) × Fin 150, ∑ ml' : Fin (300 + 1) × Fin 150,
      inverseTermWeight a k (Sum.inl ml) * inverseTermWeight b k (Sum.inl ml') *
        (inverseTermRate (Sum.inl ml) + inverseTermRate (Sum.inl ml')) ^ n =
      968 * (1454 / 22) ^ n * (inverseCoefSum a k * inverseCoefSum b k) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : (727 / 22 + 727 / 22 : ℝ) = 1454 / 22 := by norm_num
  unfold inverseCoefSum
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ml _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ml' _ ↦ ?_
  rw [inverseTermWeight_inl, inverseTermWeight_inl, inverseTermRate_inl, inverseTermRate_inl,
    hr]
  linear_combination (484 * |tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2| *
    |tableCoeffs inverseTableLayout inverseTableRow b k ml'.1 ml'.2| * (1454 / 22) ^ n) * h2

/-- **The pairs of a table coefficient and a term of `Q ψ̄`**: their part of the sum of the
weights is at most `704 √2 S^a_k A_b` times the budget of the mixed pairs. -/
theorem sum_tableTerm_qTerm_le (a b : Fin 18) (k : Fin 3) (n : ℕ) :
    ∑ ml : Fin (300 + 1) × Fin 150, ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
      inverseTermWeight a k (Sum.inl ml) * inverseTermWeight b k (Sum.inr p) *
        (inverseTermRate (Sum.inl ml) + inverseTermRate (Sum.inr p)) ^ n ≤
      704 * √2 * inverseCoefSum a k * (evenPsiAmplitude b * inverseCrossWeight n) := by
  have hterm (ml : Fin (300 + 1) × Fin 150) (p : Fin 300 × Fin 3 × Fin 1257 × Fin 150) :
      inverseTermWeight a k (Sum.inl ml) * inverseTermWeight b k (Sum.inr p) *
        (inverseTermRate (Sum.inl ml) + inverseTermRate (Sum.inr p)) ^ n ≤
      704 * √2 * |tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2| *
        (evenPsiTermWeight b k p * inverseCrossRate n p.1) := by
    have hG : 0 ≤ evenPsiTermWeight b k p := compensation.gramTermWeight_nonneg _ _ _ _ k p
    have hρ := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) (evenMode p.2.2.1).degree
      (evenRoot p.2.2.1)
    have hρ' := evenRate_le p.2.2.1
    have hμ : (0 : ℝ) ≤ (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64 := by positivity
    have hpow : (727 / 22 + (1 / 32 +
        (basisRadialRate 32 (evenMode p.2.2.1).degree (evenRoot p.2.2.1) +
          (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64))) ^ n ≤ inverseCrossRate n p.1 := by
      unfold inverseCrossRate
      exact pow_le_pow_left₀ (by linarith) (by linarith) n
    rw [inverseTermWeight_inl, inverseTermWeight_inr, inverseTermRate_inl, inverseTermRate_inr]
    calc 22 * |tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2| * √2 *
          (32 * evenPsiTermWeight b k p) *
          (727 / 22 + (1 / 32 +
            (basisRadialRate 32 (evenMode p.2.2.1).degree (evenRoot p.2.2.1) +
              (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64))) ^ n
        ≤ 22 * |tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2| * √2 *
          (32 * evenPsiTermWeight b k p) * inverseCrossRate n p.1 :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
            (abs_nonneg _)) (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) hG))
      _ = 704 * √2 * |tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2| *
          (evenPsiTermWeight b k p * inverseCrossRate n p.1) := by ring
  have hsum : ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
      evenPsiTermWeight b k p * inverseCrossRate n p.1 ≤
      evenPsiAmplitude b * inverseCrossWeight n :=
    sum_mul_weight_le (evenPsiTermWeight b k) (inverseCrossRate n)
      (fun m : Fin 300 ↦ tableBudget gramTable m) (inverseCrossRate_nonneg n)
      fun m ↦ compensation.sum_gramTermWeight_le _ _ _ _ gramBudgets_compensation.row k m
  calc ∑ ml : Fin (300 + 1) × Fin 150, ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
        inverseTermWeight a k (Sum.inl ml) * inverseTermWeight b k (Sum.inr p) *
          (inverseTermRate (Sum.inl ml) + inverseTermRate (Sum.inr p)) ^ n
      ≤ ∑ ml : Fin (300 + 1) × Fin 150, ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
        704 * √2 * |tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2| *
          (evenPsiTermWeight b k p * inverseCrossRate n p.1) :=
        Finset.sum_le_sum fun ml _ ↦ Finset.sum_le_sum fun p _ ↦ hterm ml p
    _ = 704 * √2 * (inverseCoefSum a k * ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
        evenPsiTermWeight b k p * inverseCrossRate n p.1) := by
        unfold inverseCoefSum
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ml _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        ring
    _ ≤ 704 * √2 * (inverseCoefSum a k * (evenPsiAmplitude b * inverseCrossWeight n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum (inverseCoefSum_nonneg a k))
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = 704 * √2 * inverseCoefSum a k * (evenPsiAmplitude b * inverseCrossWeight n) := by ring

/-- **The pairs of a term of `Q ψ̄` and a table coefficient**: the bound of
`sum_tableTerm_qTerm_le` with the two fields exchanged. -/
theorem sum_qTerm_tableTerm_le (a b : Fin 18) (k : Fin 3) (n : ℕ) :
    ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150, ∑ ml : Fin (300 + 1) × Fin 150,
      inverseTermWeight a k (Sum.inr p) * inverseTermWeight b k (Sum.inl ml) *
        (inverseTermRate (Sum.inr p) + inverseTermRate (Sum.inl ml)) ^ n ≤
      704 * √2 * inverseCoefSum b k * (evenPsiAmplitude a * inverseCrossWeight n) := by
  have h := sum_tableTerm_qTerm_le b a k n
  rw [Finset.sum_comm]
  refine le_of_eq_of_le ?_ h
  refine Finset.sum_congr rfl fun ml _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [add_comm (inverseTermRate (Sum.inr p)) (inverseTermRate (Sum.inl ml))]
  ring

/-- **The pairs of two terms of `Q ψ̄`**, over the three frame components: their part of the sum
of the weights is at most `3 · 32² A_a A_b` times the double sum of the Gram integrand. -/
theorem sum_qTerm_qTerm_le (a b : Fin 18) (n : ℕ) :
    ∑ k : Fin 3, ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
      ∑ p' : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
        inverseTermWeight a k (Sum.inr p) * inverseTermWeight b k (Sum.inr p') *
          (inverseTermRate (Sum.inr p) + inverseTermRate (Sum.inr p')) ^ n ≤
      32 ^ 2 * (3 * (evenPsiAmplitude a * evenPsiAmplitude b) * inverseGramWeight n) := by
  have hterm (k : Fin 3) (p p' : Fin 300 × Fin 3 × Fin 1257 × Fin 150) :
      inverseTermWeight a k (Sum.inr p) * inverseTermWeight b k (Sum.inr p') *
        (inverseTermRate (Sum.inr p) + inverseTermRate (Sum.inr p')) ^ n ≤
      32 ^ 2 * (evenPsiTermWeight a k p * evenPsiTermWeight b k p' *
        inverseGramRate n p.1 p'.1) := by
    have hG : 0 ≤ evenPsiTermWeight a k p := compensation.gramTermWeight_nonneg _ _ _ _ k p
    have hG' : 0 ≤ evenPsiTermWeight b k p' := compensation.gramTermWeight_nonneg _ _ _ _ k p'
    have hρ := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) (evenMode p.2.2.1).degree
      (evenRoot p.2.2.1)
    have hρ' := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) (evenMode p'.2.2.1).degree
      (evenRoot p'.2.2.1)
    have hR := evenMode_rate_add_le p.2.2.1 p'.2.2.1
    have hμ : (0 : ℝ) ≤ (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64 := by positivity
    have hμ' : (0 : ℝ) ≤ (2 * ((p'.1 : ℕ) : ℝ) + 2) * π / 64 := by positivity
    have hpow : (1 / 32 + (basisRadialRate 32 (evenMode p.2.2.1).degree (evenRoot p.2.2.1) +
          (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64) +
        (1 / 32 + (basisRadialRate 32 (evenMode p'.2.2.1).degree (evenRoot p'.2.2.1) +
          (2 * ((p'.1 : ℕ) : ℝ) + 2) * π / 64))) ^ n ≤ inverseGramRate n p.1 p'.1 := by
      unfold inverseGramRate
      exact pow_le_pow_left₀ (by linarith) (by linarith) n
    rw [inverseTermWeight_inr, inverseTermWeight_inr, inverseTermRate_inr, inverseTermRate_inr]
    calc 32 * evenPsiTermWeight a k p * (32 * evenPsiTermWeight b k p') *
          (1 / 32 + (basisRadialRate 32 (evenMode p.2.2.1).degree (evenRoot p.2.2.1) +
              (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64) +
            (1 / 32 + (basisRadialRate 32 (evenMode p'.2.2.1).degree (evenRoot p'.2.2.1) +
              (2 * ((p'.1 : ℕ) : ℝ) + 2) * π / 64))) ^ n
        ≤ 32 * evenPsiTermWeight a k p * (32 * evenPsiTermWeight b k p') *
          inverseGramRate n p.1 p'.1 :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg (by norm_num) hG)
            (mul_nonneg (by norm_num) hG'))
      _ = 32 ^ 2 * (evenPsiTermWeight a k p * evenPsiTermWeight b k p' *
          inverseGramRate n p.1 p'.1) := by ring
  have hsum := sum_sum_sum_weight_le (evenPsiTermWeight a) (evenPsiTermWeight b)
    (inverseGramRate n) (fun m : Fin 300 ↦ tableBudget gramTable m)
    (fun k p ↦ compensation.gramTermWeight_nonneg _ _ _ _ k p)
    (fun k p ↦ compensation.gramTermWeight_nonneg _ _ _ _ k p) (inverseGramRate_nonneg n)
    (fun k m ↦ compensation.sum_gramTermWeight_le _ _ _ _ gramBudgets_compensation.row k m)
    (fun k m ↦ compensation.sum_gramTermWeight_le _ _ _ _ gramBudgets_compensation.row k m)
  calc ∑ k : Fin 3, ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
        ∑ p' : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
          inverseTermWeight a k (Sum.inr p) * inverseTermWeight b k (Sum.inr p') *
            (inverseTermRate (Sum.inr p) + inverseTermRate (Sum.inr p')) ^ n
      ≤ ∑ k : Fin 3, ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
        ∑ p' : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
          32 ^ 2 * (evenPsiTermWeight a k p * evenPsiTermWeight b k p' *
            inverseGramRate n p.1 p'.1) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun p _ ↦
          Finset.sum_le_sum fun p' _ ↦ hterm k p p'
    _ = 32 ^ 2 * ∑ k : Fin 3, ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
        ∑ p' : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
          evenPsiTermWeight a k p * evenPsiTermWeight b k p' * inverseGramRate n p.1 p'.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ 32 ^ 2 * (3 * (evenPsiAmplitude a * evenPsiAmplitude b) * inverseGramWeight n) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)

/-! ### The bound of the finite sum -/

/-- **The finite sum in the derivative bounds of the radial function, from the budgets.** For
every `n`, `inverseRadialBound a b n` is at most the sum over the three frame components of

`968 (1454 / 22) ^ n S^a_k S^b_k + 704 √2 (S^a_k A_b + S^b_k A_a) W_n`

plus `32² · 3 A_a A_b K_n`, with the sums `S^c_k = inverseCoefSum c k` of the coefficients of
the stored table, the amplitudes `A_c` of the eigenfunctions, the budget
`W_n = inverseCrossWeight n` of the mixed pairs and the double sum `K_n = inverseGramWeight n`
of the Gram integrand. -/
theorem inverseRadialBound_le (a b : Fin 18) (n : ℕ) :
    inverseRadialBound a b n ≤
      ∑ k : Fin 3, (968 * (1454 / 22) ^ n * (inverseCoefSum a k * inverseCoefSum b k) +
          704 * √2 * inverseCoefSum a k * (evenPsiAmplitude b * inverseCrossWeight n) +
          704 * √2 * inverseCoefSum b k * (evenPsiAmplitude a * inverseCrossWeight n)) +
        32 ^ 2 * (3 * (evenPsiAmplitude a * evenPsiAmplitude b) * inverseGramWeight n) := by
  have hk (k : Fin 3) : ∑ s : InverseTerm, ∑ t : InverseTerm,
      inverseTermWeight a k s * inverseTermWeight b k t *
        (inverseTermRate s + inverseTermRate t) ^ n ≤
      968 * (1454 / 22) ^ n * (inverseCoefSum a k * inverseCoefSum b k) +
          704 * √2 * inverseCoefSum a k * (evenPsiAmplitude b * inverseCrossWeight n) +
          704 * √2 * inverseCoefSum b k * (evenPsiAmplitude a * inverseCrossWeight n) +
        ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
          ∑ p' : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
            inverseTermWeight a k (Sum.inr p) * inverseTermWeight b k (Sum.inr p') *
              (inverseTermRate (Sum.inr p) + inverseTermRate (Sum.inr p')) ^ n := by
    rw [sum_sum_sumType]
    have h1 := sum_tableTerm_tableTerm_eq a b k n
    have h2 := sum_tableTerm_qTerm_le a b k n
    have h3 := sum_qTerm_tableTerm_le a b k n
    linarith
  refine (inverseRadialBound_le_weights a b n).trans ?_
  refine (Finset.sum_le_sum fun k _ ↦ hk k).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl (sum_qTerm_qTerm_le a b n)

/-- **The finite sum from bounds of the three kinds of budgets.** If the sums of the absolute
values of the coefficients of the tables of the two fields are at most `S` in every component,
the budget of the mixed pairs of order `n` is at most `W` and the double sum of the Gram
integrand of order `n` is at most `K`, then

`inverseRadialBound a b n ≤ 3 (968 (1454 / 22) ^ n S² + 2 · 704 √2 S · 4500 W) + 32² · 3 · 4500² K`.

The amplitudes of the eigenfunctions are at most `4500` (`evenPsi_gramAmplitude_le`). -/
theorem inverseRadialBound_le_of_budgets (a b : Fin 18) {n : ℕ} {S W K : ℝ}
    (hSa : ∀ k, inverseCoefSum a k ≤ S) (hSb : ∀ k, inverseCoefSum b k ≤ S)
    (hW : inverseCrossWeight n ≤ W) (hK : inverseGramWeight n ≤ K) :
    inverseRadialBound a b n ≤
      3 * (968 * (1454 / 22) ^ n * (S * S) + 2 * (704 * √2 * S * (4500 * W))) +
        32 ^ 2 * (3 * (4500 * 4500) * K) := by
  have hS0 : 0 ≤ S := (inverseCoefSum_nonneg a 0).trans (hSa 0)
  have hAa := evenPsi_gramAmplitude_le a
  have hAb := evenPsi_gramAmplitude_le b
  have hAa0 : 0 ≤ evenPsiAmplitude a := gramAmplitude_nonneg _ _ _ _
  have hAb0 : 0 ≤ evenPsiAmplitude b := gramAmplitude_nonneg _ _ _ _
  have hs2 : 0 ≤ 704 * √2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hK0 := inverseGramWeight_nonneg n
  have hk (k : Fin 3) :
      968 * (1454 / 22) ^ n * (inverseCoefSum a k * inverseCoefSum b k) +
          704 * √2 * inverseCoefSum a k * (evenPsiAmplitude b * inverseCrossWeight n) +
          704 * √2 * inverseCoefSum b k * (evenPsiAmplitude a * inverseCrossWeight n) ≤
        968 * (1454 / 22) ^ n * (S * S) + 2 * (704 * √2 * S * (4500 * W)) := by
    have h1 : 968 * (1454 / 22 : ℝ) ^ n * (inverseCoefSum a k * inverseCoefSum b k) ≤
        968 * (1454 / 22) ^ n * (S * S) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hSa k) (hSb k) (inverseCoefSum_nonneg b k) hS0) (by positivity)
    have h2 : 704 * √2 * inverseCoefSum a k * (evenPsiAmplitude b * inverseCrossWeight n) ≤
        704 * √2 * S * (4500 * W) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hSa k) hs2)
        (mul_le_mul hAb hW (inverseCrossWeight_nonneg n) (by norm_num))
        (mul_nonneg hAb0 (inverseCrossWeight_nonneg n)) (mul_nonneg hs2 hS0)
    have h3 : 704 * √2 * inverseCoefSum b k * (evenPsiAmplitude a * inverseCrossWeight n) ≤
        704 * √2 * S * (4500 * W) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hSb k) hs2)
        (mul_le_mul hAa hW (inverseCrossWeight_nonneg n) (by norm_num))
        (mul_nonneg hAa0 (inverseCrossWeight_nonneg n)) (mul_nonneg hs2 hS0)
    linarith
  have hQ : 32 ^ 2 * (3 * (evenPsiAmplitude a * evenPsiAmplitude b) * inverseGramWeight n) ≤
      32 ^ 2 * (3 * (4500 * 4500) * K) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hAa hAb hAb0 (by norm_num))
        (by norm_num)) hK hK0 (by norm_num)) (by norm_num)
  have hsum : ∑ k : Fin 3,
      (968 * (1454 / 22) ^ n * (inverseCoefSum a k * inverseCoefSum b k) +
        704 * √2 * inverseCoefSum a k * (evenPsiAmplitude b * inverseCrossWeight n) +
        704 * √2 * inverseCoefSum b k * (evenPsiAmplitude a * inverseCrossWeight n)) ≤
      ∑ _k : Fin 3, (968 * (1454 / 22) ^ n * (S * S) + 2 * (704 * √2 * S * (4500 * W))) :=
    Finset.sum_le_sum fun k _ ↦ hk k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  exact (inverseRadialBound_le a b n).trans (add_le_add hsum hQ)

end NavierStokes.Nonuniqueness.Exact.November
