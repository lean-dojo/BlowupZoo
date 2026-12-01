/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ThresholdSelection.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Schedule.Growth
public import Euler.Torus.Schedule.InductionBudget

/-!
# The threshold function of the schedule and the constants of a step

From finitely many tables `cost` of constants we build the threshold
`B s = fixedOrderThreshold b cost s`, the larger of `exp (4 K(s + 1)³)` and the sum of the
`|cost k m p|` with `m, p ≤ 7 K(s)`. `TorusEuler.exists_frequencySchedule_with_fixedOrderCosts`
gives, for `b ≥ 1` and `freq 0 ≥ B 1`, a schedule for `B` with `|cost k m p| ≤ freq i` for
`m, p ≤ 7 K(q (i + 2))`. Here `K = frequencyExponent b`, and
`Euler.Torus.Induction.ParameterSelection` turns the schedule into the parameters of the induction.

## Motivation

Which function `B` does the schedule use, and how do the constants of the estimates enter the
choice of the frequencies? Subsection 1.5 of the paper asks for a nondecreasing function `B` on
the positive integers such that `B(s)` bounds the fixed-order constants at all orders and
depths at most `7 K(s)` and `log B(s) ≥ 4 K(s+1)³`, see (1.13). The orders are chosen by (1.14)
so that `B(q_{j+1}) ≤ λ_{j-1}`: at step `j` every constant in use is at most the frequency
`μ = λ_{j-1}` of the parent. Subsection 7.1 derives (7.8), `B(q_{j+1}) D^b ≤ μ^{10b} ≤ λ^(1/32)`
with `D = μ⁹` and `λ = μ^{K_j}`, and item 4 of the proof of Theorem 7.1 uses it for (7.11) and
proves the tail bound (7.12). This module defines such a function `B` for every finite family
of tables of constants, gives the schedule for it, and proves (7.8) and (7.12). These are the
fixed-order thresholds of (1.13) and their use in the estimates of a step in §7.

## The idea

Take a finite family of tables `c_k(m, p)` of real constants, indexed by an order `m` and a
depth `p`, and put

  `B(s) = max ( exp(4 K(s+1)³), ∑_k ∑_{m, p ≤ 7K(s)} |c_k(m, p)| )`.

The first entry gives the floor (1.13) and makes `B` positive. The second is a sum of
nonnegative terms that contains `|c_k(m, p)|` for all `m, p ≤ 7 K(s)`, so it bounds each of
them. Both entries do not decrease in `s`, because `K` does not. The schedule of Lemma 1.3
exists for this `B`, and the maximum in (1.14) gives `B(q_{i+2}) ≤ λ_i`. So every constant of
order and depth at most `7 K(q_{i+2})` is at most `λ_i`. The two absorptions compare exponents:
`B D^b ≤ μ · μ^{9b} ≤ μ^{10b}`, and `10 b ≤ K/32` because `K ≥ 320 b`; for the tail, `9μ ≤ λ`
and `15 - 6K ≤ -5K`.

## Main results

Here `K = frequencyExponent b`, and `cost k m p` is the entry of the table `k` at the order `m`
and the depth `p`.

* **definition** `TorusEuler.fixedOrderThreshold`: the function `B` above.
* **lemma** `TorusEuler.fixedOrderThreshold_mono`, `TorusEuler.fixedOrderThreshold_log_floor` and
  `TorusEuler.abs_fixedOrderCost_le_threshold`: for every finite family of tables, `B` is
  nondecreasing, `4 K(s+1)³ ≤ log B(s)`, and `|cost k m p| ≤ B(s)` for all `m, p ≤ 7 K(s)`.
* **construction** `TorusEuler.exists_frequencySchedule_with_fixedOrderCosts`: for `b ≥ 1`, a
  finite family of tables and `N ≥ B(1)`, there are sequences `q` and `freq` that satisfy (1.14)
  for this `B` with `freq 0 = N`, tend to infinity, satisfy the order steps and (1.15), and
  satisfy `|cost k m p| ≤ freq i` for all `i` and all `m, p ≤ 7 K(q (i + 2))`.
* **family** `TorusEuler.frequencySchedule_step_constant_budget`: for `b ≥ 1`, `μ ≥ 1` and
  `B ≤ μ`, with `D = μ⁹` and `freq = μ^K(q)`: `B D^b ≤ μ^(10b)`, `μ^(10b) ≤ freq^(1/32)` and
  `B D^b μ ≤ freq^(1/16)`. The first two are (7.8).

## Relations

The schedule comes from `exists_frequencySchedule_satisfying_slow_orders`
(`Euler.Torus.Schedule.Growth`), applied to the threshold function.

`InductiveEulerParameters.exists_of_fixedOrderCosts` (`Euler.Torus.Induction.ParameterSelection`)
turns the schedule into the parameters of the induction, and
`Euler.Torus.Induction.StepNumericalBudgets` uses `abs_fixedOrderCost_le_threshold` and
`frequencySchedule_step_constant_budget` for the numerical inequalities of a step.
`fixedOrderThreshold_mono` is used where a theorem names a nondecreasing threshold function, in
`Euler.Torus.Induction.ScheduledConstruction` and `Euler.Torus.Terminal.AuxiliaryAssembly`. The
inequality (7.12) for the Fourier tail of the cutoff is `frequencySchedule_tail_absorption`
(`Euler.Torus.Schedule.FrequencyLattice`).

## What stays open

The tables are arbitrary here. Which constants of the estimates of a step form the tables, and
that they are fixed before the schedule is chosen, is the content of
`Euler.Torus.Induction.UniformStageEstimates`. The paper leaves `B` unspecified; here it is the
explicit function above, and the schedule is stated for it alone.
-/

@[expose] public section

namespace TorusEuler

open scoped BigOperators

/-- The sum of the absolute values of all entries `cost k m p` of a finite family of tables whose
order `m` and depth `p` are at most `7 * frequencyExponent b s`. -/
noncomputable def fixedOrderCostSum {ι : Type*} [Fintype ι]
    (b : ℕ) (cost : ι → ℕ → ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ k : ι, ∑ m ∈ Finset.range (7 * frequencyExponent b s + 1),
    ∑ p ∈ Finset.range (7 * frequencyExponent b s + 1), |cost k m p|

/-- A positive majorant for a finite family of order- and depth-dependent
constants, with the logarithmic floor of (1.13). It is
`B(s) = max (exp (4 * K(s + 1) ^ 3)) (fixedOrderCostSum b cost s)`, with
`K = frequencyExponent b`. This is the function `B` of Subsection 1.5 of the paper for the
constants in the tables `cost`; the schedule of the construction is (1.14) with this threshold
function. -/
noncomputable def fixedOrderThreshold {ι : Type*} [Fintype ι]
    (b : ℕ) (cost : ι → ℕ → ℕ → ℝ) (s : ℕ) : ℝ :=
  max (Real.exp (4 * (frequencyExponent b (s + 1) : ℝ) ^ 3)) (fixedOrderCostSum b cost s)

/-- The threshold function is positive at every order. -/
theorem fixedOrderThreshold_pos {ι : Type*} [Fintype ι]
    (b : ℕ) (cost : ι → ℕ → ℕ → ℝ) (s : ℕ) : 0 < fixedOrderThreshold b cost s :=
  (Real.exp_pos _).trans_le (le_max_left _ _)

/-- The threshold function satisfies the floor (1.13) of the paper: at every order `s`,
`4 * K(s + 1) ^ 3 ≤ log (B(s))`, with `K = frequencyExponent b`. The bound (1.15) for the gains
needs this. It holds because `B(s) ≥ exp (4 * K(s + 1) ^ 3)` by definition. -/
theorem fixedOrderThreshold_log_floor {ι : Type*} [Fintype ι]
    (b : ℕ) (cost : ι → ℕ → ℕ → ℝ) (s : ℕ) :
    4 * (frequencyExponent b (s + 1) : ℝ) ^ 3 ≤ Real.log (fixedOrderThreshold b cost s) := by
  have h := Real.log_le_log (Real.exp_pos (4 * (frequencyExponent b (s + 1) : ℝ) ^ 3))
    (show Real.exp (4 * (frequencyExponent b (s + 1) : ℝ) ^ 3) ≤ fixedOrderThreshold b cost s
      from le_max_left _ _)
  rwa [Real.log_exp] at h

/-- The threshold function is nondecreasing in the order, as the paper asks of `B` in
Subsection 1.5. Theorems that name a nondecreasing threshold function, such as the auxiliary
theorem on terminal smoothness, use this. The proof: both entries of the maximum are
nondecreasing, because the exponent `K` is and the sum runs over a larger range of orders and
depths. -/
theorem fixedOrderThreshold_mono {ι : Type*} [Fintype ι]
    (b : ℕ) (cost : ι → ℕ → ℕ → ℝ) : Monotone (fixedOrderThreshold b cost) := by
  intro s t hst
  have hK := frequencyExponent_mono b hst
  have hR : Finset.range (7 * frequencyExponent b s + 1) ⊆
      Finset.range (7 * frequencyExponent b t + 1) :=
    Finset.range_mono (by omega)
  have hK' : (frequencyExponent b (s + 1) : ℝ) ≤ frequencyExponent b (t + 1) := by
    exact_mod_cast frequencyExponent_mono b (Nat.add_le_add_right hst 1)
  refine max_le_max (Real.exp_le_exp.mpr ?_) ?_
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK' 3) (by norm_num)
  · unfold fixedOrderCostSum
    apply Finset.sum_le_sum
    intro k _
    calc
      _ ≤ ∑ m ∈ Finset.range (7 * frequencyExponent b s + 1),
          ∑ p ∈ Finset.range (7 * frequencyExponent b t + 1), |cost k m p| := by
        exact Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => abs_nonneg _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hR fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- All constants at differentiation order and expansion depth at most `7K(s)`
are bounded simultaneously, including the order-zero estimates. For every table `k` of the
family and all `m, p ≤ 7 * frequencyExponent b s`, `|cost k m p| ≤ B(s)`, where `B` is
`fixedOrderThreshold b cost`. With `B(q_{j+1}) ≤ λ_{j-1}` from the schedule this is the statement
of Subsection 7.1 of the paper that `B(q_{j+1})` bounds all constants of step `j`. The proof:
the entry is one term of the sum in the definition of `B`. -/
theorem abs_fixedOrderCost_le_threshold {ι : Type*} [Fintype ι]
    (b : ℕ) (cost : ι → ℕ → ℕ → ℝ) (k : ι) {s m p : ℕ}
    (hm : m ≤ 7 * frequencyExponent b s) (hp : p ≤ 7 * frequencyExponent b s) :
    |cost k m p| ≤ fixedOrderThreshold b cost s := by
  let range := Finset.range (7 * frequencyExponent b s + 1)
  have hm' : m ∈ range := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  have hp' : p ∈ range := Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
  calc
    _ ≤ ∑ r ∈ range, |cost k m r| :=
      Finset.single_le_sum (fun r _ => abs_nonneg (cost k m r)) hp'
    _ ≤ ∑ n ∈ range, ∑ r ∈ range, |cost k n r| :=
      Finset.single_le_sum (fun n _ => Finset.sum_nonneg fun r _ => abs_nonneg (cost k n r)) hm'
    _ ≤ fixedOrderCostSum b cost s :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun n _ =>
        Finset.sum_nonneg fun r _ => abs_nonneg (cost j n r)) (Finset.mem_univ k)
    _ ≤ _ := le_max_right _ _

open Filter in
/-- The schedule of Appendix C with the explicit thresholds (1.13), including
simultaneous domination of all fixed-order costs by the current base frequency. Let `b ≥ 1`, let
`cost` be a finite family of tables with threshold function `B = fixedOrderThreshold b cost`,
and let `N ≥ B 1`. Then there are sequences `q` and `freq` with `q 1 = 1`, `freq 0 = N`, the
recurrence `freq (i + 1) = freq i ^ K(q (i + 1))` and `q (i + 2)` the greatest `s` with
`1 ≤ s ≤ q (i + 1) + 1` and `B s ≤ freq i`. Both sequences tend to infinity, and for all `i`,
`q (i + 1) ≤ q (i + 2) ≤ q (i + 1) + 1`, `4 * log (freq (i + 3)) ≤ (log (freq i)) ^ 2`, and
`|cost k m p| ≤ freq i` for every table `k` and all `m, p ≤ 7 * K(q (i + 2))`.

This is the schedule (1.14) of the paper with all conclusions of Lemma 1.3, for one concrete
`B`, together with the fact that the constants of step `i + 1` are at most the frequency of its
parent. The parameters of the induction are built from it. It is
`exists_frequencySchedule_satisfying_slow_orders` for this `B`; the last clause follows from
`B (q (i + 2)) ≤ freq i` and `abs_fixedOrderCost_le_threshold`. -/
theorem exists_frequencySchedule_with_fixedOrderCosts {ι : Type*} [Fintype ι]
    (b : ℕ) (cost : ι → ℕ → ℕ → ℝ) (N : ℝ)
    (hb : 1 ≤ b) (hN : fixedOrderThreshold b cost 1 ≤ N) :
    ∃ (q : ℕ → ℕ) (freq : ℕ → ℝ),
      q 1 = 1 ∧ freq 0 = N ∧
      (∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))) ∧
      (∀ i, IsGreatest
        {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ fixedOrderThreshold b cost s ≤ freq i} (q (i + 2))) ∧
      Tendsto freq atTop atTop ∧ Tendsto q atTop atTop ∧
      (∀ i, q (i + 1) ≤ q (i + 2) ∧ q (i + 2) ≤ q (i + 1) + 1) ∧
      (∀ i, 4 * Real.log (freq (i + 3)) ≤ (Real.log (freq i)) ^ 2) ∧
      ∀ i k m p, m ≤ 7 * frequencyExponent b (q (i + 2)) →
        p ≤ 7 * frequencyExponent b (q (i + 2)) → |cost k m p| ≤ freq i := by
  obtain ⟨q, freq, hq, hf, hFreq, hMax, hGrow, hOrders, hSteps, hLog⟩ :=
    exists_frequencySchedule_satisfying_slow_orders b (fixedOrderThreshold b cost) N hb hN
      (fun s _ => fixedOrderThreshold_pos b cost s)
      (fun s _ => fixedOrderThreshold_log_floor b cost s)
  exact ⟨q, freq, hq, hf, hFreq, hMax, hGrow, hOrders, hSteps, hLog,
    fun i k _ _ hm hp => (abs_fixedOrderCost_le_threshold b cost k hm hp).trans (hMax i).1.2.2⟩

/-- The step constant is absorbed at the powers used in (7.8) and (7.11). For `b ≥ 1`, `μ ≥ 1`
and `B ≤ μ`, with `D = μ ^ 9` and `freq = μ ^ frequencyExponent b q`, one has
`B * D ^ b ≤ μ ^ (10 * b)`, `μ ^ (10 * b) ≤ freq ^ (1/32)` and `(B * D ^ b) * μ ≤ freq ^ (1/16)`.
The first two are (7.8) of the paper, `B(q_{j+1}) D^b ≤ μ^{10b} ≤ λ^(1/32)`, which gives the
smallness (5.43) of the step constant. The third is the bound `C_step μ ≤ λ^(1/16)` used for
(7.11). The proof compares exponents of `μ`, with `K(q) ≥ 320 * b`. -/
theorem frequencySchedule_step_constant_budget {μ B : ℝ} {b q : ℕ}
    (hb : 1 ≤ b) (hμ : 1 ≤ μ) (hB : B ≤ μ) :
    let D := μ ^ 9
    let freq := μ ^ frequencyExponent b q
    B * D ^ b ≤ μ ^ (10 * b) ∧
      μ ^ (10 * b) ≤ freq ^ (1 / 32 : ℝ) ∧
      (B * D ^ b) * μ ≤ freq ^ (1 / 16 : ℝ) := by
  have hbase : B * (μ ^ 9) ^ b ≤ μ ^ (10 * b) := by
    calc
      _ ≤ μ * (μ ^ 9) ^ b := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = μ ^ (1 + 9 * b) := by rw [pow_add μ 1, pow_one, pow_mul μ 9]
      _ ≤ _ := pow_le_pow_right₀ hμ (by omega)
  have hexp : 10 * b ≤ ((frequencyExponent b q : ℕ) : ℝ) * (1 / 32 : ℝ) := by
    unfold frequencyExponent
    push_cast
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ b by positivity) (show (0 : ℝ) ≤ q by positivity)]
  have hfreq : μ ^ (10 * b) ≤ (μ ^ frequencyExponent b q) ^ (1 / 32 : ℝ) := by
    rw [← Real.rpow_natCast μ (10 * b), ← Real.rpow_natCast μ (frequencyExponent b q),
      ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hμ (by push_cast; exact hexp)
  refine ⟨hbase, hfreq, ?_⟩
  calc
    _ ≤ μ ^ (10 * b) * μ := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = μ ^ (10 * b + 1) := (pow_succ μ _).symm
    _ ≤ μ ^ (20 * b) := pow_le_pow_right₀ hμ (by omega)
    _ ≤ _ := by
      rw [← Real.rpow_natCast μ (20 * b), ← Real.rpow_natCast μ (frequencyExponent b q),
        ← Real.rpow_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le hμ
      push_cast
      linarith

end TorusEuler
