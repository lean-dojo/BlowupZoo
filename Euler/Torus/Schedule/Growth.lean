/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ScheduleGrowth.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Schedule.Existence
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The frequencies and the orders of the schedule tend to infinity: Lemma 1.3

The frequencies grow at least geometrically, so they pass every threshold, and each time the order
goes up. `TorusEuler.exists_frequencySchedule_satisfying_slow_orders` says: if `b ≥ 1`, `B s > 0`
and `4 (frequencyExponent b (s + 1))³ ≤ log (B s)` for `s ≥ 1`, then every `N ≥ B 1` is the first
frequency of a schedule whose frequencies and orders tend to infinity. The schedule also satisfies
`4 log (freq (i + 3)) ≤ (log (freq i))²`. `Euler.Torus.Schedule.ThresholdSelection` applies it to
the threshold function of the construction.

## Motivation

Do the orders `q_j` of the schedule tend to infinity? The limit of the construction is smooth
only if they do, because step `j` changes the velocity on earlier times by a small amount in
`C^m` for `m ≤ q_j` only. Lemma 1.3 of the paper states that the orders tend to infinity,
together with the order steps and the bound (1.15). Appendix C proves it: the frequencies tend
to infinity because `N > 1` and `K_j ≥ 2`, so they pass every threshold `B(s)`, and each time
the order goes up. This module proves the two limits and then collects a schedule with all the
conclusions of Lemma 1.3.

## The idea

Every exponent `K` is at least two and the frequencies do not decrease, so
`λ_{i+1} ≥ λ_i² ≥ λ₀^i λ₀`. Hence `λ_i ≥ λ₀^i`, which tends to infinity when `λ₀ > 1`. The orders
are nondecreasing integers. Suppose that the order has reached the value `s`. Some frequency
exceeds `B(s + 1)`. At that index either the order is already above `s`, or it equals `s`, the
threshold of `s + 1` has been reached, and the order goes up at the next index. By induction on
`s` the orders exceed every bound. For the last theorem, the floor (1.13) gives `log B(1) > 0`,
so `N ≥ B(1) > 1`, and the existence theorem, the two limits, the order steps and (1.15) apply
to the sequences that it constructs.

## Main results

The indices are those of `Euler.Torus.Schedule.FrequencySchedule`: `freq i = λ_i` and
`q (i + 1) = q_{i+1}`.

* **family** `TorusEuler.frequencySchedule_frequency_tendsto_atTop`: for `b ≥ 1`, `freq 0 > 1`
  and the recurrence `freq (i + 1) = freq i ^ K(q (i + 1))`, the frequencies tend to infinity.
* **family** `TorusEuler.frequencySchedule_order_tendsto_atTop`: for `q 1 = 1`, `B 1 ≤ freq 0`,
  frequencies that do not decrease and tend to infinity, and `q (i + 2)` the greatest `s` with
  `1 ≤ s ≤ q (i + 1) + 1` and `B s ≤ freq i`, the orders tend to infinity.
* **construction** `TorusEuler.exists_frequencySchedule_satisfying_slow_orders`: for `b ≥ 1`, a
  function `B` with `B s > 0` and `4 K(s + 1)³ ≤ log (B s)` for `s ≥ 1`, and `N ≥ B 1`, there are
  sequences `q` and `freq` that satisfy (1.14) with `freq 0 = N`, tend to infinity, and satisfy
  `q (i + 1) ≤ q (i + 2) ≤ q (i + 1) + 1` and `4 log (freq (i + 3)) ≤ (log (freq i))²` for all `i`.

## Relations

The sequences come from `frequencySchedule_exists` (`Euler.Torus.Schedule.Existence`). The
order steps, the criterion for the order to go up and (1.15) are
`frequencySchedule_order_steps`, `frequencySchedule_order_advance_iff` and
`frequencySchedule_log_bound_of_maxima` (`Euler.Torus.Schedule.FrequencySchedule`).

`exists_frequencySchedule_with_fixedOrderCosts` (`Euler.Torus.Schedule.ThresholdSelection`) is the
last theorem for the threshold function of the construction. The two limits are used in
`Euler.Torus.Limit.InductiveStages`, where the orders must exceed every `m` for the
convergence in `C^m`, in `Euler.Torus.Terminal.ScheduleCosts`, and in the statement of Lemma 1.3
in the form of the paper, `paperLemma13_slowOrders`
(`Euler.Torus.Paper.ParameterAndLaunchStatements`).

## What stays open

No rate is proved for the growth of the orders, and none is needed: how slowly they grow
depends on `B`. The paper takes `B` nondecreasing; the theorems here do not use that. The
bound `freq i ≥ (freq 0)^i` is far from the true size of the frequencies and serves only for
the limit.
-/

@[expose] public section

namespace TorusEuler

open Filter

/-- The frequency recurrence (1.14) dominates a geometric progression. For `b ≥ 1`, `freq 0 > 1`
and `freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))` for all `i`, the frequencies tend to
infinity; the proof shows `freq i ≥ (freq 0) ^ i`. Appendix C of the paper uses this to see that
every threshold `B(s)` is reached. The proof: each exponent is at least two and the frequencies
do not decrease, so `freq (i + 1) ≥ (freq i) ^ 2 ≥ (freq 0) ^ i * freq 0`. -/
theorem frequencySchedule_frequency_tendsto_atTop (b : ℕ) (q : ℕ → ℕ) (freq : ℕ → ℝ)
    (hb : 1 ≤ b) (hInit : 1 < freq 0)
    (hFreq : ∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))) :
    Tendsto freq atTop atTop := by
  have hMono := frequencySchedule_frequency_mono b q freq hb hInit.le hFreq
  have hBase (i : ℕ) : freq 0 ≤ freq i := hMono (Nat.zero_le i)
  have hLower (i : ℕ) : freq 0 ^ i ≤ freq i := by
    induction i with
    | zero => simpa using hInit.le
    | succ i hi =>
      have hExponent : 2 ≤ frequencyExponent b (q (i + 1)) := by
        calc
          2 ≤ 320 * 1 * 1 := by decide
          _ ≤ frequencyExponent b (q (i + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 320 hb) (Nat.succ_pos _)
      calc
        freq 0 ^ (i + 1) = freq 0 ^ i * freq 0 := pow_succ _ _
        _ ≤ freq i * freq i :=
          mul_le_mul hi (hBase i) (by positivity) (zero_le_one.trans (hInit.le.trans (hBase i)))
        _ = freq i ^ 2 := (sq _).symm
        _ ≤ freq (i + 1) := by
          rw [hFreq]
          exact pow_le_pow_right₀ (hInit.le.trans (hBase i)) hExponent
  exact tendsto_atTop_mono hLower (tendsto_pow_atTop_atTop_of_one_lt hInit)

/-- Appendix C's order divergence. Once the order reaches a given value, the next
threshold is eventually met and the order can increase again. Let `q 1 = 1` and `B 1 ≤ freq 0`,
let `freq` be nondecreasing and tend to infinity, and let `q (i + 2)` be the greatest `s` with
`1 ≤ s ≤ q (i + 1) + 1` and `B s ≤ freq i`, for all `i`. Then the orders `q` tend to infinity.
This is the second statement of Lemma 1.3 of the paper. The limit of the construction is smooth
because of it, since step `j` is small in `C^m` only for `m ≤ q_j`. The proof is an induction on
the value `s`: if the order is at least `s` from some index on, take an index at which the
frequency exceeds `B (s + 1)`; if the order equals `s` there, it is `s + 1` at the next
index. -/
theorem frequencySchedule_order_tendsto_atTop (B freq : ℕ → ℝ) (q : ℕ → ℕ)
    (hqInit : q 1 = 1) (hInit : B 1 ≤ freq 0) (hFreqMono : Monotone freq)
    (hFreqGrowth : Tendsto freq atTop atTop)
    (hMax : ∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2))) :
    Tendsto q atTop atTop := by
  have hOrderMono : Monotone (fun i : ℕ => q (i + 1)) :=
    monotone_nat_of_le_succ fun i =>
      (frequencySchedule_order_steps B freq q hqInit hInit hFreqMono hMax i).1
  apply (tendsto_add_atTop_iff_nat 1).1
  apply hOrderMono.tendsto_atTop_atTop
  intro s
  induction s with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ s hs =>
    obtain ⟨i, hi⟩ := hs
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hFreqGrowth.eventually_ge_atTop (B (s + 1)))
    let j := max i k
    have hOrder : s ≤ q (j + 1) := hi.trans (hOrderMono (le_max_left i k))
    by_cases hReached : s + 1 ≤ q (j + 1)
    · exact ⟨j, hReached⟩
    have hCurrent : q (j + 1) = s := by omega
    have hThreshold : B (q (j + 1) + 1) ≤ freq j := by
      rw [hCurrent]
      exact hk j (le_max_right i k)
    have hAdvance := (frequencySchedule_order_advance_iff (hMax j)).2 hThreshold
    exact ⟨j + 1, by rw [hAdvance, hCurrent]⟩

/-- Equations (1.13)–(1.14) give a schedule satisfying all the conclusions of Lemma 1.3.
The infinite sequences use the paper's one-based order and zero-based frequency indices. Let
`b ≥ 1`, let `B s > 0` and `4 * K(s + 1) ^ 3 ≤ log (B s)` for all `s ≥ 1`, with
`K = frequencyExponent b`, and let `N ≥ B 1`. Then there are sequences `q` and `freq` with
`q 1 = 1`, `freq 0 = N`, the recurrence and the maxima of (1.14), such that `freq` and `q` tend
to infinity and, for all `i`, `q (i + 1) ≤ q (i + 2) ≤ q (i + 1) + 1` and
`4 * log (freq (i + 3)) ≤ (log (freq i)) ^ 2`. The last inequality is (1.15), since
`L_{j+1} = 4 log λ_{j+2}`.

The schedule of the construction, `exists_frequencySchedule_with_fixedOrderCosts`, is this
theorem for one threshold function `B`. The proof applies the earlier theorems to the sequences
of `frequencySchedule_exists`; the floor gives `B 1 > 1` and hence `N > 1`. -/
theorem exists_frequencySchedule_satisfying_slow_orders (b : ℕ) (B : ℕ → ℝ) (N : ℝ)
    (hb : 1 ≤ b) (hInit : B 1 ≤ N)
    (hBPos : ∀ s, 1 ≤ s → 0 < B s)
    (hFloor : ∀ s, 1 ≤ s →
      4 * (frequencyExponent b (s + 1) : ℝ) ^ 3 ≤ Real.log (B s)) :
    ∃ (q : ℕ → ℕ) (freq : ℕ → ℝ),
      q 1 = 1 ∧ freq 0 = N ∧
      (∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))) ∧
      (∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2))) ∧
      Tendsto freq atTop atTop ∧ Tendsto q atTop atTop ∧
      (∀ i, q (i + 1) ≤ q (i + 2) ∧ q (i + 2) ≤ q (i + 1) + 1) ∧
      (∀ i, 4 * Real.log (freq (i + 3)) ≤ (Real.log (freq i)) ^ 2) := by
  have hb' : 0 < b := hb
  have hLog : 0 < Real.log (B 1) := lt_of_lt_of_le
    (by unfold frequencyExponent; positivity) (hFloor 1 le_rfl)
  have hN : 1 < N := ((Real.log_pos_iff (hBPos 1 le_rfl).le).1 hLog).trans_le hInit
  obtain ⟨q, freq, hq, hf, hFreq, hMax⟩ := frequencySchedule_exists b B N hb hN.le hInit
  have hInit' : B 1 ≤ freq 0 := hf ▸ hInit
  have hN' : 1 < freq 0 := hf ▸ hN
  have hMono := frequencySchedule_frequency_mono b q freq hb hN'.le hFreq
  have hGrowth := frequencySchedule_frequency_tendsto_atTop b q freq hb hN' hFreq
  exact ⟨q, freq, hq, hf, hFreq, hMax, hGrowth,
    frequencySchedule_order_tendsto_atTop B freq q hq hInit' hMono hGrowth hMax,
    frequencySchedule_order_steps B freq q hq hInit' hMono hMax,
    frequencySchedule_log_bound_of_maxima b q B freq (fun j => 4 * Real.log (freq (j + 1)))
      hb hq hInit' hFreq (fun _ => rfl) hMax hBPos hFloor⟩

end TorusEuler
