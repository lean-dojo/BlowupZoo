/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ScheduleExistence.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Schedule.FrequencySchedule

/-!
# The frequencies and the orders of the schedule exist

The schedule is a joint recursion, `λ_{i+1} = λ_i^K(q_{i+1})` and
`q_{i+2} = max {1 ≤ s ≤ q_{i+1} + 1 : B(s) ≤ λ_i}`, and the maximum is over a set that must not be
empty. `TorusEuler.frequencySchedule_exists` constructs such sequences with `q_1 = 1` and `λ_0 = N`,
for every `b ≥ 1`, every function `B` and every `N ≥ 1` with `B(1) ≤ N`. Here `K(s)` is
`frequencyExponent b s`. `Euler.Torus.Schedule.Growth` adds the limits of the two sequences.

## Motivation

Are the frequencies `λ_j` and the orders `q_j` of the paper well defined? Subsection 1.5 defines
them together by (1.14): `q₁ = 1`, `λ₀ = N`, `λ_j = λ_{j-1}^{K(q_j)}` with `K(s) = 320 b (s + 1)`,
and `q_{j+1} = max {1 ≤ s ≤ q_j + 1 : B(s) ≤ λ_{j-1}}`, for a threshold function `B` and
`N ≥ B(1)`. The maximum is taken over a set that must not be empty. This module constructs
sequences with these properties. The other modules of the schedule and the induction of
Theorem 7.1 state their results for any sequences that satisfy (1.14); this module shows that
such sequences exist.

## The idea

Define by recursion a pair, the current order and the current frequency, starting from
`(1, N)`. The next frequency is the current frequency to the power `K` of the current order.
The next order is the current order plus one if the threshold `B` of that larger order is at
most the current frequency, and the current order otherwise. By induction the order is at
least one, the frequency is at least one, and the threshold of the current order is at most
the current frequency: a frequency at least one does not decrease when it is raised to a
positive power, and the order goes up only when its threshold has been reached. So the current
order always belongs to the set of the maximum, and the next order is the greatest element of
that set.

## Main results

* **construction** `TorusEuler.frequencySchedule_exists`: for every integer `b ≥ 1`, every
  function `B : ℕ → ℝ` and every real `N ≥ 1` with `B 1 ≤ N` there are sequences `q` and `freq`
  with `q 1 = 1`, `freq 0 = N`, `freq (i + 1) = freq i ^ K(q (i + 1))`, and `q (i + 2)` the
  greatest element of `{s : 1 ≤ s ≤ q (i + 1) + 1, B s ≤ freq i}`, for all `i`.

## Relations

The exponent `K` is `frequencyExponent` (`Euler.Torus.Schedule.FrequencySchedule`). The theorem
is used by `exists_frequencySchedule_satisfying_slow_orders` (`Euler.Torus.Schedule.Growth`),
which adds the conclusions of Lemma 1.3 of the paper. In the indices of Lean, `freq i` is the
frequency `λ_i` and `q (i + 1)` is the order `q_{i+1}`; the value `q 0` plays no role.

## What stays open

No property of `B` is used: neither monotonicity nor the lower bound (1.13). Those enter in
`Euler.Torus.Schedule.FrequencySchedule` and `Euler.Torus.Schedule.Growth`. The sequences are
not unique as stated, because `q 0` is not constrained; the values `q (i + 1)` and `freq i` are
determined by the four properties.
-/

@[expose] public section

namespace TorusEuler

private noncomputable def nextOrder (B : ℕ → ℝ) (order : ℕ) (freq : ℝ) : ℕ :=
  if B (order + 1) ≤ freq then order + 1 else order

private theorem nextOrder_isGreatest {B : ℕ → ℝ} {order : ℕ} {freq : ℝ}
    (hOrder : 1 ≤ order) (hCurrent : B order ≤ freq) :
    IsGreatest {s | 1 ≤ s ∧ s ≤ order + 1 ∧ B s ≤ freq} (nextOrder B order freq) := by
  unfold nextOrder
  split_ifs with hAdvance
  · exact ⟨⟨Nat.succ_pos _, le_rfl, hAdvance⟩, fun _ hs => hs.2.1⟩
  · refine ⟨⟨hOrder, Nat.le_succ _, hCurrent⟩, ?_⟩
    intro s hs
    rcases hs with ⟨_, hsBound, hsThreshold⟩
    have hsNe : s ≠ order + 1 := by
      intro hsEq
      exact hAdvance (hsEq ▸ hsThreshold)
    exact Nat.le_of_lt_succ (lt_of_le_of_ne hsBound hsNe)

/-- At index `i`, the two entries are the paper's `q_(i+1)` and `λ_i`. -/
private noncomputable def scheduleState (b : ℕ) (B : ℕ → ℝ) (N : ℝ) : ℕ → ℕ × ℝ
  | 0 => (1, N)
  | i + 1 =>
    let previous := scheduleState b B N i
    (nextOrder B previous.1 previous.2, previous.2 ^ frequencyExponent b previous.1)

private theorem scheduleState_admissible (b : ℕ) (B : ℕ → ℝ) (N : ℝ)
    (hb : 1 ≤ b) (hN : 1 ≤ N) (hInit : B 1 ≤ N) (i : ℕ) :
    1 ≤ (scheduleState b B N i).1 ∧ 1 ≤ (scheduleState b B N i).2 ∧
      B (scheduleState b B N i).1 ≤ (scheduleState b B N i).2 := by
  induction i with
  | zero => exact ⟨le_rfl, hN, hInit⟩
  | succ i ih =>
    let previous := scheduleState b B N i
    have hMax := nextOrder_isGreatest ih.1 ih.2.2
    have hExponent : frequencyExponent b previous.1 ≠ 0 := by
      unfold frequencyExponent
      have hbPos : 0 < b := hb
      positivity
    have hFreq : previous.2 ≤ previous.2 ^ frequencyExponent b previous.1 :=
      le_self_pow₀ ih.2.1 hExponent
    exact ⟨hMax.1.1, ih.2.1.trans hFreq, hMax.1.2.2.trans hFreq⟩

/-- Equation (1.14) defines the one-based orders and zero-based frequencies together. For every
integer `b ≥ 1`, every function `B : ℕ → ℝ` and every real `N ≥ 1` with `B 1 ≤ N` there are
sequences `q : ℕ → ℕ` and `freq : ℕ → ℝ` with `q 1 = 1`, `freq 0 = N`, the recurrence
`freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))`, and `q (i + 2)` the greatest `s` with
`1 ≤ s ≤ q (i + 1) + 1` and `B s ≤ freq i`, for all `i`. So the schedule (1.14) of the paper is
well defined, with `freq i = λ_i` and `q (i + 1) = q_{i+1}`; every result about schedules has an
instance. The proof defines the pair of the current order and the current frequency by
recursion and shows by induction that the current order stays in the set of the maximum. -/
theorem frequencySchedule_exists (b : ℕ) (B : ℕ → ℝ) (N : ℝ)
    (hb : 1 ≤ b) (hN : 1 ≤ N) (hInit : B 1 ≤ N) :
    ∃ (q : ℕ → ℕ) (freq : ℕ → ℝ), q 1 = 1 ∧ freq 0 = N ∧
      (∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))) ∧
      (∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2))) := by
  refine ⟨fun i => (scheduleState b B N i.pred).1, fun i => (scheduleState b B N i).2,
    rfl, rfl, fun _ => rfl, ?_⟩
  intro i
  have hAdmissible := scheduleState_admissible b B N hb hN hInit i
  exact nextOrder_isGreatest hAdmissible.1 hAdmissible.2.2

end TorusEuler
