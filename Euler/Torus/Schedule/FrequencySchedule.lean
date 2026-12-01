/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FrequencySchedule.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
# The schedule of frequencies and orders: the order steps and the bound (1.15)

In the schedule the frequencies grow by `freq (i + 1) = freq i ^ K(q (i + 1))`,
`K(s) = 320 b (s + 1)`, while the orders `q` rise by at most one per step, when a threshold function
`B` allows it. `TorusEuler.frequencySchedule_log_bound_of_maxima` proves
`4 log (freq (i + 3)) ≤ (log (freq i))²` for every such schedule with `b ≥ 1`, `B s > 0` and
`4 K(s + 1)³ ≤ log (B s)` for `s ≥ 1`. `Euler.Torus.Schedule.Growth` and
`Euler.Torus.Schedule.InductionBudget` use it.

## Motivation

How fast may the orders `q_j` grow against the frequencies `λ_j`? Subsection 1.5 of the paper
defines the schedule (1.14): `q₁ = 1`, `λ₀ = N`, `λ_j = λ_{j-1}^{K(q_j)}` and
`q_{j+1} = max {1 ≤ s ≤ q_j + 1 : B(s) ≤ λ_{j-1}}`. Lemma 1.3 states that
`q_j ≤ q_{j+1} ≤ q_j + 1`, that the orders tend to infinity, and that
`L_{j+1} ≤ (log λ_{j-1})²`, (1.15), where `L_j = 4 log λ_{j+1}` is the logarithmic gain prescribed
for wave `j`. With (1.15) the induction of Section 7 absorbs every fixed power of the gain into
a small power of a frequency. This module proves the parts of Lemma 1.3 that hold step by step,
the order steps and (1.15), as in Appendix C. The two limits are in
`Euler.Torus.Schedule.Growth`.

## The idea

The current order is always admissible in the maximum of (1.14). At the start
`B(q₁) = B(1) ≤ λ₀`. Later the previous choice gave `B(q_j) ≤ λ_{j-2} ≤ λ_{j-1}`, because the
frequencies do not decrease. So the next order is the current one or the current one plus one,
and it goes up exactly when the threshold `B(q_j + 1)` has been reached. The gain involves three
steps of the frequency: `L_{j+1} = 4 log λ_{j+2} = 4 K_j K_{j+1} K_{j+2} log λ_{j-1}`. Each of the
three exponents is at most `K(q_{j+1} + 1)`, since `K` is nondecreasing and the orders move by
at most one. The floor (1.13), `log B(s) ≥ 4 K(s + 1)³`, and the choice `B(q_{j+1}) ≤ λ_{j-1}`
give `4 K_j K_{j+1} K_{j+2} ≤ log λ_{j-1}`, which is (1.15).

## Main results

The sequences are functions on the natural numbers: `freq i` is the frequency `λ_i` and
`q (i + 1)` is the order `q_{i+1}`. A statement at the index `i` is the statement of the paper at
`j = i + 1`. The schedule is a list of hypotheses on `q`, `freq` and `B`: `q 1 = 1`,
`B 1 ≤ freq 0`, the recurrence `freq (i + 1) = freq i ^ K(q (i + 1))`, and `q (i + 2)` the
greatest `s` with `1 ≤ s ≤ q (i + 1) + 1` and `B s ≤ freq i`.

* **definition** `TorusEuler.frequencyExponent`: the exponent `K(s) = 320 b (s + 1)`.
* **family** `TorusEuler.frequencySchedule_frequency_mono`: for `b ≥ 1`, `freq 0 ≥ 1` and the
  recurrence, the frequencies do not decrease.
* **family** `TorusEuler.frequencySchedule_order_steps`: for `q 1 = 1`, `B 1 ≤ freq 0`,
  nondecreasing frequencies and the maxima, `q (i + 1) ≤ q (i + 2) ≤ q (i + 1) + 1` for all `i`.
* **family** `TorusEuler.frequencySchedule_order_advance_iff`: at one step, the next order is
  the current order plus one if and only if the threshold of that order is at most the
  current frequency.
* **family** `TorusEuler.frequencySchedule_three_log_steps`: for the recurrence and
  `L i = 4 log (freq (i + 1))`,
  `L (i + 2) = 4 K(q (i + 1)) K(q (i + 2)) K(q (i + 3)) log (freq i)`.
* **family** `TorusEuler.frequencySchedule_log_bound_of_maxima`: for a schedule with `b ≥ 1`,
  with `B s > 0` and `4 K(s + 1)³ ≤ log (B s)` for `s ≥ 1`, and with `L i = 4 log (freq (i + 1))`,
  one has `L (i + 2) ≤ (log (freq i))²` for all `i`. This is (1.15).

## Relations

The module uses only Mathlib. `frequencySchedule_exists` (`Euler.Torus.Schedule.Existence`)
constructs sequences with the four properties, and `Euler.Torus.Schedule.Growth` proves the two
limits and collects all conclusions of Lemma 1.3 in
`exists_frequencySchedule_satisfying_slow_orders`. Lemma 1.3 in the form of the paper is
`paperLemma13_slowOrders` (`Euler.Torus.Paper.ParameterAndLaunchStatements`).
`frequencySchedule_log_bound_of_maxima` is used for the half lengths (7.7) in
`Euler.Torus.Schedule.InductionBudget`, and in
`Euler.Torus.Amplification.LaterPhysicalAmplification` and
`Euler.Torus.Limit.InductiveStages`. The exponent `frequencyExponent` and
`frequencySchedule_frequency_mono` are used in most modules of the folder `Induction`.

## What stays open

Existence of the sequences and the limits `λ_j → ∞`, `q_j → ∞` are not proved here. The function
`B` is arbitrary, subject to positivity and the floor (1.13); the choice that bounds the
constants of the steps is `fixedOrderThreshold` (`Euler.Torus.Schedule.ThresholdSelection`). The
integer `b` is a parameter with `b ≥ 1`; the paper fixes it in Subsection 5.6.
-/

@[expose] public section

namespace TorusEuler

/-- The frequency exponent in (1.14). It is applied to positive orders in the paper. It is
`K(s) = 320 * b * (s + 1)`, where `b ≥ 1` is the fixed integer of Subsection 5.6 of the paper.
Successive frequencies satisfy `λ_j = λ_{j-1} ^ K(q_j)`, so `K` separates the scales of
consecutive waves, and the depth of the expansion of a step is `6 K`. -/
def frequencyExponent (b s : ℕ) : ℕ :=
  320 * b * (s + 1)

/-- The exponent `K(s) = 320 * b * (s + 1)` is nondecreasing in the order `s`. -/
theorem frequencyExponent_mono (b : ℕ) : Monotone (frequencyExponent b) := by
  intro s t hst
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hst 1)

/-- The maximum in (1.14) preserves admissible current orders and increases by at most one. -/
theorem frequencySchedule_order_step {B : ℕ → ℝ} {q qNext : ℕ} {freqPrev : ℝ}
    (hmax : IsGreatest {s | 1 ≤ s ∧ s ≤ q + 1 ∧ B s ≤ freqPrev} qNext)
    (hq : 1 ≤ q) (hCurrent : B q ≤ freqPrev) :
    q ≤ qNext ∧ qNext ≤ q + 1 := by
  exact ⟨hmax.2 ⟨hq, Nat.le_succ _, hCurrent⟩, hmax.1.2.1⟩

/-- The next order advances exactly when the next threshold is reached. If `qNext` is the
greatest `s` with `1 ≤ s ≤ q + 1` and `B s ≤ freqPrev`, then `qNext = q + 1` if and only if
`B (q + 1) ≤ freqPrev`. This is the criterion of Appendix C of the paper for the order to go up,
and the proof that the orders tend to infinity uses it. It is immediate from the definition of
a greatest element. -/
theorem frequencySchedule_order_advance_iff {B : ℕ → ℝ} {q qNext : ℕ} {freqPrev : ℝ}
    (hmax : IsGreatest {s | 1 ≤ s ∧ s ≤ q + 1 ∧ B s ≤ freqPrev} qNext) :
    qNext = q + 1 ↔ B (q + 1) ≤ freqPrev := by
  constructor
  · rintro rfl
    exact hmax.1.2.2
  · intro hThreshold
    exact le_antisymm hmax.1.2.1 (hmax.2 ⟨Nat.succ_pos _, le_rfl, hThreshold⟩)

/-- The recurrence (1.14) preserves the lower bound one and makes the frequencies nondecreasing.
For `b ≥ 1`, `freq 0 ≥ 1` and `freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))` for all
`i`, the sequence `freq` is nondecreasing. Many estimates of the induction compare a frequency
with an earlier one and use this. The proof: by induction `freq i ≥ 1`, and a number that is at
least one does not decrease when it is raised to a positive integer power. -/
theorem frequencySchedule_frequency_mono (b : ℕ) (q : ℕ → ℕ) (freq : ℕ → ℝ)
    (hb : 1 ≤ b) (hInit : 1 ≤ freq 0)
    (hFreq : ∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))) :
    Monotone freq := by
  have hOne : ∀ i, 1 ≤ freq i := by
    intro i
    induction i with
    | zero => exact hInit
    | succ i hi => rw [hFreq i]; exact one_le_pow₀ hi
  apply monotone_nat_of_le_succ
  intro i
  rw [hFreq i]
  have hbPos : 0 < b := hb
  exact le_self_pow₀ (hOne i) (by unfold frequencyExponent; positivity)

/-- For positive stage indices, the previous choice and frequency monotonicity
give the admissibility needed for the order step. Let `q 1 = 1` and `B 1 ≤ freq 0`, let `freq` be
nondecreasing, and let `q (i + 2)` be the greatest `s` with `1 ≤ s ≤ q (i + 1) + 1` and
`B s ≤ freq i`, for all `i`. Then `q (i + 1) ≤ q (i + 2) ≤ q (i + 1) + 1` for all `i`. This is the
first statement of Lemma 1.3 of the paper, `q_j ≤ q_{j+1} ≤ q_j + 1`. The proof shows that the
current order is admissible in the maximum: at the first index because `B 1 ≤ freq 0`, and
later because the previous maximum gave a threshold that is at most the previous frequency. -/
theorem frequencySchedule_order_steps (B freq : ℕ → ℝ) (q : ℕ → ℕ)
    (hqInit : q 1 = 1) (hInit : B 1 ≤ freq 0) (hFreqMono : Monotone freq)
    (hMax : ∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2)))
    (i : ℕ) : q (i + 1) ≤ q (i + 2) ∧ q (i + 2) ≤ q (i + 1) + 1 := by
  apply frequencySchedule_order_step (hMax i)
  · cases i with
    | zero => simp [hqInit]
    | succ i => exact (hMax i).1.1
  · cases i with
    | zero => simpa [hqInit] using hInit
    | succ i => exact (hMax i).1.2.2.trans (hFreqMono (Nat.le_succ i))

/-- Appendix C's exact three-step logarithmic identity. The index `i` denotes the
paper's `j - 1`, so the three exponents are at indices `i + 1` through `i + 3`. If
`freq (i + 1) = freq i ^ K(q (i + 1))` and `L i = 4 * log (freq (i + 1))` for all `i`, with
`K = frequencyExponent b`, then
`L (i + 2) = 4 * K(q (i + 1)) * K(q (i + 2)) * K(q (i + 3)) * log (freq i)`. In the notation of the
paper this is `L_{j+1} = 4 K_j K_{j+1} K_{j+2} log λ_{j-1}`: the gain of a wave is compared with a
frequency three steps earlier. The bound (1.15) is derived from this identity. The proof applies
the recurrence three times. -/
theorem frequencySchedule_three_log_steps (b : ℕ) (q : ℕ → ℕ) (freq L : ℕ → ℝ)
    (hFreq : ∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1)))
    (hL : ∀ i, L i = 4 * Real.log (freq (i + 1))) (i : ℕ) :
    L (i + 2) =
      4 * (frequencyExponent b (q (i + 1)) : ℝ) *
        (frequencyExponent b (q (i + 2)) : ℝ) *
        (frequencyExponent b (q (i + 3)) : ℝ) * Real.log (freq i) := by
  rw [hL, hFreq (i + 2), Real.log_pow, hFreq (i + 1), Real.log_pow, hFreq i, Real.log_pow]
  ring

/-- The floor (1.13), adjacent-order bounds and admissibility imply (1.15).
Here `i = j - 1` in the manuscript's notation. -/
theorem frequencySchedule_log_bound (b : ℕ) (q : ℕ → ℕ) (B freq L : ℕ → ℝ)
    (hFreq : ∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1)))
    (hL : ∀ i, L i = 4 * Real.log (freq (i + 1))) (i : ℕ)
    (hqStep : q (i + 1) ≤ q (i + 2))
    (hqNext : q (i + 3) ≤ q (i + 2) + 1)
    (hBPos : 0 < B (q (i + 2)))
    (hFloor : 4 * (frequencyExponent b (q (i + 2) + 1) : ℝ) ^ 3 ≤
      Real.log (B (q (i + 2))))
    (hAdmissible : B (q (i + 2)) ≤ freq i) :
    L (i + 2) ≤ (Real.log (freq i)) ^ 2 := by
  let K₁ : ℝ := frequencyExponent b (q (i + 1))
  let K₂ : ℝ := frequencyExponent b (q (i + 2))
  let K₃ : ℝ := frequencyExponent b (q (i + 3))
  let K : ℝ := frequencyExponent b (q (i + 2) + 1)
  have hK₂ : K₂ ≤ K := by
    dsimp only [K₂, K]
    exact_mod_cast frequencyExponent_mono b (Nat.le_succ (q (i + 2)))
  have hK₁ : K₁ ≤ K := by
    dsimp only [K₁, K]
    exact_mod_cast frequencyExponent_mono b (hqStep.trans (Nat.le_succ (q (i + 2))))
  have hK₃ : K₃ ≤ K := by
    dsimp only [K₃, K]
    exact_mod_cast frequencyExponent_mono b hqNext
  have hProduct : 4 * K₁ * K₂ * K₃ ≤ 4 * K ^ 3 := by
    calc
      4 * K₁ * K₂ * K₃ ≤ 4 * K * K * K := by gcongr
      _ = 4 * K ^ 3 := by ring
  have hLogThreshold : Real.log (B (q (i + 2))) ≤ Real.log (freq i) :=
    (Real.log_le_log_iff hBPos (hBPos.trans_le hAdmissible)).2 hAdmissible
  have hBound : 4 * K₁ * K₂ * K₃ ≤ Real.log (freq i) :=
    hProduct.trans (hFloor.trans hLogThreshold)
  have hLog : 0 ≤ Real.log (freq i) := by
    exact le_trans (by positivity : 0 ≤ 4 * K ^ 3) (hFloor.trans hLogThreshold)
  rw [frequencySchedule_three_log_steps b q freq L hFreq hL, sq]
  exact mul_le_mul_of_nonneg_right hBound hLog

/-- Equation (1.15) follows directly from the initial choice, recurrence, maxima and floor. Let
`b ≥ 1`, `q 1 = 1`, `B 1 ≤ freq 0`, `freq (i + 1) = freq i ^ K(q (i + 1))` and
`L i = 4 * log (freq (i + 1))` for all `i`, with `K = frequencyExponent b`. Let `q (i + 2)` be the
greatest `s` with `1 ≤ s ≤ q (i + 1) + 1` and `B s ≤ freq i`, and let `B s > 0` and
`4 * K(s + 1) ^ 3 ≤ log (B s)` for all `s ≥ 1`. Then `L (i + 2) ≤ (log (freq i)) ^ 2` for all `i`.

This is (1.15) of Lemma 1.3 of the paper, `L_{j+1} ≤ (log λ_{j-1})²`, with `j = i + 1`. The
induction uses it to absorb powers of the gain into small powers of a frequency, for example
in (7.7). The proof bounds each of the three exponents of `frequencySchedule_three_log_steps` by
`K(q (i + 2) + 1)` and uses the floor together with `B (q (i + 2)) ≤ freq i`. -/
theorem frequencySchedule_log_bound_of_maxima (b : ℕ) (q : ℕ → ℕ) (B freq L : ℕ → ℝ)
    (hb : 1 ≤ b) (hqInit : q 1 = 1) (hInit : B 1 ≤ freq 0)
    (hFreq : ∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1)))
    (hL : ∀ i, L i = 4 * Real.log (freq (i + 1)))
    (hMax : ∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2)))
    (hBPos : ∀ s, 1 ≤ s → 0 < B s)
    (hFloor : ∀ s, 1 ≤ s → 4 * (frequencyExponent b (s + 1) : ℝ) ^ 3 ≤ Real.log (B s))
    (i : ℕ) : L (i + 2) ≤ (Real.log (freq i)) ^ 2 := by
  have hBOne : 1 ≤ B 1 :=
    (Real.log_nonneg_iff (hBPos 1 le_rfl)).1 ((by positivity :
      0 ≤ 4 * (frequencyExponent b 2 : ℝ) ^ 3).trans (hFloor 1 le_rfl))
  have hFreqInit : 1 ≤ freq 0 := hBOne.trans hInit
  have hFreqMono := frequencySchedule_frequency_mono b q freq hb hFreqInit hFreq
  have hSteps := frequencySchedule_order_steps B freq q hqInit hInit hFreqMono hMax
  exact frequencySchedule_log_bound b q B freq L hFreq hL i (hSteps i).1 (hSteps (i + 1)).2
    (hBPos _ (hMax i).1.1) (hFloor _ (hMax i).1.1) (hMax i).1.2.2

end TorusEuler
