/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ActivationTimes.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-!
# The activation times converge, and a bound on each interval gives a limit at the final time

Nonnegative times with increments between zero and `τ j`, where `4 τ (j + 1) ≤ τ j`, converge.
`TorusEuler.activationTimes_converge` gives a limit `T > 0` with `0 < T - t j ≤ (4/3) τ j` and
`T < t j + 2 τ j`, provided every time is exceeded by a later one. By
`TorusEuler.tendsto_atTop_of_activationBounds`, a function that is at least `b j` on
`[t j, t (j + 1))`, with `b j → ∞`, tends to infinity as `r ↑ T`.
`Euler.Torus.Limit.InductiveStages` uses both.

## Motivation

Why is the time of the singularity finite, and why does the vorticity have a limit there and
not only a limit along a sequence of times? In Theorem 7.1 of the paper the waves are switched
on at times `t_j` with `0 ≤ t_{j+1} - t_j ≤ τ_j`, and the half lengths satisfy `4 τ_{j+1} ≤ τ_j`,
see (7.7). The end of the proof concludes that the times converge to a limit `T_∞` with
`0 < T_∞ - t_j ≤ (4/3) τ_j < S_j - t_j`, where `S_j = t_j + 2 τ_j`; so every approximate solution
lives beyond `T_∞`. In Subsection 8.2 the vorticity at the origin is bounded from below on each
interval `[t_j, t_{j+1}]` by a quantity that tends to infinity, (8.2), and since these intervals
cover `[t_j, T_∞)` the vorticity tends to infinity as `t ↑ T_∞`. This module proves both steps,
for arbitrary sequences.

## The idea

If `4 τ_{j+1} ≤ τ_j`, then `τ_{j+n} ≤ 4^(-n) τ_j`, so the tail `∑_{n ≥ 0} τ_{j+n}` is at most
`(4/3) τ_j` by the geometric series. The increments `t_{j+1} - t_j` lie between zero and `τ_j`.
So their sum converges, the times increase to a limit `T`, and `T - t_j` is the sum of the
increments from `j` on, which is at most `(4/3) τ_j < 2 τ_j`. The times need not increase
strictly: in the construction `t₁ = t₂ = 0`. So `t_j < T` is derived from the hypothesis that
after every index the times increase strictly at some later index. For the second statement
let `f ≥ b_j` on `[t_j, t_{j+1})` for all large `j`, with `b_j → ∞`. Given a level, take `j` from
which on `b` exceeds it. Every `r` in `(t_j, T)` lies in one of the intervals
`[t_{j+n}, t_{j+n+1})`, because the times converge to `T`. So `f(r)` exceeds the level.

## Main results

* **lemma** `TorusEuler.activationTimes_converge`: let `t` and `τ` be real sequences with
  `t 0 ≥ 0`, `τ j > 0`, `4 τ (j + 1) ≤ τ j` and `0 ≤ t (j + 1) - t j ≤ τ j` for all `j`, such that
  for every `j` there is `k` with `t j < t k`. Then there is `T > 0` with `t j → T` and, for all
  `j`, `0 < T - t j ≤ (4/3) τ j` and `T < t j + 2 τ j`.
* **lemma** `TorusEuler.activationLifetime_tail`: for `τ j ≥ 0` with `4 τ (j + 1) ≤ τ j` the
  series `∑ n, τ (j + n)` converges and its sum is at most `(4/3) τ j`.
* **lemma** `TorusEuler.tendsto_atTop_of_activationBounds`: if `t j → T`, `t j < T` for all `j`,
  `b j → ∞`, and for all large `j` the function `f` is at least `b j` on `[t j, t (j + 1))`, then
  `f(r) → ∞` as `r → T` with `r < T`.

## Relations

The module uses only Mathlib (the geometric series). `activationTimes_converge` is used by
`frequencySchedule_commonLifetime_of_halfLength_bounds`
(`Euler.Torus.Limit.InductiveStages`), which applies it to the activation times of
the stages with the half lengths `inductionHalfLength` of the schedule.
`tendsto_atTop_of_activationBounds` is used by
`finiteTimeSingularity_of_quantitative_activation_bounds`
(`Euler.Torus.Limit.TerminalVorticityTransfer`) and by
`exists_theorem11Witness_of_inductiveEulerStages`, for the vorticity at the origin. The
inequalities (7.7) for the half lengths of the schedule are
`frequencySchedule_halfLength_bounds` (`Euler.Torus.Schedule.InductionBudget`).

## What stays open

The lemmas are about arbitrary sequences. That the activation times of the construction have
increments at most `τ_j` and increase strictly from the second time on is part of (T4) of
Theorem 7.1, proved in the folder `Induction`. The limit `T` is not computed.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace TorusEuler

/-- The tail bound from (7.7) used to put every approximation on a common time interval. For a
real sequence `τ` with `τ j ≥ 0` and `4 * τ (j + 1) ≤ τ j` for all `j`, the series
`∑ n, τ (j + n)` converges and its sum is at most `(4/3) * τ j`. This is the bound
`∑_{p ≥ j} τ_p ≤ (4/3) τ_j` at the end of the proof of Theorem 7.1 of the paper;
`activationTimes_converge` uses it. The proof compares with the geometric series of ratio
`1/4`. -/
theorem activationLifetime_tail {τ : ℕ → ℝ} (hτ : ∀ j, 0 ≤ τ j)
    (hquarter : ∀ j, 4 * τ (j + 1) ≤ τ j) (j : ℕ) :
    Summable (fun n => τ (j + n)) ∧ (∑' n : ℕ, τ (j + n)) ≤ (4 / 3 : ℝ) * τ j := by
  have hterm (n : ℕ) : τ (j + n) ≤ τ j * (1 / 4 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n hn =>
      calc
        τ (j + (n + 1)) ≤ τ (j + n) * (1 / 4 : ℝ) := by
          rw [← Nat.add_assoc]
          linarith only [hquarter (j + n)]
        _ ≤ (τ j * (1 / 4 : ℝ) ^ n) * (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hn (by norm_num)
        _ = _ := by rw [pow_succ, mul_assoc]
  have hg := summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hs : Summable (fun n => τ (j + n)) :=
    (hg.mul_left (τ j)).of_nonneg_of_le (fun n => hτ (j + n)) hterm
  refine ⟨hs, ?_⟩
  calc
    (∑' n : ℕ, τ (j + n)) ≤ ∑' n : ℕ, τ j * (1 / 4 : ℝ) ^ n :=
      hs.tsum_le_tsum hterm (hg.mul_left (τ j))
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

/-- The common closed time interval in Theorem 7.1. Index zero in this statement can stand
for the first activation time. A strict later increase ensures each activation is before
the limit, even when two initial activations coincide. Let `t` and `τ` be real sequences with
`t 0 ≥ 0`, `τ j > 0`, `4 * τ (j + 1) ≤ τ j` and `0 ≤ t (j + 1) - t j ≤ τ j` for all `j`, and
suppose that for every `j` there is `k` with `t j < t k`. Then there is `T > 0` such that
`t j → T` and, for every `j`, `0 < T - t j ≤ (4/3) * τ j` and `T < t j + 2 * τ j`.

With the activation times and the half lengths of the construction this is the last statement
of Theorem 7.1 of the paper: the times converge to `T_∞ ∈ (0, ∞)`, and `T_∞ < S_j` for every
`j`. The proof sums the increments, which are dominated by the summable sequence `τ`, and
bounds the tail by `activationLifetime_tail`. -/
theorem activationTimes_converge {t τ : ℕ → ℝ} (ht0 : 0 ≤ t 0)
    (hτ : ∀ j, 0 < τ j) (hquarter : ∀ j, 4 * τ (j + 1) ≤ τ j)
    (hstep : ∀ j, 0 ≤ t (j + 1) - t j ∧ t (j + 1) - t j ≤ τ j)
    (hlater : ∀ j, ∃ k, t j < t k) :
    ∃ T : ℝ, 0 < T ∧ Tendsto t atTop (𝓝 T) ∧
      ∀ j, 0 < T - t j ∧ T - t j ≤ (4 / 3 : ℝ) * τ j ∧ T < t j + 2 * τ j := by
  let d := fun n => t (n + 1) - t n
  have hsτ := fun j => activationLifetime_tail (fun j => (hτ j).le) hquarter j
  have hd : Summable d := by
    refine (by simpa using (hsτ 0).1 : Summable τ).of_nonneg_of_le ?_ ?_
    · exact fun j => (hstep j).1
    · exact fun j => (hstep j).2
  -- the limit is the first time plus the sum of all increments
  let T := t 0 + ∑' n : ℕ, d n
  have htlim : Tendsto t atTop (𝓝 T) := by
    have ht := hd.hasSum.tendsto_sum_nat.const_add (t 0)
    have htel (n : ℕ) : (t 0 + ∑ i ∈ Finset.range n, d i) = t n := by
      change t 0 + (∑ i ∈ Finset.range n, (t (i + 1) - t i)) = t n
      rw [Finset.sum_range_sub]; ring
    exact ht.congr' (Eventually.of_forall htel)
  have htmono : Monotone t :=
    monotone_nat_of_le_succ fun n => sub_nonneg.mp (hstep n).1
  have hle (j : ℕ) : t j ≤ T := by
    exact ge_of_tendsto htlim (eventually_atTop.2 ⟨j, fun _ hi => htmono hi⟩)
  have hlt (j : ℕ) : t j < T := by
    obtain ⟨k, hk⟩ := hlater j
    exact hk.trans_le (hle k)
  refine ⟨T, ht0.trans_lt (hlt 0), htlim, fun j => ?_⟩
  -- the distance to the limit is the sum of the increments from `j` on
  have hTail : T - t j = ∑' n : ℕ, d (j + n) := by
    have hadd := hd.sum_add_tsum_nat_add j
    change (∑ i ∈ Finset.range j, (t (i + 1) - t i)) + (∑' i : ℕ, d (i + j)) = _ at hadd
    simp only [Finset.sum_range_sub, Nat.add_comm _ j] at hadd
    dsimp [T]
    linarith
  have hds : Summable (fun n => d (j + n)) :=
    (hsτ j).1.of_nonneg_of_le (fun n => (hstep (j + n)).1) (fun n => (hstep (j + n)).2)
  have hbound : T - t j ≤ (4 / 3 : ℝ) * τ j := by
    rw [hTail]
    exact (hds.tsum_le_tsum (fun n => (hstep (j + n)).2) (hsτ j).1).trans (hsτ j).2
  exact ⟨sub_pos.mpr (hlt j), hbound, by linarith only [hbound, hτ j]⟩

/-- A lower bound tending to infinity on successive activation intervals gives a full
one-sided limit, as used after (8.2). Let `t j → T` with `t j < T` for all `j`, let `b j → ∞`,
and suppose that for all large `j` the function `f` is at least `b j` on `[t j, t (j + 1))`.
Then `f(r) → ∞` as `r → T` with `r < T`. The limit theorem applies this to the size of the
vorticity at the origin, which gives the limit in Theorem 1.1 of the paper as `t ↑ T` and not
only along a sequence of times. The proof: every `r` in `(t j, T)` lies in one of the intervals
`[t (j + n), t (j + n + 1))`. -/
theorem tendsto_atTop_of_activationBounds {t : ℕ → ℝ} {T : ℝ} {b : ℕ → ℝ} {f : ℝ → ℝ}
    (htlim : Tendsto t atTop (𝓝 T)) (hbelow : ∀ j, t j < T)
    (hb : Tendsto b atTop atTop)
    (hf : ∀ᶠ j in atTop, ∀ r ∈ Ico (t j) (t (j + 1)), b j ≤ f r) :
    Tendsto f (𝓝[Iio T] T) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨j, hj⟩ := eventually_atTop.1 ((hb.eventually_ge_atTop B).and hf)
  have hnear : ∀ᶠ r in 𝓝 T, t j < r := Ioi_mem_nhds (hbelow j)
  filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with r hrT hrj
  obtain ⟨k, hk⟩ := eventually_atTop.1 (htlim.eventually_const_lt (show r < T from hrT))
  have hex : ∃ n : ℕ, r < t (j + n + 1) :=
    ⟨k, hk _ (by omega)⟩
  let n := Nat.find hex
  have hup : r < t (j + n + 1) := Nat.find_spec hex
  have hlow : t (j + n) ≤ r := by
    by_cases hn : n = 0
    · simpa [hn] using le_of_lt (show t j < r from hrj)
    · have hp : n - 1 < n := by omega
      have hnot := Nat.find_min hex hp
      have hi : j + (n - 1) + 1 = j + n := by omega
      rw [hi] at hnot
      exact le_of_not_gt hnot
  have h := hj (j + n) (by omega)
  exact h.1.trans (h.2 r ⟨hlow, hup⟩)

end TorusEuler
