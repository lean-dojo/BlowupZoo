/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FrequencyLattice.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.TransportedPhase
public import Euler.Torus.Fourier.TorusFourier
public import Euler.Torus.Schedule.FrequencySchedule

/-!
# Two identities of exponents for the depth and the Fourier cutoff of a step

The depth `P = 6 K`, with `K = frequencyExponent b qNext`, makes two errors of a step small on the
scale of the next frequency `freq^K`. `TorusEuler.frequencySchedule_residual_exponent` is
`freq^(-2P/3) = (freq^K)^(-4)`, and `TorusEuler.frequencySchedule_tail_absorption` is
`9 μ freq^(5(2-P) + 4(P+1)) ≤ (freq^K)^(-5)` when `freq = μ ^ frequencyExponent b q`, `μ ≥ 2` and
`b ≥ 1`. `Euler.Torus.Hierarchy.PhysicalVelocityBounds` uses the first for the remainder of the
expansion, and `Euler.Torus.Fourier.TruncatedParentResidual` and
`Euler.Torus.Induction.StepNumericalBudgets` use the second.

## Motivation

Why do the depth `P = 6 K_{j+1}` of the expansion, (7.2) of the paper, and the Fourier cutoff
`Λ_j = λ_j^5` make the errors of step `j` small on the scale of the next frequency? Item 4 of
the proof of Theorem 7.1 (Subsection 7.2) uses two computations with exponents. The remainder
of the expansion has the factor `λ^(-2P/3)`, and with this depth
`λ^(-2P/3) = λ^(-4 K_{j+1}) = λ_{j+1}^(-4)`. The Fourier tail satisfies (7.12):
`9 μ λ^(5(2-P) + 4(P+1)) ≤ λ^(15-P) ≤ λ_{j+1}^(-5)`, where `μ = λ_{j-1}` and `λ = λ_j = μ^{K_j}`.
This module proves the two computations. They are scalar estimates for §7 of the paper.

## The idea

Since `λ_{j+1} = λ^{K_{j+1}}`, both statements are identities or inequalities between powers of
`λ`. For the depth, `-2 (6K)/3 = -4K`. For the tail, `5(2-P) + 4(P+1) = 14 - P`, and `9 μ ≤ λ`
because `λ = μ^K` with `K ≥ 15` and `μ ≥ 2`; so the left side is at most `λ^(15-P)`. With
`P = 6K` and `K ≥ 15` the exponent `15 - 6K` is at most `-5K`.

## Main results

Here `K(s) = 320 b (s + 1)` is the exponent `frequencyExponent b s` of the schedule.

* **lemma** `TorusEuler.frequencySchedule_residual_exponent`: for every real `freq ≥ 0` and all
  natural numbers `b`, `qNext`, with `P = 6 K(qNext)`,
  `freq^(-2P/3) = (freq^K(qNext))^(-4)`.
* **lemma** `TorusEuler.frequencySchedule_tail_absorption`: for `μ ≥ 2` and `b ≥ 1`, with
  `freq = μ^K(q)` and `P = 6 K(qNext)`,
  `9 μ freq^(5(2-P) + 4(P+1)) ≤ (freq^K(qNext))^(-5)`.
* **lemma** `TorusEuler.frequencySchedule_nine_mul_le`: for `μ ≥ 2` and `b ≥ 1`,
  `9 μ ≤ μ^K(q)`.

## Relations

The exponent is `frequencyExponent` (`Euler.Torus.Schedule.FrequencySchedule`).
`frequencySchedule_residual_exponent` is used in
`PhysicalApproximationData.residual_size_of_scheduled_rate`
(`Euler.Torus.Hierarchy.PhysicalVelocityBounds`) for the remainder of the expansion, and
`frequencySchedule_tail_absorption` in `frequencySchedule_truncation_error_budget`
(`Euler.Torus.Fourier.TruncatedParentResidual`) for the Fourier tail, and in
`InductiveEulerParameters.stepNumericalBudget_of_threshold`
(`Euler.Torus.Induction.StepNumericalBudgets`) for the rate (7.12) of a step of the induction.

## What stays open

The lemmas are arithmetic and use only `K ≥ 15`. That the size of the approximate solution at
the order `P` is at most `3 λ^(2(P+1))`, which gives the left side of (7.12), is proved in the
folders `Fourier` and `Induction`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler

private theorem frequencyExponent_at_least_fifteen {b q : ℕ} (hb : 1 ≤ b) :
    15 ≤ frequencyExponent b q := by
  unfold frequencyExponent
  calc
    15 ≤ 320 * 1 * 1 := by decide
    _ ≤ 320 * b * (q + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) (Nat.succ_pos _)

/-- The numerical factor absorbed into the current frequency in the
tail estimate of §7: for `μ ≥ 2` and `b ≥ 1`, `9 * μ ≤ μ ^ frequencyExponent b q`. With `μ` the
frequency of the parent, the right side is the frequency of the new wave, so this is the step
`9μ ≤ λ` before (7.12) of the paper. The proof uses `9 ≤ 2 ^ 4` and that the exponent is at
least `15`. -/
theorem frequencySchedule_nine_mul_le {μ : ℝ} {b q : ℕ} (hμ : 2 ≤ μ) (hb : 1 ≤ b) :
    9 * μ ≤ μ ^ frequencyExponent b q := by
  have hμ₀ : 0 ≤ μ := by linarith
  have hμ₁ : 1 ≤ μ := by linarith
  calc
    9 * μ ≤ μ ^ 4 * μ := mul_le_mul_of_nonneg_right
      ((by norm_num : (9 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hμ 4)) hμ₀
    _ = μ ^ 5 := (pow_succ μ 4).symm
    _ ≤ μ ^ frequencyExponent b q := pow_le_pow_right₀ hμ₁
      ((by decide : 5 ≤ 15).trans (frequencyExponent_at_least_fifteen hb))

/-- The depth `P = 6 K_{j+1}` converts the expansion error to
`λ_{j+1}^{-4}` under the schedule: for every real `freq ≥ 0` and all natural numbers `b` and
`qNext`, with `K = frequencyExponent b qNext` and `P = 6 * K`,
`freq ^ (-2 * P / 3) = (freq ^ K) ^ (-4)`. With `freq = λ_j` this is the identity
`λ^(-2P/3) = λ_{j+1}^(-4)` in item 4 of the proof of Theorem 7.1 of the paper, which makes the
remainder of the expansion small on the scale of the next frequency. The proof is the identity
`-2 (6K) / 3 = -4K` for the exponents. -/
theorem frequencySchedule_residual_exponent {freq : ℝ} (hfreq : 0 ≤ freq) (b qNext : ℕ) :
    freq ^ (-2 * ((6 * frequencyExponent b qNext : ℕ) : ℝ) / 3) =
      (freq ^ frequencyExponent b qNext) ^ (-4 : ℝ) := by
  rw [← Real.rpow_natCast freq (frequencyExponent b qNext), ← Real.rpow_mul hfreq]
  congr 1
  push_cast
  ring

/-- The scalar tail estimate with the cutoff exponent five and
`P = 6 K_{j+1}`, as used in §7. For `μ ≥ 2` and `b ≥ 1`, with `freq = μ ^ frequencyExponent b q`
and `P = 6 * frequencyExponent b qNext`,
`9 * μ * freq ^ (5 * (2 - P) + 4 * (P + 1)) ≤ (freq ^ frequencyExponent b qNext) ^ (-5)`. This is
the inequality (7.12) of the paper, `9μ λ^(5(2-P) + 4(P+1)) ≤ λ_{j+1}^(-5)`, which makes the
Fourier tail of the cutoff at `Λ = λ^5` small on the scale of the next frequency. The proof
uses `9μ ≤ λ`, which gives the exponent `15 - P`, and `15 - 6K ≤ -5K` for `K ≥ 15`. -/
theorem frequencySchedule_tail_absorption {μ : ℝ} {b q qNext : ℕ}
    (hμ : 2 ≤ μ) (hb : 1 ≤ b) :
    let freq := μ ^ frequencyExponent b q
    let P := 6 * frequencyExponent b qNext
    9 * μ * freq ^ (5 * (2 - (P : ℝ)) + 4 * ((P : ℝ) + 1)) ≤
      (freq ^ frequencyExponent b qNext) ^ (-5 : ℝ) := by
  dsimp only
  let freq := μ ^ frequencyExponent b q
  let K := frequencyExponent b qNext
  change 9 * μ * freq ^ (5 * (2 - ((6 * K : ℕ) : ℝ)) + 4 * (((6 * K : ℕ) : ℝ) + 1)) ≤
    (freq ^ K) ^ (-5 : ℝ)
  have hfreq : 1 ≤ freq := one_le_pow₀ (by linarith)
  have hfreq_pos : 0 < freq := zero_lt_one.trans_le hfreq
  have hK : (15 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast frequencyExponent_at_least_fifteen (q := qNext) hb
  rw [← Real.rpow_natCast freq K, ← Real.rpow_mul hfreq_pos.le]
  calc
    _ ≤ freq * freq ^ (5 * (2 - ((6 * K : ℕ) : ℝ)) + 4 * (((6 * K : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (frequencySchedule_nine_mul_le hμ hb) (by positivity)
    _ = freq ^ (1 : ℝ) *
        freq ^ (5 * (2 - ((6 * K : ℕ) : ℝ)) + 4 * (((6 * K : ℕ) : ℝ) + 1)) := by
      rw [Real.rpow_one]
    _ = freq ^ (15 - ((6 * K : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hfreq_pos]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hfreq
      push_cast
      linarith

end TorusEuler
