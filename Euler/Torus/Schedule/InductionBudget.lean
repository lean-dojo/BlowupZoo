/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductionBudget.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Schedule.FrequencySchedule
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The exponents of a step and the half lengths of the time intervals

Powers of the next frequency `μ ^ K(q)` absorb constants times powers of `μ`, and the half lengths
`τ i = inductionHalfLength freq i` of the time intervals shrink.
`TorusEuler.frequencySchedule_halfLength_bounds` gives one `N₀` such that every schedule with
`b ≥ 1`, `freq 0 ≥ N₀`, `B s > 0` and `4 K(s + 1)³ ≤ log (B s)` has `0 < τ i ≤ (freq i)^(-1/16)` and
`4 τ (i + 1) ≤ τ i`. Here `K = frequencyExponent b`. `Euler.Torus.Induction.StageConstruction` uses
the theorem; `Euler.Torus.Induction.StepNumericalBudgets` and `Euler.Torus.Induction.ChildEstimates`
use the absorptions.

## Motivation

Why are the constants that depend on an order of differentiation harmless, and why do the time
intervals of the waves shrink fast enough? The proof of Theorem 7.1 of the paper (Subsection 7.2,
items 4 and 5) absorbs each such constant, times a power of the parent bound `D = μ⁹`, into a
small power of the new frequency `λ = μ^{K_j}`, where `μ = λ_{j-1}`. It uses
`C D^{b(m+2)} ≤ λ^(1/16)` for the orders `m ≤ q_j`, `C D^{b(P+2)} ≤ λ^((P+2)/32)` at the depth
`P`, `C μ^(5(P+1)+1) ≤ λ^(P+2)` for the parent, `λ^(5 q_j) λ_{j+1}^(-5) ≤ λ_{j+1}^(-4)` for the
Fourier tail, and (7.11), `2 λ^(2+1/16) λ_{j+1}^(-4) ≤ λ_{j+1}^(-7/2)`, for the residual.
Subsection 7.1 defines the half length `τ_j = λ_{j-1}^(-1/8) L_{j+1}³` of the time interval of
wave `j` and proves (7.7): `τ_j ≤ λ_{j-1}^(-1/16)` and `4 τ_{j+1} ≤ τ_j` for `N` large. This
module proves these scalar inequalities. They are frequency absorptions at variable orders of
differentiation, and the half lengths of §7.

## The idea

The exponent `K(q) = 320 b (q + 1)` is large. A constant `C ≤ μ` times `(μ⁹)^(b n)` is at most
`μ^(10 b n)`, and `10 b (m + 2) ≤ K(q)/16` when `m ≤ q`. The other absorptions compare exponents
of `μ` or of `λ` in the same way, with `K ≥ 320`. For the half lengths, (1.15) gives
`L_{j+1} ≤ (log λ_{j-1})²`, so `L_{j+1}³ ≤ (log λ_{j-1})⁶`, which is at most `λ_{j-1}^(1/16)` once
the frequency is large; this is the first inequality of (7.7). For the second,
`λ_j ≥ λ_{j-1}⁴` gives `4 τ_{j+1} ≤ 4 λ_j^(-1/16) ≤ 4 λ_{j-1}^(-1/4) ≤ λ_{j-1}^(-1/8) ≤ τ_j`,
using `λ_{j-1}^(1/8) ≥ 4` and `L_{j+1} ≥ 1`.

## Main results

Here `K = frequencyExponent b`, and `next = freq^K(qNext)` is the frequency after `freq`.

* **definition** `TorusEuler.inductionHalfLength`: at the index `i` the number
  `freq i^(-1/8) (4 log (freq (i + 3)))³`, which is the half length `τ_{i+1}` of the paper.
* **family** `TorusEuler.frequencySchedule_halfLength_bounds`: there is one number `N₀` such
  that, for every `b ≥ 1` and all sequences `q`, `freq`, `B` that satisfy (1.14) with
  `freq 0 ≥ N₀`, `B s > 0` and the floor (1.13), the half lengths satisfy `0 < τ_i`,
  `τ_i ≤ freq i^(-1/16)` and `4 τ_{i+1} ≤ τ_i` for all `i`. This is (7.7).
* **family** `TorusEuler.frequencySchedule_lowOrder_mean_budget`: for `μ ≥ 1`, `C ≤ μ`, `b ≥ 1`
  and `m ≤ q`, `C (μ⁹)^(b(m+2)) ≤ (μ^K(q))^(1/16)`.
* **family** `TorusEuler.frequencySchedule_fullOrder_wave_budget` and
  `TorusEuler.frequencySchedule_fullOrder_parent_budget`: for `μ ≥ 1`, `C ≤ μ`, `b ≥ 1` and every
  `P`, `C (μ⁹)^(b(P+2)) ≤ (μ^K(q))^((P+2)/32)` and `C μ^(5(P+1)+1) ≤ (μ^K(q))^(P+2)`.
* **family** `TorusEuler.frequencySchedule_lowOrder_tail_budget`: for `freq ≥ 1`, `b ≥ 1` and
  `m ≤ q ≤ qNext`, `freq^(5m) next^(-5) ≤ next^(-4)`.
* **family** `TorusEuler.frequencySchedule_residual_budget`: for `freq ≥ 2` and `b ≥ 1`,
  `2 freq^(2+1/16) next^(-4) ≤ next^(-7/2)`. This is (7.11).

## Relations

The exponent and the bound (1.15) are `frequencyExponent` and
`frequencySchedule_log_bound_of_maxima` (`Euler.Torus.Schedule.FrequencySchedule`).

The five absorptions are used in `Euler.Torus.Induction.StepNumericalBudgets`, which lists the
numerical inequalities of a step, in `Euler.Torus.Induction.ChildEstimates` and in
`Euler.Torus.Hierarchy.PhysicalVelocityBounds`. `frequencySchedule_halfLength_bounds` is used by
`InductiveEulerParameters.exists_lifetime_threshold` (`Euler.Torus.Induction.StageConstruction`)
and in `Euler.Torus.Limit.InductiveStages`. The convergence of the activation
times from `4 τ_{j+1} ≤ τ_j` is `activationTimes_converge`
(`Euler.Torus.Schedule.ActivationTimes`).

## What stays open

The threshold `N₀` of (7.7) is not computed, but it is one number: it does not depend on `b`,
on `B` or on the sequences. That the constants `C` of the steps are at most `μ` is the choice of
the threshold function, made in `Euler.Torus.Schedule.ThresholdSelection`. The lemmas say
nothing about the fields; they are used where the bounds of Sections 5 and 7 are combined.
-/

@[expose] public section

open Filter

namespace TorusEuler

private theorem threeHundredTwenty_le_frequencyExponent {b q : ℕ} (hb : 1 ≤ b) :
    320 ≤ frequencyExponent b q := by
  change 320 * 1 * 1 ≤ 320 * b * (q + 1)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 320 hb) (Nat.succ_pos _)

private theorem parentScale_power_budget {μ C : ℝ} {b n : ℕ}
    (hμ : 1 ≤ μ) (hC : C ≤ μ) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    C * (μ ^ 9) ^ (b * n) ≤ μ ^ (10 * b * n) := by
  have hbn : 1 ≤ b * n := by
    simpa using Nat.mul_le_mul hb hn
  calc
    C * (μ ^ 9) ^ (b * n) ≤ μ * (μ ^ 9) ^ (b * n) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = μ ^ (1 + 9 * (b * n)) := by
      rw [pow_add μ 1, pow_one, pow_mul μ 9]
    _ ≤ μ ^ (10 * b * n) := by
      apply pow_le_pow_right₀ hμ
      rw [Nat.mul_assoc]
      omega

/-- The constant in the low-order mean estimate of §7 is absorbed for
every spatial order `m ≤ q_j`. For `μ ≥ 1`, `C ≤ μ`, `b ≥ 1` and `m ≤ q`,
`C * (μ ^ 9) ^ (b * (m + 2)) ≤ (μ ^ frequencyExponent b q) ^ (1/16)`. With `D = μ ^ 9` and the new
frequency `λ = μ ^ K(q)` this is the bound `C D^{b(m+2)} ≤ λ^(1/16)` of item 5 of the proof of
Theorem 7.1 of the paper, which makes the mean part of the increment small in `C^{m,1/2}` for
`m ≤ q_j`. The proof: the left side is at most `μ ^ (10 * b * (m + 2))`, and
`10 * b * (m + 2) ≤ K(q) / 16` when `m ≤ q`. -/
theorem frequencySchedule_lowOrder_mean_budget {μ C : ℝ} {b q m : ℕ}
    (hμ : 1 ≤ μ) (hC : C ≤ μ) (hb : 1 ≤ b) (hm : m ≤ q) :
    C * (μ ^ 9) ^ (b * (m + 2)) ≤
      (μ ^ frequencyExponent b q) ^ (1 / 16 : ℝ) := by
  refine (parentScale_power_budget hμ hC hb (by omega : 1 ≤ m + 2)).trans ?_
  rw [← Real.rpow_natCast μ (10 * b * (m + 2)),
    ← Real.rpow_natCast μ (frequencyExponent b q), ← Real.rpow_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hμ
  push_cast [frequencyExponent]
  have hmq : (m : ℝ) ≤ q := by exact_mod_cast hm
  have hq : (0 : ℝ) ≤ q := by positivity
  have hmul := mul_le_mul_of_nonneg_left
    (show (m : ℝ) + 2 ≤ 2 * (q + 1) by linarith) (show (0 : ℝ) ≤ b by positivity)
  nlinarith only [hmul]

/-- The factor at the full depth `P` in the §7 high-norm estimate. For `μ ≥ 1`, `C ≤ μ` and
`b ≥ 1`, `C * (μ ^ 9) ^ (b * (P + 2)) ≤ (μ ^ frequencyExponent b q) ^ ((P + 2) / 32)`, for every
`P`. In item 4 of the proof of Theorem 7.1 of the paper this bounds the factor
`C D^{b(P+2)}` of (5.48) by `λ^((P+2)/32)`, for the size of the wave in `C^{P,1/2}`. The proof
compares exponents of `μ`, with `K(q) ≥ 320 b`. -/
theorem frequencySchedule_fullOrder_wave_budget {μ C : ℝ} {b q P : ℕ}
    (hμ : 1 ≤ μ) (hC : C ≤ μ) (hb : 1 ≤ b) :
    C * (μ ^ 9) ^ (b * (P + 2)) ≤
      (μ ^ frequencyExponent b q) ^ (((P : ℝ) + 2) / 32) := by
  refine (parentScale_power_budget hμ hC hb (by omega : 1 ≤ P + 2)).trans ?_
  rw [← Real.rpow_natCast μ (10 * b * (P + 2)),
    ← Real.rpow_natCast μ (frequencyExponent b q), ← Real.rpow_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hμ
  push_cast [frequencyExponent]
  have hq : (0 : ℝ) ≤ q := by positivity
  have hmul := mul_nonneg hq (show 0 ≤ (b : ℝ) * (P + 2) from by positivity)
  nlinarith only [hmul]

/-- The parent Bernstein cost through order `P` fits in the new frequency. For `μ ≥ 1`, `C ≤ μ`
and `b ≥ 1`, `C * μ ^ (5 * (P + 1) + 1) ≤ (μ ^ frequencyExponent b q) ^ (P + 2)`, for every `P`. In
item 4 of the proof of Theorem 7.1 of the paper this is the bound
`C_P μ^(5(P+1)+1) ≤ λ^(P+2)` for the parent in `C^{P,1/2}`, whose frequencies are at most
`2 μ⁵`. The proof uses `K(q) ≥ 6`. -/
theorem frequencySchedule_fullOrder_parent_budget {μ C : ℝ} {b q P : ℕ}
    (hμ : 1 ≤ μ) (hC : C ≤ μ) (hb : 1 ≤ b) :
    C * μ ^ (5 * (P + 1) + 1) ≤ (μ ^ frequencyExponent b q) ^ (P + 2) := by
  have hK : 6 ≤ frequencyExponent b q :=
    (by decide : 6 ≤ 320).trans (threeHundredTwenty_le_frequencyExponent hb)
  calc
    C * μ ^ (5 * (P + 1) + 1) ≤ μ * μ ^ (5 * (P + 1) + 1) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = μ ^ (1 + (5 * (P + 1) + 1)) := by rw [pow_add μ 1, pow_one]
    _ ≤ μ ^ (frequencyExponent b q * (P + 2)) := by
      apply pow_le_pow_right₀ hμ
      exact (show 1 + (5 * (P + 1) + 1) ≤ 6 * (P + 2) by omega).trans
        (Nat.mul_le_mul_right _ hK)
    _ = _ := pow_mul _ _ _

/-- Multiplying by the variable derivative cost of the cutoff still
leaves the fourth inverse power of the next frequency. For `freq ≥ 1`, `b ≥ 1` and
`m ≤ q ≤ qNext`, with `next = freq ^ frequencyExponent b qNext`,
`freq ^ (5 * m) * next ^ (-5) ≤ next ^ (-4)`. In item 5 of the proof of Theorem 7.1 of the paper
this is `λ^(5 q_j) λ_{j+1}^(-5) ≤ λ_{j+1}^(-4)` for the Fourier tail in `C^{m,1/2}`. The proof:
`5 * m ≤ K(qNext)`, so `freq ^ (5 * m) ≤ next`. -/
theorem frequencySchedule_lowOrder_tail_budget {freq : ℝ} {b q qNext m : ℕ}
    (hfreq : 1 ≤ freq) (hb : 1 ≤ b) (hm : m ≤ q) (hq : q ≤ qNext) :
    freq ^ (5 * m) * (freq ^ frequencyExponent b qNext) ^ (-5 : ℝ) ≤
      (freq ^ frequencyExponent b qNext) ^ (-4 : ℝ) := by
  let next := freq ^ frequencyExponent b qNext
  have hnext : 0 < next := pow_pos (zero_lt_one.trans_le hfreq) _
  have hK : 5 * m ≤ frequencyExponent b qNext := by
    have hmq := hm.trans hq
    calc
      5 * m ≤ 320 * 1 * (qNext + 1) := by omega
      _ ≤ frequencyExponent b qNext := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
  change freq ^ (5 * m) * next ^ (-5 : ℝ) ≤ next ^ (-4 : ℝ)
  calc
    _ ≤ next * next ^ (-5 : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hfreq hK) (Real.rpow_nonneg hnext.le _)
    _ = next ^ (1 : ℝ) * next ^ (-5 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hnext]; norm_num

/-- The scalar absorption at the end of the expansion residual estimate. For `freq ≥ 2` and
`b ≥ 1`, with `next = freq ^ frequencyExponent b qNext`,
`2 * freq ^ (2 + 1/16) * next ^ (-4) ≤ next ^ (-7/2)`. This is the second inequality of (7.11) of
the paper, which bounds the residual of the approximate solution by `λ_{j+1}^(-7/2)`. The
proof: `2 * freq ^ (2 + 1/16) ≤ freq ^ (3 + 1/16) ≤ next ^ (1/2)`, because `K(qNext) ≥ 7`. -/
theorem frequencySchedule_residual_budget {freq : ℝ} {b qNext : ℕ}
    (hfreq : 2 ≤ freq) (hb : 1 ≤ b) :
    2 * freq ^ (2 + 1 / 16 : ℝ) * (freq ^ frequencyExponent b qNext) ^ (-4 : ℝ) ≤
      (freq ^ frequencyExponent b qNext) ^ (-7 / 2 : ℝ) := by
  let next := freq ^ frequencyExponent b qNext
  have hf : 0 < freq := by linarith
  have hnext : 0 < next := pow_pos hf _
  have hK : 7 ≤ frequencyExponent b qNext :=
    (by decide : 7 ≤ 320).trans (threeHundredTwenty_le_frequencyExponent hb)
  have hhalf : freq ^ (3 + 1 / 16 : ℝ) ≤ next ^ (1 / 2 : ℝ) := by
    dsimp [next]
    rw [← Real.rpow_natCast freq (frequencyExponent b qNext), ← Real.rpow_mul hf.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hk : (7 : ℝ) ≤ (frequencyExponent b qNext : ℝ) := by exact_mod_cast hK
    linarith
  have hcoef : 2 * freq ^ (2 + 1 / 16 : ℝ) ≤ freq ^ (3 + 1 / 16 : ℝ) := by
    calc
      _ ≤ freq * freq ^ (2 + 1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_right hfreq (Real.rpow_nonneg hf.le _)
      _ = freq ^ (1 : ℝ) * freq ^ (2 + 1 / 16 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hf]; norm_num
  change _ * next ^ (-4 : ℝ) ≤ next ^ (-7 / 2 : ℝ)
  calc
    _ ≤ next ^ (1 / 2 : ℝ) * next ^ (-4 : ℝ) :=
      mul_le_mul_of_nonneg_right (hcoef.trans hhalf) (Real.rpow_nonneg hnext.le _)
    _ = _ := by rw [← Real.rpow_add hnext]; norm_num

/-- The half length of the wave-`i+1` endpoint interval. The frequency
index `i` is one less than the wave index. It is
`freq i ^ (-1/8) * (4 * log (freq (i + 3))) ^ 3`, the number `τ_{i+1} = λ_i^(-1/8) L_{i+2}³` of
§7 of the paper. Wave `i + 1` is posed on the time interval from its activation time `t` to
`t + 2 τ`, and the next wave is activated within `τ` of `t`. -/
noncomputable def inductionHalfLength (freq : ℕ → ℝ) (i : ℕ) : ℝ :=
  freq i ^ (-1 / 8 : ℝ) * (4 * Real.log (freq (i + 3))) ^ 3

private theorem eventually_log_six_le_rpow :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (6 : ℕ) ≤ x ^ (1 / 16 : ℝ) := by
  filter_upwards
    [(isLittleO_log_rpow_rpow_atTop 6 (show (0 : ℝ) < 1 / 16 by norm_num)).eventuallyLE,
      eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx
  rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hx₀ _)] at hx

/-- The actual schedule (1.14) gives the two lifetime inequalities (7.7)
uniformly once its initial frequency exceeds a common threshold. There is a real number `N₀`
such that, for every `b ≥ 1` and all sequences `q`, `freq`, `B` with `q 1 = 1`, `B 1 ≤ freq 0`,
`N₀ ≤ freq 0`, the recurrence and the maxima of (1.14), `B s > 0` and
`4 * K(s + 1) ^ 3 ≤ log (B s)` for `s ≥ 1`, the half lengths `τ i = inductionHalfLength freq i`
satisfy `0 < τ i`, `τ i ≤ freq i ^ (-1/16)` and `4 * τ (i + 1) ≤ τ i` for all `i`.

This is (7.7) of the paper. It makes the time intervals of the waves nested and their lengths
summable, so that the activation times converge. The proof uses (1.15) for
`L³ ≤ (log freq i) ^ 6 ≤ freq i ^ (1/16)` and `freq (i + 1) ≥ freq i ^ 4` for the second
inequality. -/
theorem frequencySchedule_halfLength_bounds :
    ∃ N₀ : ℝ, ∀ (b : ℕ) (q : ℕ → ℕ) (B freq : ℕ → ℝ),
      1 ≤ b → q 1 = 1 → B 1 ≤ freq 0 → N₀ ≤ freq 0 →
      (∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1))) →
      (∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2))) →
      (∀ s, 1 ≤ s → 0 < B s) →
      (∀ s, 1 ≤ s → 4 * (frequencyExponent b (s + 1) : ℝ) ^ 3 ≤ Real.log (B s)) →
      ∀ i, 0 < inductionHalfLength freq i ∧
        inductionHalfLength freq i ≤ freq i ^ (-1 / 16 : ℝ) ∧
        4 * inductionHalfLength freq (i + 1) ≤ inductionHalfLength freq i := by
  -- the threshold: beyond `R` the sixth power of the logarithm is below the power `1/16`
  obtain ⟨R, hR⟩ := eventually_atTop.1 eventually_log_six_le_rpow
  refine ⟨max R (max ((4 : ℝ) ^ 8) (Real.exp 1)), ?_⟩
  intro b q B freq hb hq hInit hLarge hFreq hMax hBPos hFloor
  have hexp₀ : Real.exp 1 ≤ freq 0 :=
    (le_max_right ((4 : ℝ) ^ 8) (Real.exp 1)).trans ((le_max_right _ _).trans hLarge)
  have hone₀ : 1 ≤ freq 0 := by
    calc
      1 ≤ Real.exp 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (zero_le_one : (0 : ℝ) ≤ 1)
      _ ≤ freq 0 := hexp₀
  have hmono := frequencySchedule_frequency_mono b q freq hb hone₀ hFreq
  have hbot (i : ℕ) : freq 0 ≤ freq i := hmono (Nat.zero_le i)
  have hfreq (i : ℕ) : 1 ≤ freq i := hone₀.trans (hbot i)
  have hpos (i : ℕ) : 0 < freq i := zero_lt_one.trans_le (hfreq i)
  have hlog (i : ℕ) : 1 ≤ Real.log (freq i) := by
    have h := Real.log_le_log (Real.exp_pos 1) (hexp₀.trans (hbot i))
    rwa [Real.log_exp] at h
  -- the bound (1.15) for the gain
  have hbudget (i : ℕ) : 4 * Real.log (freq (i + 3)) ≤ (Real.log (freq i)) ^ 2 :=
    frequencySchedule_log_bound_of_maxima b q B freq (fun j => 4 * Real.log (freq (j + 1)))
      hb hq hInit hFreq (fun _ => rfl) hMax hBPos hFloor i
  -- the first inequality of (7.7)
  have hupper (i : ℕ) : inductionHalfLength freq i ≤ freq i ^ (-1 / 16 : ℝ) := by
    have hlog6 := hR _ ((le_max_left R _).trans (hLarge.trans (hbot i)))
    have hg : (4 * Real.log (freq (i + 3))) ^ 3 ≤ (Real.log (freq i)) ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]
      exact pow_le_pow_left₀ (by linarith [hlog (i + 3)]) (hbudget i) 3
    unfold inductionHalfLength
    calc
      _ ≤ freq i ^ (-1 / 8 : ℝ) * freq i ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left (hg.trans hlog6) (Real.rpow_nonneg (hpos i).le _)
      _ = _ := by rw [← Real.rpow_add (hpos i)]; norm_num
  intro i
  have hgain : 1 ≤ (4 * Real.log (freq (i + 3))) ^ 3 :=
    one_le_pow₀ (by linarith [hlog (i + 3)])
  refine ⟨mul_pos (Real.rpow_pos_of_pos (hpos i) _) (zero_lt_one.trans_le hgain), hupper i, ?_⟩
  -- the second inequality of (7.7), from `freq (i + 1) ≥ freq i ^ 4` and `freq i ^ (1/8) ≥ 4`
  have hK : 4 ≤ frequencyExponent b (q (i + 1)) :=
    (by decide : 4 ≤ 320).trans (threeHundredTwenty_le_frequencyExponent hb)
  have hgap : freq i ^ (4 : ℕ) ≤ freq (i + 1) := by
    rw [hFreq]
    exact pow_le_pow_right₀ (hfreq i) hK
  have hcut : 4 ≤ freq i ^ (1 / 8 : ℝ) := by
    have hbase : (4 : ℝ) ^ (8 : ℕ) ≤ freq i :=
      (le_max_left _ (Real.exp 1)).trans ((le_max_right R _).trans (hLarge.trans (hbot i)))
    have h := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  calc
    _ ≤ 4 * freq (i + 1) ^ (-1 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_left (hupper (i + 1)) (by norm_num)
    _ ≤ 4 * (freq i ^ (4 : ℕ)) ^ (-1 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (pow_pos (hpos i) _) hgap (by norm_num)) (by norm_num)
    _ = 4 * freq i ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos i).le]
      norm_num
    _ ≤ freq i ^ (1 / 8 : ℝ) * freq i ^ (-1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hcut (Real.rpow_nonneg (hpos i).le _)
    _ = freq i ^ (-1 / 8 : ℝ) := by rw [← Real.rpow_add (hpos i)]; norm_num
    _ ≤ inductionHalfLength freq i := le_mul_of_one_le_right (Real.rpow_nonneg (hpos i).le _) hgain

end TorusEuler
