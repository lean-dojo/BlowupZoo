/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductionScales.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Schedule.FrequencySchedule
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scales of a step: the width, the ratio of the couplings, the crossing and the first coupling

The ratio of the couplings prescribed for a wave is `ε = L⁻²`, with `L` its gain
(`couplingRatioOfGain`), and each gain is at least `640` times the one before
(`frequencySchedule_gain_ratio`). `TorusEuler.couplingRatioOfGain_step` deduces, for `L > 0` and
`640 L ≤ LNext`, that `ε' = LNext⁻²` satisfies `ε' ≤ ε / 32` and `(ε ε')^(-1/2) = L LNext ≤ LNext²`.
`Euler.Torus.Amplification.LaterPhysicalAmplification` uses it to place the crossing of a later wave
in the first half of its interval, and `Euler.Torus.Induction.CumulativeCouplings` to keep the first
coupling between `π` and `4π`.

## Motivation

Why can each wave hand over to the next one within the first half of its time interval, with a
first coupling that stays between `π` and `4π`? Item 3 of the proof of Theorem 7.1 of the paper
(Subsection 7.2) rests on a few relations between the numbers of the schedule (1.14). The ratio
of the couplings of wave `j` is `ε_{j-1} = L_j⁻²`, and `L_{j+1}/L_j = K_{j+2} ≥ 640` gives (7.9),
`ε_j ≤ ε_{j-1}/32`, and `(ε_{j-1} ε_j)^(-1/2) = L_j L_{j+1} ≤ L_{j+1}²`. So the crossing, which
occurs within the scaled time `2 (ε_{j-1} ε_j)^(-1/2)`, occurs within `τ_j` in physical time.
The first coupling changes by `|log (ν_j/ν_{j-1})| ≤ 2 ε_{j-1}` at each crossing, and summing
from `ν₁ = 2π` keeps it in `[π, 4π]`. While the switch acts, `γ ≤ e^(3 - L_j) = e³ λ_{j+1}^(-4)`.
This module proves these relations, together with the identity `λ^(-3/4) h = λ^(-5/4)` for the
width `h = λ^(-1/2)` of the profile (Subsection 5.1). They are the profile scale, the crossing
clock and the cumulative coupling estimates of §7.

## The idea

All statements are computations with logarithms and powers. Since `λ_{i+2} = λ_{i+1}^K`, the
gains `L_i = 4 log λ_{i+1}` satisfy `L_{i+1} = K L_i` with `K ≥ 640`, which gives the statements
about `ε = L⁻²`. For the crossing, `2 L L' / r ≤ 2 L'² / (c μ^(1/8)) ≤ μ^(-1/8) L'³` as soon as
`L' ≥ 2/c`. For the first coupling, `2 ε_i ≤ 4 (ε_i - ε_{i+1})` because `ε_{i+1} ≤ ε_i/32`, so
the sum of the changes of `log ν` telescopes and is at most `4 ε₀`; if `4 ε₀ ≤ log 2` the
coupling stays within a factor two of its first value `2π`.

## Main results

* **definition** `TorusEuler.couplingRatioOfGain`: the ratio `ε = L⁻²` that belongs to a gain
  `L`.
* **family** `TorusEuler.frequencySchedule_gain_ratio`: for `b ≥ 1`, `q (i + 2) ≥ 1`,
  `freq (i + 1) > 1`, `freq (i + 2) = freq (i + 1)^K(q (i + 2))` and `L j = 4 log (freq (j + 1))`,
  one has `L (i + 1)/L i = K(q (i + 2))` and `640 L i ≤ L (i + 1)`.
* **lemma** `TorusEuler.couplingRatioOfGain_step`: for `L > 0` and `640 L ≤ L'`, with `ε = L⁻²`
  and `ε' = L'⁻²`: `ε' = (L/L')² ε`, `ε' ≤ ε/32`, `(ε ε')^(-1/2) = L L'` and `L L' ≤ L'²`. This
  contains (7.9).
* **lemma** `TorusEuler.crossingClock_le_endpointHalfLength`: for `μ > 0`, `c > 0`, `L > 0`,
  `640 L ≤ L'`, `r ≥ c μ^(1/8)` and `L' ≥ 2/c`, one has
  `2 (ε ε')^(-1/2) / r ≤ μ^(-1/8) L'³`.
* **lemma** `TorusEuler.firstCoupling_pi_bounds` and
  `TorusEuler.firstCoupling_cumulative_log_bound`: for sequences `ν > 0` and `ε ≥ 0` with
  `ε (i + 1) ≤ ε i/32` and `|log (ν (i + 1)/ν i)| ≤ 2 ε i`, one has `|log (ν n/ν 0)| ≤ 4 ε 0` for
  all `n`; if moreover `ν 0 = 2π` and `4 ε 0 ≤ log 2`, then `π ≤ ν n ≤ 4π`.
* **lemma** `TorusEuler.profileWidth_and_seedScale`: for `freq ≥ 1` the width
  `h = freq^(-1/2)` satisfies `0 < h ≤ 1` and `freq^(-3/4) h = freq^(-5/4)`.
* **lemma** `TorusEuler.frequencySchedule_switchGain`: for `freq > 0`,
  `exp(3 - 4 log freq) = e³ freq⁻⁴`.

## Relations

The exponent `K` is `frequencyExponent` (`Euler.Torus.Schedule.FrequencySchedule`).

`frequencySchedule_gain_ratio`, `couplingRatioOfGain_step` and
`crossingClock_le_endpointHalfLength` are used in
`Euler.Torus.Amplification.LaterPhysicalAmplification`, where the crossing of a later wave is
placed in the first half of its interval. The two statements on the first coupling are used in
`Euler.Torus.Induction.CumulativeCouplings`, which applies them to the crossings of a finite
sequence of steps; `InductiveEulerPrefix.next_coupling_bounds`
(`Euler.Torus.Induction.StageConstruction`) is the resulting bound `π ≤ ν ≤ 4π`.
`frequencySchedule_switchGain` is used in `Euler.Torus.Induction.WaveSwitchBound` for (7.10), and
`profileWidth_and_seedScale` in `Euler.Torus.Launch.FirstWaveDerivativeBudgets` and
`Euler.Torus.Amplification.LocalizedAmplitudeComparison`. The ratio `couplingRatioOfGain` is
used in the hypotheses of `Euler.Torus.Schedule.InductionAmplificationSmallness`.

## What stays open

The inputs are facts about the waves, proved elsewhere: the lower bound `r ≥ c μ^(1/8)` for the
rate, the bound `|log (ν_j/ν_{j-1})| ≤ 2 ε_{j-1}` at a crossing (Lemma 2.5 and Proposition 2.6),
and the smallness `4 ε₁ ≤ log 2`, which holds for `N` large. Nothing here is specific to the
fields of the construction.
-/

@[expose] public section

namespace TorusEuler

/-- The profile width lies in the range of Lemma 3.1. Its product with
the normalized seed scale is the leading velocity scale in §5. For `freq ≥ 1` the width
`h = freq ^ (-1/2)` satisfies `0 < h ≤ 1`, and `freq ^ (-3/4) * h = freq ^ (-5/4)`. In
Subsection 5.1 of the paper the seed has size `λ^(-3/4)` and the profile `F_h` has size `h`, so
the leading wave has size `λ^(-5/4)`. The bounds for the leading wave take the width and this
identity from here. It is a computation with real powers. -/
theorem profileWidth_and_seedScale {freq : ℝ} (hfreq : 1 ≤ freq) :
    let h := freq ^ (-1 / 2 : ℝ)
    (0 < h ∧ h ≤ 1) ∧ freq ^ (-3 / 4 : ℝ) * h = freq ^ (-5 / 4 : ℝ) := by
  have hpos : 0 < freq := zero_lt_one.trans_le hfreq
  dsimp only
  refine ⟨⟨Real.rpow_pos_of_pos hpos _, Real.rpow_le_one_of_one_le_of_nonpos hfreq (by norm_num)⟩, ?_⟩
  rw [← Real.rpow_add hpos]
  congr 1
  norm_num

/-- The exact ratio of successive logarithmic gains used at the next activation. Let `b ≥ 1`,
`q (i + 2) ≥ 1`, `freq (i + 1) > 1`, `freq (i + 2) = freq (i + 1) ^ K(q (i + 2))` with
`K = frequencyExponent b`, and `L j = 4 * log (freq (j + 1))` for all `j`. Then
`L (i + 1) / L i = K(q (i + 2))` and `640 * L i ≤ L (i + 1)`. This is `L_{j+1}/L_j = K_{j+2} ≥ 640`
in item 3 of the proof of Theorem 7.1 of the paper, from which (7.9) follows. The proof takes
the logarithm of the recurrence; `K(s) ≥ 640` for `s ≥ 1`. -/
theorem frequencySchedule_gain_ratio
    (b : ℕ) (q : ℕ → ℕ) (freq L : ℕ → ℝ) (i : ℕ)
    (hb : 1 ≤ b) (hq : 1 ≤ q (i + 2)) (hpos : 1 < freq (i + 1))
    (hfreq : freq (i + 2) = freq (i + 1) ^ frequencyExponent b (q (i + 2)))
    (hL : ∀ j, L j = 4 * Real.log (freq (j + 1))) :
    L (i + 1) / L i = (frequencyExponent b (q (i + 2)) : ℝ) ∧ 640 * L i ≤ L (i + 1) := by
  have hLpos : 0 < L i := by
    rw [hL i]
    exact mul_pos (by norm_num) (Real.log_pos hpos)
  have hstep : L (i + 1) = (frequencyExponent b (q (i + 2)) : ℝ) * L i := by
    rw [hL (i + 1), hL i, hfreq, Real.log_pow]
    ring
  have hK : 640 ≤ frequencyExponent b (q (i + 2)) := by
    unfold frequencyExponent
    change 320 * 1 * 2 ≤ 320 * b * (q (i + 2) + 1)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 320 hb) (by omega)
  constructor
  · rw [hstep, mul_div_cancel_right₀ _ hLpos.ne']
  · rw [hstep]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hLpos.le

/-- The prescribed coupling ratio is the reciprocal of the squared gain: `ε = L⁻²`. In the
schedule (1.14) of the paper the ratio of the couplings at which wave `j` starts is
`ε_{j-1} = L_j⁻²`, so that the gain `exp(ε^(-1/2))` of the amplification is `exp(L_j)`, a fixed
power of the next frequency. -/
noncomputable def couplingRatioOfGain (L : ℝ) : ℝ := (L ^ 2)⁻¹

/-- The ratio bound and crossing clock used to place the next activation
before the midpoint of the current interval. Let `L > 0` and `640 * L ≤ LNext`, and write
`ε = L⁻²` and `ε' = LNext⁻²` for the two ratios. Then `ε' = (L / LNext) ^ 2 * ε`, `ε' ≤ ε / 32`,
`(ε * ε') ^ (-1/2) = L * LNext` and `L * LNext ≤ LNext ^ 2`. The first two statements are (7.9)
of the paper, which Proposition 2.6 requires of the next ratio. The last two bound the scaled
time `2 (ε ε')^(-1/2)` by which the crossing occurs. The proof is a computation with
`L / LNext ≤ 1/640`. -/
theorem couplingRatioOfGain_step {L LNext : ℝ} (hL : 0 < L) (hstep : 640 * L ≤ LNext) :
    couplingRatioOfGain LNext =
        (L / LNext) ^ 2 * couplingRatioOfGain L ∧
      couplingRatioOfGain LNext ≤ couplingRatioOfGain L / 32 ∧
      (couplingRatioOfGain L * couplingRatioOfGain LNext) ^ (-1 / 2 : ℝ) =
        L * LNext ∧ L * LNext ≤ LNext ^ 2 := by
  have hNext : 0 < LNext := lt_of_lt_of_le (by positivity : 0 < 640 * L) hstep
  have hmono : L ≤ LNext := by linarith
  have hformula : couplingRatioOfGain LNext = (L / LNext) ^ 2 * couplingRatioOfGain L := by
    unfold couplingRatioOfGain
    field_simp [hL.ne', hNext.ne']
  refine ⟨hformula, ?_, ?_, ?_⟩
  · have hratio : L / LNext ≤ 1 / 640 := by
      apply (div_le_iff₀ hNext).2
      linarith
    have hsq : (L / LNext) ^ 2 ≤ 1 / 32 :=
      (pow_le_pow_left₀ (div_nonneg hL.le hNext.le) hratio 2).trans (by norm_num)
    rw [hformula]
    calc
      _ ≤ (1 / 32) * couplingRatioOfGain L :=
        mul_le_mul_of_nonneg_right hsq (by unfold couplingRatioOfGain; positivity)
      _ = _ := by ring
  · have hnonneg : 0 ≤ couplingRatioOfGain L * couplingRatioOfGain LNext := by
      unfold couplingRatioOfGain
      positivity
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hnonneg, ← Real.sqrt_eq_rpow]
    unfold couplingRatioOfGain
    rw [← mul_inv, ← mul_pow, Real.sqrt_inv, Real.sqrt_sq (mul_nonneg hL.le hNext.le), inv_inv]
  · rw [sq]
    exact mul_le_mul_of_nonneg_right hmono hNext.le

/-- The error in the accumulated logarithm of the first coupling is
bounded by four times the initial ratio. Index zero denotes wave one. Let `ν` and `ε` be real
sequences with `ν i > 0`, `ε i ≥ 0`, `ε (i + 1) ≤ ε i / 32` and
`|log (ν (i + 1) / ν i)| ≤ 2 * ε i` for all `i`. Then `|log (ν n / ν 0)| ≤ 4 * ε 0` for all `n`.
In item 3 of the proof of Theorem 7.1 of the paper, `ν` is the first coupling at the successive
crossings and `ε` the ratio of the couplings. The proof: `2 * ε i ≤ 4 * (ε i - ε (i + 1))`, and
the sum telescopes. -/
theorem firstCoupling_cumulative_log_bound
    (ν ε : ℕ → ℝ) (hν : ∀ i, 0 < ν i) (hε : ∀ i, 0 ≤ ε i)
    (hratio : ∀ i, ε (i + 1) ≤ ε i / 32)
    (hlocal : ∀ i, |Real.log (ν (i + 1) / ν i)| ≤ 2 * ε i) (n : ℕ) :
    |Real.log (ν n / ν 0)| ≤ 4 * ε 0 := by
  have hsum : ∑ i ∈ Finset.range n, Real.log (ν (i + 1) / ν i) =
      Real.log (ν n / ν 0) := by
    simp_rw [Real.log_div (hν _).ne' (hν _).ne']
    exact Finset.sum_range_sub (fun i => Real.log (ν i)) n
  calc
    |Real.log (ν n / ν 0)| = |∑ i ∈ Finset.range n, Real.log (ν (i + 1) / ν i)| := by rw [hsum]
    _ ≤ ∑ i ∈ Finset.range n, |Real.log (ν (i + 1) / ν i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, 4 * (ε i - ε (i + 1)) := by
      refine Finset.sum_le_sum fun i _ => (hlocal i).trans ?_
      linarith [hratio i, hε i]
    _ = 4 * ε 0 - 4 * ε n := by
      have htel := Finset.sum_range_sub (fun i => -(4 * ε i)) n
      simpa only [neg_sub_neg, ← mul_sub] using htel
    _ ≤ 4 * ε 0 := by linarith [hε n]

/-- The scalar part of the conversion of the normalized crossing bracket to
the first half of the endpoint interval in §7. Let `μ > 0`, `c > 0`, `L > 0`,
`640 * L ≤ LNext`, `r ≥ c * μ ^ (1/8)` and `LNext ≥ 2 / c`, and write `ε = L⁻²`, `ε' = LNext⁻²`.
Then `2 * (ε * ε') ^ (-1/2) / r ≤ μ ^ (-1/8) * LNext ^ 3`. The left side is the physical time by
which the crossing of Proposition 2.6 of the paper occurs, and the right side is the half
length `τ_j`; so the next wave is activated in the first half of the interval. The proof uses
`(ε * ε') ^ (-1/2) = L * LNext ≤ LNext ^ 2` and `2 ≤ c * LNext`. -/
theorem crossingClock_le_endpointHalfLength
    {μ r c L LNext : ℝ} (hμ : 0 < μ) (hc : 0 < c) (hL : 0 < L)
    (hstep : 640 * L ≤ LNext) (hr : c * μ ^ (1 / 8 : ℝ) ≤ r)
    (hlarge : 2 / c ≤ LNext) :
    2 * (couplingRatioOfGain L * couplingRatioOfGain LNext) ^ (-1 / 2 : ℝ) / r ≤
      μ ^ (-1 / 8 : ℝ) * LNext ^ 3 := by
  have hNext : 0 < LNext := (show 0 < 640 * L by positivity).trans_le hstep
  have hrpos : 0 < r := (mul_pos hc (Real.rpow_pos_of_pos hμ _)).trans_le hr
  rw [(couplingRatioOfGain_step hL hstep).2.2.1, div_le_iff₀ hrpos]
  calc
    _ = 2 * (L * LNext) := rfl
    _ ≤ 2 * LNext ^ 2 := mul_le_mul_of_nonneg_left
      (couplingRatioOfGain_step hL hstep).2.2.2 (by norm_num)
    _ ≤ (c * LNext) * LNext ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [mul_comm]
      exact (div_le_iff₀ hc).1 hlarge
    _ = (μ ^ (-1 / 8 : ℝ) * LNext ^ 3) * (c * μ ^ (1 / 8 : ℝ)) := by
      have hcancel : μ ^ (-1 / 8 : ℝ) * μ ^ (1 / 8 : ℝ) = 1 := by
        rw [← Real.rpow_add hμ]
        norm_num
      calc
        _ = (c * LNext ^ 3) * 1 := by ring
        _ = (c * LNext ^ 3) * (μ ^ (-1 / 8 : ℝ) * μ ^ (1 / 8 : ℝ)) := by rw [hcancel]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

/-- The cumulative log estimate keeps the first coupling in the interval
used at later activations. Let `ν` and `ε` be real sequences with `ν i > 0`, `ε i ≥ 0`,
`ε (i + 1) ≤ ε i / 32` and `|log (ν (i + 1) / ν i)| ≤ 2 * ε i` for all `i`. If `ν 0 = 2π` and
`4 * ε 0 ≤ log 2`, then `π ≤ ν n ≤ 4π` for all `n`. This is the bound `π ≤ ν_j ≤ 4π` of (7.3) of
the paper, which every later wave needs for its first coupling. It follows from
`firstCoupling_cumulative_log_bound`: the coupling stays within a factor two of `2π`. -/
theorem firstCoupling_pi_bounds
    (ν ε : ℕ → ℝ) (hν : ∀ i, 0 < ν i) (hε : ∀ i, 0 ≤ ε i)
    (hratio : ∀ i, ε (i + 1) ≤ ε i / 32)
    (hlocal : ∀ i, |Real.log (ν (i + 1) / ν i)| ≤ 2 * ε i)
    (hstart : ν 0 = 2 * Real.pi) (hsmall : 4 * ε 0 ≤ Real.log 2) (n : ℕ) :
    Real.pi ≤ ν n ∧ ν n ≤ 4 * Real.pi := by
  have hb := abs_le.mp ((firstCoupling_cumulative_log_bound ν ε hν hε hratio hlocal n).trans hsmall)
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hratio_pos : 0 < ν n / (2 * Real.pi) := div_pos (hν n) hp
  rw [hstart] at hb
  have hlog_half : Real.log (1 / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlow : 1 / 2 ≤ ν n / (2 * Real.pi) := by
    apply (Real.log_le_log_iff (by norm_num) hratio_pos).1
    rw [hlog_half]
    exact hb.1
  have hupp : ν n / (2 * Real.pi) ≤ 2 :=
    (Real.log_le_log_iff hratio_pos (by norm_num)).1 hb.2
  constructor
  · have h := (le_div_iff₀ hp).1 hlow
    linarith
  · have h := (div_le_iff₀ hp).1 hupp
    linarith

/-- The gain prescribed in (1.14) gives the fourth inverse power used in the
cutoff residual during activation. For `freq > 0`, `exp(3 - 4 * log freq) = e³ * (freq ^ 4)⁻¹`.
With `freq = λ_{j+1}` and the gain `L_j = 4 log λ_{j+1}`, this is `e^(3 - L_j) = e³ λ_{j+1}^(-4)`,
the bound (6.8) for the size of wave `j` while its switch acts; it leads to (7.10) of the
paper. -/
theorem frequencySchedule_switchGain {freq : ℝ} (hfreq : 0 < freq) :
    Real.exp (3 - 4 * Real.log freq) = Real.exp 3 * (freq ^ 4)⁻¹ := by
  rw [Real.exp_sub, show (4 : ℝ) * Real.log freq = Real.log (freq ^ (4 : ℕ)) by
    rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hfreq _), div_eq_mul_inv]

end TorusEuler
