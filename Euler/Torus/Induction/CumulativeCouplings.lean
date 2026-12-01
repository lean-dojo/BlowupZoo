/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductionCumulativeCouplings.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.PhysicalAmplificationCrossing
public import Euler.Torus.Schedule.InductionScales

/-!
# The first coupling stays between `π` and `4π` at every crossing

At each crossing the logarithm of the first coupling `ν` changes by at most twice the prescribed
coupling ratio, and the ratios decrease geometrically.
`TorusEuler.frequencySchedule_physical_coupling_prefix_bounds`: for a frequency schedule with
`b ≥ 1` and `freq 0 ≥ exp 4`, if `ν 0 = 2π` and successive `ν i` are joined by crossings with the
scheduled ratios, then `π ≤ ν j ≤ 4π` for `j ≤ n`. `Euler.Torus.Induction.StageConstruction` applies
it to the crossings of a finite sequence of steps, and `Euler.Torus.Constants` uses it too.

## Motivation

Each wave is switched on when the couplings of the wave before it reach a prescribed ratio, and
it grows at the rate `√(2σν)`, where `ν` is the first coupling of the wave before it at that
moment. Does `ν` stay away from zero and from infinity, however many waves have been added? This
module proves the bound `π ≤ ν_j ≤ 4π` of (7.3) in Theorem 7.1 of the paper, which is item 3 of
the proof in Subsection 7.2. The choice of every later wave uses this bound for the wave before
it.

## The idea

By (2.10), in the numbering of the frozen manuscript, the first coupling of a wave at its
crossing differs from the first coupling of the wave before it, at the earlier crossing, by a
factor between `e^{-2ε}` and `e^{2ε}`, where `ε` is the ratio of the couplings prescribed at the
earlier crossing. The schedule (1.14) makes these ratios decrease geometrically,
`ε_j ≤ ε_{j-1}/32`, which is (7.9). So the logarithms of the factors are summable, and their
sum is at most `4 ε_1 ≤ 4 (log N)⁻²`, where `N = λ_0` is the first frequency. For `N ≥ e⁴` this
is at most `log 2`. The first coupling starts from the value `2π` of the stationary shear, so
it stays between `π` and `4π`.

At step `j` of the induction only the crossings built so far exist. The bound is therefore
stated for a finite sequence of crossings. Its proof extends the sequence, the coupling by its
last value and the ratio by zero, and applies the bound for infinite sequences. Index zero
denotes the first wave and the coupling at its initial activation.

## Main results

* **definition** `TorusEuler.scheduledCrossingRatio`: the ratio `ε_{i+1} = (4 log λ_{i+3})⁻²`
  that the schedule prescribes at transition `i`, the one that starts wave `i + 2`.
* **definition** `TorusEuler.IsScheduledPhysicalCrossing`: two successive first couplings and two
  successive ratios come from a growing crossing of one wave over the gradient at the origin.
* **family** `TorusEuler.IsScheduledPhysicalCrossing.coupling_step`: for every such crossing
  both couplings are positive and `|log (newer / older)| ≤ 2 * olderRatio`.
* **lemma** `TorusEuler.firstCoupling_prefix_bounds`: for positive numbers `ν_0, …, ν_n` and
  nonnegative `ε_0, …, ε_n` with `ε_{i+1} ≤ ε_i / 32`, `|log (ν_{i+1} / ν_i)| ≤ 2 ε_i`,
  `ν_0 = 2π` and `4 ε_0 ≤ log 2`: `|log (ν_j / 2π)| ≤ 4 ε_0` and `π ≤ ν_j ≤ 4π` for all `j ≤ n`.
* **family** `TorusEuler.frequencySchedule_crossing_ratios`: for every schedule of the form
  (1.14) with `b ≥ 1` and `λ_0 > 1`, the ratios are positive, `ε_{i+2} ≤ ε_{i+1} / 32`,
  `ε_{i+1} ≤ 32⁻ⁱ ε_1` and `ε_1 ≤ (log λ_0)⁻²`.
* **family** `TorusEuler.frequencySchedule_physical_coupling_prefix_bounds`: for every schedule
  of the form (1.14) with `b ≥ 1` and `λ_0 ≥ e⁴`, and every finite sequence `ν_0 = 2π, …, ν_n`
  of first couplings joined by crossings with the scheduled ratios: `π ≤ ν_j ≤ 4π` and
  `|log (ν_j / 2π)| ≤ 4 ε_1 ≤ 4 (log λ_0)⁻²` for all `j ≤ n`.

## Relations

The step uses the fields `crossing_coupling_log` and `first_coupling_lower` of
`TorusEuler.MovingWaveVector.PhysicalAmplification.GrowingCrossing`
(`Euler.Torus.Amplification.PhysicalAmplificationCrossing`), which record what (2.10) gives for
the first coupling at the crossing and on the whole active interval. The sums use
`TorusEuler.firstCoupling_cumulative_log_bound` and `TorusEuler.firstCoupling_pi_bounds`, and
the ratios use `TorusEuler.frequencySchedule_gain_ratio` and
`TorusEuler.couplingRatioOfGain_step` (all in `Euler.Torus.Schedule.InductionScales`).
`firstCoupling_prefix_bounds` is the finite form of `firstCoupling_pi_bounds`, and
`frequencySchedule_physical_coupling_prefix_bounds` is its corollary for the scheduled ratios.

`Euler.Torus.Induction.StageConstruction` uses the module: every step of a finite sequence of
steps is a crossing in the sense above
(`TorusEuler.InductiveEulerPrefix.scheduledPhysicalCrossing`), and
`TorusEuler.InductiveEulerPrefix.next_coupling_bounds` gives `π ≤ ν ≤ 4π` at the crossing of
the wave that is being added.

## What stays open

The module does not construct a crossing. That a wave has a growing crossing with the scheduled
ratio is Proposition 2.6 of the paper, in the folder `Amplification`, and the induction supplies
it at every step. The value `2π` of the first coupling at time zero is that of the stationary
shear and is an input here. The strength bounds of (7.3) are not in this module.
-/

@[expose] public section

namespace TorusEuler

open MovingWaveVector Set

/-- The ratio `ε_(i+1)` prescribed for the older wave at transition `i`.
Transition zero starts wave two, so its gain is `L₂ = 4 log λ₃`. In general the value is
`(4 log λ_(i+3))⁻²`, the reciprocal of the squared gain `L_(i+2)` of (1.14). The induction
prescribes this number as the ratio of the two couplings at which wave `i + 2` is switched on,
and the bound for the first coupling sums these ratios. -/
noncomputable def scheduledCrossingRatio (freq : ℕ → ℝ) (i : ℕ) : ℝ :=
  couplingRatioOfGain (4 * Real.log (freq (i + 3)))

/-- A crossing of the actual growing physical wave supplies the successive
couplings. The three compatibility equalities identify the stage data with
the older first coupling, the prescribed older ratio and the new coupling. In words: there are
an amplification record `w`, with first coupling `older` and ratio of couplings `olderRatio` at
its activation time, and a growing crossing of `w` with the prescribed ratio `nextRatio`, at
which the first coupling of the new wave equals `newer`. The steps of the induction are of this
form, and `IsScheduledPhysicalCrossing.coupling_step` is the only fact about a crossing that
the bound for the first coupling needs. -/
def IsScheduledPhysicalCrossing (older newer olderRatio nextRatio : ℝ) : Prop :=
  ∃ (I : Set ℝ) (t₀ T scale peak : ℝ) (w : PhysicalAmplification I t₀)
    (d : w.GrowingCrossing T scale peak nextRatio),
      w.firstCoupling = older ∧ w.ratio = olderRatio ∧
      w.physicalNu d.waveVector d.amplitude d.crossing = newer

/-- The signed first coupling of a constructed crossing is positive, and its
relative logarithmic increment has the bound following (2.10): for every crossing in the sense
of `IsScheduledPhysicalCrossing`, `0 < older`, `0 < newer` and
`|log (newer / older)| ≤ 2 * olderRatio`. This is the one-step estimate that the cumulative bound
sums. The proof reads the three facts from the two records: the older coupling is positive by
the amplification record, the new one is at least half the older coupling times the older
ratio, and the logarithmic bound is a field of the growing crossing. -/
theorem IsScheduledPhysicalCrossing.coupling_step {older newer olderRatio nextRatio : ℝ}
    (h : IsScheduledPhysicalCrossing older newer olderRatio nextRatio) :
    0 < older ∧ 0 < newer ∧ |Real.log (newer / older)| ≤ 2 * olderRatio := by
  obtain ⟨I, t₀, T, scale, peak, w, d, hold, hratio, hnew⟩ := h
  have hOld : 0 < w.firstCoupling := w.first_coupling_positive
  have hNew : 0 < w.physicalNu d.waveVector d.amplitude d.crossing :=
    (div_pos (mul_pos hOld w.ratio_pos) (by norm_num)).trans_le
      (d.first_coupling_lower d.crossing d.crossing_in_slab)
  rw [← hold, ← hnew, ← hratio]
  exact ⟨hOld, hNew, d.crossing_coupling_log⟩

/-- The finite induction uses only the crossings already constructed. Extend
the coupling by its last value and the ratio by zero to use the cumulative
estimate without hypotheses on any later stage. The statement: let `ν i > 0` and `ε i ≥ 0` for
`i ≤ n`, with `ε (i + 1) ≤ ε i / 32` and `|log (ν (i + 1) / ν i)| ≤ 2 * ε i` for `i < n`,
`ν 0 = 2π` and `4 * ε 0 ≤ log 2`. Then for every `j ≤ n`, `|log (ν j / (2π))| ≤ 4 * ε 0` and
`π ≤ ν j ≤ 4π`. It is the bound for the first coupling in (7.3) in the form that a step of the
induction can use, with hypotheses on the first `n` crossings only. -/
theorem firstCoupling_prefix_bounds (ν ε : ℕ → ℝ) (n : ℕ)
    (hν : ∀ i ≤ n, 0 < ν i) (hε : ∀ i ≤ n, 0 ≤ ε i)
    (hratio : ∀ i < n, ε (i + 1) ≤ ε i / 32)
    (hlocal : ∀ i < n, |Real.log (ν (i + 1) / ν i)| ≤ 2 * ε i)
    (hstart : ν 0 = 2 * Real.pi) (hsmall : 4 * ε 0 ≤ Real.log 2) :
    ∀ j ≤ n, |Real.log (ν j / (2 * Real.pi))| ≤ 4 * ε 0 ∧
      Real.pi ≤ ν j ∧ ν j ≤ 4 * Real.pi := by
  -- extend both sequences beyond `n`: the coupling by its last value, the ratio by zero
  let ν' i := ν (min i n)
  let ε' i := if i ≤ n then ε i else 0
  -- the extended sequences satisfy the four hypotheses at every index
  have hν' (i : ℕ) : 0 < ν' i := hν _ (min_le_right _ _)
  have hε' (i : ℕ) : 0 ≤ ε' i := by
    by_cases hi : i ≤ n
    · simpa only [ε', ite_eq_left hi] using hε i hi
    · simp only [ε', ite_eq_right hi, le_refl]
  have hratio' (i : ℕ) : ε' (i + 1) ≤ ε' i / 32 := by
    by_cases hi : i < n
    · simpa only [ε', ite_eq_left (Nat.le_of_lt hi), ite_eq_left (Nat.succ_le_of_lt hi)] using hratio i hi
    · have hi' : ¬ i + 1 ≤ n := by omega
      change (if i + 1 ≤ n then ε (i + 1) else 0) ≤ ε' i / 32
      rw [ite_eq_right hi']
      exact div_nonneg (hε' i) (by norm_num)
  have hlocal' (i : ℕ) : |Real.log (ν' (i + 1) / ν' i)| ≤ 2 * ε' i := by
    by_cases hi : i < n
    · simpa only [ν', min_eq_left (Nat.le_of_lt hi), min_eq_left (Nat.succ_le_of_lt hi),
        ε', ite_eq_left (Nat.le_of_lt hi)] using hlocal i hi
    · have hn : n ≤ i := by omega
      simp only [ν', min_eq_right hn, min_eq_right (show n ≤ i + 1 by omega),
        div_self (hν n le_rfl).ne', Real.log_one, abs_zero]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hε' i)
  have hstart' : ν' 0 = 2 * Real.pi := by simpa only [ν', min_eq_left (Nat.zero_le n)] using hstart
  have hsmall' : 4 * ε' 0 ≤ Real.log 2 := by
    simpa only [ε', ite_eq_left (Nat.zero_le n)] using hsmall
  -- apply the bounds for infinite sequences and read them at an index `j ≤ n`
  intro j hj
  have hlog := firstCoupling_cumulative_log_bound ν' ε' hν' hε' hratio' hlocal' j
  have hpi := firstCoupling_pi_bounds ν' ε' hν' hε' hratio' hlocal' hstart' hsmall' j
  rw [hstart'] at hlog
  exact ⟨by simpa only [ν', min_eq_left hj, ε', ite_eq_left (Nat.zero_le n)] using hlog,
    by simpa only [ν', min_eq_left hj] using hpi⟩

/-- The schedule (1.14) gives the geometric bound (7.9) and the initial
ratio bound from the base frequency. Let the frequencies and the orders satisfy the two
recurrences of (1.14), with `b ≥ 1` and `freq 0 > 1`, and write `ε i` for
`scheduledCrossingRatio freq i`. Then every `ε i` is positive, `ε (i + 1) ≤ ε i / 32`,
`ε i ≤ (1/32) ^ i * ε 0`, and `ε 0 ≤ (log (freq 0) ^ 2)⁻¹`. These are the hypotheses on the ratios
in `firstCoupling_prefix_bounds`. The proof uses that successive gains differ by a factor of at
least `640`, which is `frequencySchedule_gain_ratio`, and that the frequencies increase. -/
theorem frequencySchedule_crossing_ratios {b : ℕ} {q : ℕ → ℕ} {freq : ℕ → ℝ}
    {B : ℕ → ℝ} (hb : 1 ≤ b) (hN : 1 < freq 0)
    (hFreq : ∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1)))
    (hMax : ∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2))) :
    (∀ i, 0 < scheduledCrossingRatio freq i ∧
      scheduledCrossingRatio freq (i + 1) ≤ scheduledCrossingRatio freq i / 32) ∧
      (∀ i, scheduledCrossingRatio freq i ≤ (1 / 32 : ℝ) ^ i * scheduledCrossingRatio freq 0) ∧
      scheduledCrossingRatio freq 0 ≤ (Real.log (freq 0) ^ 2)⁻¹ := by
  let gain (i : ℕ) := 4 * Real.log (freq (i + 1))
  have hmono := frequencySchedule_frequency_mono b q freq hb hN.le hFreq
  have hfreqPos (i : ℕ) : 1 < freq i := hN.trans_le (hmono (Nat.zero_le i))
  have hGain (i : ℕ) : 0 < gain i := mul_pos (by norm_num) (Real.log_pos (hfreqPos _))
  have hRatios (i : ℕ) : 0 < scheduledCrossingRatio freq i ∧
      scheduledCrossingRatio freq (i + 1) ≤ scheduledCrossingRatio freq i / 32 := by
    have hStep := (frequencySchedule_gain_ratio b q freq gain (i + 2) hb
      (hMax (i + 2)).1.1 (hfreqPos _) (hFreq (i + 3)) (fun _ => rfl)).2
    change 0 < couplingRatioOfGain (gain (i + 2)) ∧
      couplingRatioOfGain (gain (i + 3)) ≤ couplingRatioOfGain (gain (i + 2)) / 32
    exact ⟨inv_pos.mpr (pow_pos (hGain _) _),
      (couplingRatioOfGain_step (hGain (i + 2)) hStep).2.1⟩
  refine ⟨hRatios, ?_, ?_⟩
  · intro i
    induction i with
    | zero => simp only [pow_zero, one_mul, le_refl]
    | succ i hi =>
      calc
        _ ≤ scheduledCrossingRatio freq i / 32 := (hRatios i).2
        _ ≤ ((1 / 32 : ℝ) ^ i * scheduledCrossingRatio freq 0) / 32 :=
          div_le_div_of_nonneg_right hi (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  · have hlog₀ : 0 < Real.log (freq 0) := Real.log_pos hN
    have hlog : Real.log (freq 0) ≤ Real.log (freq 3) :=
      Real.log_le_log (zero_lt_one.trans hN) (hmono (Nat.zero_le _))
    have hL : Real.log (freq 0) ≤ gain 2 := by unfold gain; linarith
    change (gain 2 ^ 2)⁻¹ ≤ (Real.log (freq 0) ^ 2)⁻¹
    exact (inv_le_inv₀ (pow_pos (hGain 2) _) (pow_pos hlog₀ _)).mpr
      (pow_le_pow_left₀ hlog₀.le hL _)

/-- The actual growing crossings and the prescribed schedule keep the first
coupling in the interval in (7.3), uniformly for every constructed finite
prefix. The threshold `exp 4` is a sufficient bound on the base frequency. The statement: let
the frequencies and the orders satisfy the two recurrences of (1.14), with `b ≥ 1` and
`exp 4 ≤ freq 0`, let `ν 0 = 2π`, and for each `i < n` let `ν i` and `ν (i + 1)` be joined by a
crossing in the sense of `IsScheduledPhysicalCrossing` with the scheduled ratios of transitions
`i` and `i + 1`. Then for every `j ≤ n`, `π ≤ ν j ≤ 4π` and `|log (ν j / (2π))|` is at most four
times the first scheduled ratio, which is at most `4 * (log (freq 0) ^ 2)⁻¹`. The stage
construction applies it to the crossings of a finite sequence of steps together with the
crossing of the wave that is being added. The proof combines `firstCoupling_prefix_bounds`,
`frequencySchedule_crossing_ratios` and `IsScheduledPhysicalCrossing.coupling_step`; the
threshold makes four times the first ratio at most `1/4 ≤ log 2`. -/
theorem frequencySchedule_physical_coupling_prefix_bounds
    {b : ℕ} {q : ℕ → ℕ} {freq ν : ℕ → ℝ} {B : ℕ → ℝ} (n : ℕ)
    (hb : 1 ≤ b) (hLarge : Real.exp 4 ≤ freq 0)
    (hFreq : ∀ i, freq (i + 1) = freq i ^ frequencyExponent b (q (i + 1)))
    (hMax : ∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ q (i + 1) + 1 ∧ B s ≤ freq i} (q (i + 2)))
    (hstart : ν 0 = 2 * Real.pi)
    (hCross : ∀ i < n, IsScheduledPhysicalCrossing (ν i) (ν (i + 1))
      (scheduledCrossingRatio freq i) (scheduledCrossingRatio freq (i + 1))) :
    ∀ j ≤ n, |Real.log (ν j / (2 * Real.pi))| ≤ 4 * scheduledCrossingRatio freq 0 ∧
      4 * scheduledCrossingRatio freq 0 ≤ 4 * (Real.log (freq 0) ^ 2)⁻¹ ∧
      Real.pi ≤ ν j ∧ ν j ≤ 4 * Real.pi := by
  have hN : 1 < freq 0 := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hLarge
  have hLog : 4 ≤ Real.log (freq 0) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hLarge
  obtain ⟨hRatios, _, hFirst⟩ := frequencySchedule_crossing_ratios hb hN hFreq hMax
  have hLogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hInv : (Real.log (freq 0) ^ 2)⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    apply (inv_le_inv₀ (by positivity) (by norm_num)).mpr
    exact (show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num) ▸
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hLog (2 : ℕ)
  have hsmall : 4 * scheduledCrossingRatio freq 0 ≤ Real.log 2 := by
    linarith only [hLogTwo, hFirst.trans hInv]
  have hν (i : ℕ) (hi : i ≤ n) : 0 < ν i := by
    cases i with
    | zero => rw [hstart]; positivity
    | succ i => exact (hCross i (by omega)).coupling_step.2.1
  have hPrefix := firstCoupling_prefix_bounds ν (scheduledCrossingRatio freq) n hν
    (fun i _ => (hRatios i).1.le) (fun i _ => (hRatios i).2)
    (fun i hi => (hCross i hi).coupling_step.2.2) hstart hsmall
  intro j hj
  obtain ⟨hl, hLower, hUpper⟩ := hPrefix j hj
  exact ⟨hl, mul_le_mul_of_nonneg_left hFirst (by norm_num), hLower, hUpper⟩

end TorusEuler
