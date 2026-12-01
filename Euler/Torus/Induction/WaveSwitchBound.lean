/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveWaveSwitchBound.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.PhysicalAmplificationCrossing
public import Euler.Torus.Induction.StageConstruction
public import Euler.Torus.Launch.ActivationProfiles
public import Euler.Torus.Schedule.InductionAmplificationSmallness

/-!
# A later wave is switched on while it is small: the bound (7.10)

The switch `χ̃` of a later wave rises from zero to one, and `χ̃'` vanishes except while the wave is
still far below its peak. `TorusEuler.exists_inductiveEulerTip_scheduled_switch_bound`: for every
strength constant `C ≥ 2` there is `N > 1` such that for `λ_0 ≥ N` every later wave over a tip has
`|χ̃'(t)| λ_{n+2}^(3/4) |a(t)| ≤ λ_{n+1} λ_{n+3}^(-4)` at all times. Here `a` is the amplitude at
the origin and `λ_{n+2}` the frequency of the wave. `Euler.Torus.Induction.LaterStageAssembly`
restates it for a selected later wave.

## Motivation

A later wave is multiplied by a switch `χ̃` in time that rises from zero to one after the
activation time. Its derivative leaves the term `χ̃' (A₁ + C[A₁])` in the residual of the step,
of the size `λ² |χ̃'| γ` by (5.48), where `γ(t) = λ^(3/4) |a(t, 0)|` is the size of the seed at
the origin relative to its peak. Item 3 of the proof of Theorem 7.1 of the paper (Section 7.2)
shows `‖χ̃' γ‖ ≤ μ λ₊⁻⁴`, which is (7.10), with `μ` the frequency of the parent and `λ₊` the
frequency after the new wave. Why is this term so small, and does the bound hold for the wave
that the induction selects? This module proves (7.10) for every tip of a schedule and every
later wave over it. The residual bound (7.11) needs it.

## The idea

The switch is a fixed smooth step composed with the scaled time `r (t - t₀)`, where `t₀` is the
activation time and `r = √(2σν)` is the growth rate of the new wave, fixed by the strength `σ`
and the first coupling `ν` of the preceding wave at `t₀`. So `|χ̃'| ≤ C r`, and `χ̃'` vanishes
outside the first unit of scaled time, `[t₀, t₀ + 1/r]`. On that interval the growing wave is
still far below its peak: by the early bound of Proposition 2.6, in the form (6.8),
`γ ≤ exp (3 - ε^(-1/2))`, where `ε` is the ratio of the couplings of the preceding wave. On the
schedule `ε = L⁻²` with the gain `L = 4 log λ₊`, so `exp (-ε^(-1/2)) = λ₊⁻⁴` and
`|χ̃'| γ ≤ C r e³ λ₊⁻⁴`. This is how the gain of the schedule pays for the switch.

It remains to see that `C r e³ ≤ μ`. The values (7.3) of the preceding wave give
`σ ≤ C' μ^(1/4) L²` and `ν ≤ 4π`, so `r ≤ √(8 C' π) μ^(1/8) L`. By (1.15) the gain `L` is at most
`(log μ)²`, and a power of a logarithm is below any positive power of `μ` once `μ` is large. So
the bound holds on every schedule with a large first frequency. This is the scheduled loss of
the initial switch for the later wave of the induction.

## Main results

The third result is in the namespace `TorusEuler.MovingWaveVector.PhysicalAmplification`.

* **lemma** `TorusEuler.exists_waveSwitch_scheduled_weighted_derivative_bound`: there is `C ≥ 0`
  such that for all `t₀`, `r > 0`, `next > 0`, `μ` and every function `γ` with
  `|γ| ≤ exp (3 - 4 log next)` on `[t₀, t₀ + 1/r]`, if `C r e³ ≤ μ` then
  `|χ̃'(t)| |γ(t)| ≤ μ next⁻⁴` at every real time `t`, for the switch `χ̃` with the activation
  time `t₀` and the rate `r`.
* **lemma** `TorusEuler.exists_switchRate_threshold`: for constants `C ≥ 0` and `K ≥ 0` there is
  `N > 1` such that `C r e³ ≤ μ` whenever `μ ≥ N`, `0 ≤ L ≤ (log μ)²` and `r ≤ K μ^(1/8) L`.
* **family** `GrowingCrossing.normalizedAmplitude_early_log_bound`: for every growing wave over
  amplification data whose ratio of couplings is `(4 log freq)⁻²`, with `4 log freq > 0`, with
  wave vector of length `scale > 0` at the start and largest amplitude `scale^(-3/4)`, the
  quantity `scale^(3/4) |a(t)|` is at most `exp (3 - 4 log freq)` during the first unit of scaled
  time.
* **family** `TorusEuler.exists_inductiveEulerTip_scheduled_switch_bound`: for every strength
  constant `C ≥ 2` there is `N > 1` such that on every schedule with `λ₀ ≥ N` and that strength
  constant, for every tip with stages `U_n` and `U_{n+1}`, every amplification data on its next
  interval and every later wave over them,
  `|χ̃'(t)| λ_{n+2}^(3/4) |a(t)| ≤ λ_{n+1} λ_{n+3}⁻⁴` at every real time `t`. This is (7.10).

## Relations

The switch is `TorusEuler.waveSwitch`, and its derivative bound is
`TorusEuler.waveSwitch_weighted_derivative_bound` (`Euler.Torus.Launch.ActivationProfiles`). The
early bound is a field of the growing wave of
`Euler.Torus.Amplification.PhysicalAmplificationCrossing`. The schedule enters through
`TorusEuler.frequencySchedule_switchGain` (`Euler.Torus.Schedule.InductionScales`),
`TorusEuler.exists_uniform_log_gain_budget`
(`Euler.Torus.Schedule.InductionAmplificationSmallness`),
`TorusEuler.frequencySchedule_laterWindow_gains` and `TorusEuler.activationGrowthRate_bounds`.
The values at the crossing are fields of the wave of a tip
(`Euler.Torus.Induction.StageConstruction`).

`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_centerWeight_switch_bound`
(`Euler.Torus.Induction.LaterStageAssembly`) restates the last theorem for a selected later wave,
and `TorusEuler.InductiveEulerStage.OnSlab.residual_of_scheduledLaterSwitch` takes it as its
hypothesis on the switch. The intermediate theorem
`TorusEuler.exists_inductiveEulerTip_switch_time_data` is also used in the folder `Terminal/`,
for the time derivatives of the switch.

## What stays open

Nothing is assumed beyond a tip of a schedule with a large first frequency and a later wave over
it; the existence of that wave is `TorusEuler.exists_inductiveEulerTip_laterWave_threshold`. The
threshold `N` is not computed. The module bounds the first derivative of the switch only. The
first wave has no switch, so nothing is needed for it.
-/

@[expose] public section

open Set

namespace TorusEuler

/-- The scheduled gain converts the switch derivative into a fourth
inverse power of the next frequency: there is a constant `C ≥ 0` such that for every activation
time `t₀`, every rate `r > 0`, every `next > 0`, every `μ` and every function `γ` with
`|γ t| ≤ exp (3 - 4 * log next)` on `[t₀, t₀ + 1 / r]`, if `C * r * exp 3 ≤ μ` then
`|deriv (waveSwitch t₀ r) t| * |γ t| ≤ μ * next ^ (-4)` at every real time `t`.

This is the computation behind (7.10) of the paper: the bound (6.8) for `γ` with `ε^(-1/2)`
equal to the gain `4 log next` is `e³ next⁻⁴`, and the derivative of the switch is at most `C r`
and vanishes outside the first unit of scaled time.
`TorusEuler.exists_inductiveEulerTip_scheduled_switch_bound` applies it to the later wave of a
tip. The proof is `TorusEuler.waveSwitch_weighted_derivative_bound` with
`TorusEuler.frequencySchedule_switchGain`. -/
theorem exists_waveSwitch_scheduled_weighted_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t₀ r μ next : ℝ}, 0 < r → 0 < next → ∀ γ : ℝ → ℝ,
        (∀ t ∈ Icc t₀ (t₀ + 1 / r), |γ t| ≤ Real.exp (3 - 4 * Real.log next)) →
        C * r * Real.exp 3 ≤ μ →
        ∀ t, |deriv (waveSwitch t₀ r) t| * |γ t| ≤ μ * next ^ (-4 : ℝ) := by
  obtain ⟨C, hC, hSwitch⟩ := waveSwitch_weighted_derivative_bound
  refine ⟨C, hC, ?_⟩
  intro t₀ r μ next hr hn γ hγ hRate t
  have h := hSwitch hr (Real.exp_pos (3 - 4 * Real.log next)).le γ hγ t
  rw [abs_mul, frequencySchedule_switchGain hn] at h
  have hInv : (next ^ (4 : ℕ))⁻¹ = next ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hn.le, Real.rpow_ofNat]
  rw [hInv, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right hRate (Real.rpow_nonneg hn.le _))

/-- A sufficiently large parent frequency absorbs the growth rate times
the fixed switch derivative constant: for constants `C ≥ 0` and `K ≥ 0` there is `N > 1` such
that `C * r * exp 3 ≤ μ` for all `μ ≥ N`, all `L` with `0 ≤ L ≤ (log μ) ^ 2` and all `r` with
`r ≤ K * μ ^ (1 / 8) * L`. In the induction `r` is the growth rate of a later wave, `μ` the
frequency of its parent and `L` a gain, and this is the inequality that the proof of Theorem 7.1
states for large `N` before (7.10). The proof bounds `C K e³ L` by `μ ^ (7 / 8)`, using that a
gain below `(log μ) ^ 2` is below every positive power of `μ` for large `μ`. -/
theorem exists_switchRate_threshold (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ N : ℝ, 1 < N ∧
      ∀ {μ r L : ℝ}, N ≤ μ → 0 ≤ L → L ≤ (Real.log μ) ^ 2 →
        r ≤ K * μ ^ (1 / 8 : ℝ) * L → C * r * Real.exp 3 ≤ μ := by
  obtain ⟨N, hN, hBudget⟩ := exists_uniform_log_gain_budget (ι := Unit)
    (fun _ => C * K * Real.exp 3) (fun _ => 1) (fun _ => 7 / 8)
    (fun _ => by positivity) (fun _ => by norm_num)
  refine ⟨N, hN, ?_⟩
  intro μ r L hμ hL hLog hRate
  have hp : 0 < μ := (zero_lt_one.trans hN).trans_le hμ
  have hGain : C * K * Real.exp 3 * L ≤ μ ^ (7 / 8 : ℝ) := by
    simpa only [pow_one] using hBudget μ hμ L hL hLog ()
  calc
    C * r * Real.exp 3 ≤ C * (K * μ ^ (1 / 8 : ℝ) * L) * Real.exp 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRate hC) (Real.exp_pos _).le
    _ = (C * K * Real.exp 3 * L) * μ ^ (1 / 8 : ℝ) := by ring
    _ ≤ μ ^ (7 / 8 : ℝ) * μ ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right hGain (Real.rpow_nonneg hp.le _)
    _ = μ := by rw [← Real.rpow_add hp]; norm_num

namespace MovingWaveVector.PhysicalAmplification

/-- The normalized central amplitude is small on the full physical
interval where the time switch can have a nonzero derivative.

Statement: let `w` be amplification data with activation time `t₀` whose ratio of couplings is
`(4 * log freq)⁻²`, with `4 * log freq > 0`, and let `d` be a growing wave over `w` with wave
vector of length `scale > 0` at `t₀` and with largest amplitude `scale ^ (-3 / 4)`. Then for
every `t` in `[t₀, t₀ + 1 / w.rate]`, the first unit of scaled time,
`scale ^ (3 / 4) * ‖d.amplitude t‖ ≤ exp (3 - 4 * log freq)`.

This is (6.8) of the paper on the schedule: the quantity on the left is `γ(t)`, and `ε^(-1/2)` is
the gain `4 log freq`. The bound (7.10) for the switch uses it. It is the early bound of the
growing wave, a field of `GrowingCrossing`, multiplied by `scale ^ (3 / 4)`. -/
theorem GrowingCrossing.normalizedAmplitude_early_log_bound
    {I : Set ℝ} {t₀ T scale next freq : ℝ}
    (w : PhysicalAmplification I t₀)
    (d : w.GrowingCrossing T scale (scale ^ (-3 / 4 : ℝ)) next)
    (hScale : 0 < scale) (hL : 0 < 4 * Real.log freq)
    (hRatio : w.ratio = couplingRatioOfGain (4 * Real.log freq)) :
    ∀ t ∈ Icc t₀ (t₀ + 1 / w.rate),
      |scale ^ (3 / 4 : ℝ) * ‖d.amplitude t‖| ≤ Real.exp (3 - 4 * Real.log freq) := by
  have hSq : (Real.sqrt w.ratio)⁻¹ = 4 * Real.log freq := by
    rw [hRatio, couplingRatioOfGain, Real.sqrt_inv, Real.sqrt_sq hL.le, inv_inv]
  intro t ht
  have hGain := d.early_gain t (by simpa only [PhysicalAmplification.clock] using ht)
  rw [hSq] at hGain
  have hCancel : scale ^ (3 / 4 : ℝ) * scale ^ (-3 / 4 : ℝ) = 1 := by
    rw [neg_div, ← Real.rpow_add hScale, add_neg_cancel, Real.rpow_zero]
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hScale.le _) (norm_nonneg _))]
  calc
    _ ≤ scale ^ (3 / 4 : ℝ) * (Real.exp (3 - 4 * Real.log freq) *
        scale ^ (-3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hGain (Real.rpow_nonneg hScale.le _)
    _ = _ := by rw [mul_left_comm, hCancel, mul_one]

end MovingWaveVector.PhysicalAmplification
open MovingWaveVector

/-- The actual physical rate and the early weight of the same selected
later wave have simultaneous scheduled bounds.

Statement: for every strength constant `Cstrength ≥ 2` and every `C ≥ 0` there is `N > 1` with
the following property. Let `p` be a tip, with stages `U_n` and `U_{n+1}`, of a schedule with
`P.frequency 0 ≥ N` and strength constant `Cstrength`, let `w` be amplification data on its next
interval and `s` a later wave over `w`. Then `λ_{n+3} > 0`; the growth rate satisfies
`C * w.physical.rate * exp 3 ≤ λ_{n+1}`; and on the first unit of scaled time after the next
activation, `λ_{n+2} ^ (3 / 4) * ‖a(t)‖ ≤ exp (3 - 4 * log λ_{n+3})` for the amplitude `a` of the
later wave.

These are the two inputs of (7.10): the rate times the constant of the switch is below the
frequency of the parent, and the wave is small while the switch acts. The rate is bounded from
the strength and the first coupling of the wave of the tip at the crossing, the values (7.3),
and from the bound (1.15) for the gain; the amplitude bound is
`GrowingCrossing.normalizedAmplitude_early_log_bound`. -/
theorem exists_inductiveEulerTip_switch_time_data
    (Cstrength C : ℝ) (hCstrength : 2 ≤ Cstrength) (hC : 0 ≤ C) :
    ∃ N : ℝ, 1 < N ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} (p : InductiveEulerTip P n),
        N ≤ P.frequency 0 → P.strengthConstant = Cstrength →
        ∀ (w : LaterPhysicalWindow p.older.velocity p.parent.velocity p.wave.waveVector
          p.wave.amplitude p.wave.error p.nextActivation (P.slab (n + 2) p.nextActivation))
          (s : LaterWaveSelection p.parent.velocity w.physical P.comparisonConstant
            (inductionHalfLength P.frequency (n + 1)) (P.frequency (n + 2))
            (4 * Real.log (P.frequency (n + 4))) (P.frequency (n + 1) ^ 9)),
        0 < P.frequency (n + 3) ∧
          C * w.physical.rate * Real.exp 3 ≤ P.frequency (n + 1) ∧
          ∀ t ∈ Icc p.nextActivation (p.nextActivation + 1 / w.physical.rate),
            |P.frequency (n + 2) ^ (3 / 4 : ℝ) * ‖s.crossing.amplitude t‖| ≤
              Real.exp (3 - 4 * Real.log (P.frequency (n + 3))) := by
  obtain ⟨N, hN, hRate⟩ :=
    exists_switchRate_threshold C (Real.sqrt (8 * Cstrength * Real.pi)) hC (Real.sqrt_nonneg _)
  refine ⟨N, hN, ?_⟩
  intro P n p hBase hStrength w s
  let μ := P.frequency (n + 1)
  let current := P.frequency (n + 2)
  let next := P.frequency (n + 3)
  let L := 4 * Real.log next
  have hBaseOne := hN.trans_le hBase
  have hMono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge hBaseOne.le P.frequency_step
  -- the gains of the schedule: `L` is positive and at most `(log μ)²`
  obtain ⟨hμ, hLog, hStep, hUpper⟩ :=
    frequencySchedule_laterWindow_gains P.exponentParameter P.order P.threshold P.frequency
      P.exponentParameter_ge P.initial_order P.initial_threshold hBaseOne P.frequency_step
      P.order_maximum P.threshold_pos P.threshold_floor n
  have hL : 0 < L := (Real.log_pos hμ).trans_le hLog
  have hLUpper : L ≤ (Real.log μ) ^ 2 := by
    change 640 * L ≤ 4 * Real.log (P.frequency (n + 4)) at hStep
    linarith only [hL, hStep, hUpper]
  have hCurrent : 0 < current := (zero_lt_one.trans hBaseOne).trans_le (hMono (Nat.zero_le _))
  have hNext : 0 < next := (zero_lt_one.trans hBaseOne).trans_le (hMono (Nat.zero_le _))
  -- the strength, the first coupling and the ratio of the data are the values (7.3) of the tip
  have hσ : w.physical.initialStrength =
      ‖p.wave.waveVector p.nextActivation‖ * ‖p.wave.amplitude p.nextActivation‖ := by
    unfold PhysicalAmplification.initialStrength
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq]
  have hν : w.physical.firstCoupling =
      entry (frame p.wave.waveVector p.wave.amplitude p.nextActivation)
        (fderiv ℝ (p.older.velocity p.nextActivation) 0) 0 1 := by
    unfold PhysicalAmplification.firstCoupling PhysicalAmplification.basis
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq, w.older_gradient_eq]
  have hr : w.physical.ratio = couplingRatioOfGain L := by
    unfold PhysicalAmplification.ratio PhysicalAmplification.thirdCoupling
      PhysicalAmplification.firstCoupling PhysicalAmplification.basis
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq, w.older_gradient_eq]
    exact p.wave.ratio_at_crossing
  have hσLo : Cstrength⁻¹ * μ ^ (1 / 4 : ℝ) ≤ w.physical.initialStrength := by
    rw [hσ, ← hStrength]
    exact p.wave.strength_at_crossing.1
  have hσHi : w.physical.initialStrength ≤ Cstrength * μ ^ (1 / 4 : ℝ) * L ^ 2 := by
    rw [hσ, ← hStrength]
    exact p.wave.strength_at_crossing.2
  have hNu : Real.pi ≤ w.physical.firstCoupling ∧ w.physical.firstCoupling ≤ 4 * Real.pi := by
    rw [hν]
    exact p.wave.coupling_at_crossing
  have hCpos : 0 < Cstrength := zero_lt_two.trans_le hCstrength
  -- the growth rate is at most a constant times `μ^(1/8) L`, which the threshold absorbs
  have hRateHi := (activationGrowthRate_bounds (zero_lt_one.trans hμ) hL.le
    (inv_pos.mpr hCpos) hCpos hσLo hσHi hNu.1 hNu.2).2
  have hRateBudget : C * w.physical.rate * Real.exp 3 ≤ μ :=
    hRate (hBase.trans (hMono (Nat.zero_le (n + 1)))) hL.le hLUpper hRateHi
  exact ⟨hNext, hRateBudget, s.crossing.normalizedAmplitude_early_log_bound w.physical hCurrent hL hr⟩

/-- The actual later wave at a certified prefix tip satisfies the
switch derivative bound with the two prescribed neighboring frequencies.

Statement: for every strength constant `Cstrength ≥ 2` there is `N > 1` with the following
property. Let `p` be a tip, with stages `U_n` and `U_{n+1}`, of a schedule with
`P.frequency 0 ≥ N` and strength constant `Cstrength`, let `w` be amplification data on its next
interval and `s` a later wave over `w`, with amplitude `a` at the origin. Then at every real time
`t` the derivative of the switch with the activation time of the wave and its growth rate
satisfies `|χ̃'(t)| * (λ_{n+2} ^ (3 / 4) * ‖a(t)‖) ≤ λ_{n+1} * λ_{n+3} ^ (-4)`.

This is (7.10) of the paper for the wave that the induction selects, with `γ = λ^(3/4) |a|`. It
makes the switching term of the residual small on the scale of the next frequency;
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_centerWeight_switch_bound` passes it to
the residual bound. The proof combines
`TorusEuler.exists_waveSwitch_scheduled_weighted_derivative_bound` with the two bounds of
`TorusEuler.exists_inductiveEulerTip_switch_time_data`. -/
theorem exists_inductiveEulerTip_scheduled_switch_bound
    (Cstrength : ℝ) (hCstrength : 2 ≤ Cstrength) :
    ∃ N : ℝ, 1 < N ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} (p : InductiveEulerTip P n),
        N ≤ P.frequency 0 → P.strengthConstant = Cstrength →
        ∀ (w : LaterPhysicalWindow p.older.velocity p.parent.velocity p.wave.waveVector
          p.wave.amplitude p.wave.error p.nextActivation (P.slab (n + 2) p.nextActivation))
          (s : LaterWaveSelection p.parent.velocity w.physical P.comparisonConstant
            (inductionHalfLength P.frequency (n + 1)) (P.frequency (n + 2))
            (4 * Real.log (P.frequency (n + 4))) (P.frequency (n + 1) ^ 9)),
        ∀ t, |deriv (waveSwitch p.nextActivation w.physical.rate) t| *
          |P.frequency (n + 2) ^ (3 / 4 : ℝ) * ‖s.crossing.amplitude t‖| ≤
          P.frequency (n + 1) * P.frequency (n + 3) ^ (-4 : ℝ) := by
  obtain ⟨C, hC, hSwitch⟩ := exists_waveSwitch_scheduled_weighted_derivative_bound
  obtain ⟨N, hN, hData⟩ := exists_inductiveEulerTip_switch_time_data Cstrength C hCstrength hC
  refine ⟨N, hN, ?_⟩
  intro P n p hBase hStrength w s
  obtain ⟨hNext, hRate, hEarly⟩ := hData p hBase hStrength w s
  exact hSwitch w.physical.rate_pos hNext _ hEarly hRate

end TorusEuler
