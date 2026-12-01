/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Constants.Propagate
public import Euler.Torus.Amplification.ReferenceLateBounds
public import Euler.Torus.Induction.CumulativeCouplings
public import Euler.Torus.Induction.StageConstruction
public import Euler.Torus.Schedule.ActivationTimes
public import Euler.Torus.Terminal.ScheduleCosts
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The numbers of the torus blowup in the web of constants

## Motivation

The blowup on the torus of Alpöge, Buckmaster and Coiculescu (`TorusEuler.finiteTimeSingularity`)
fixes its numbers before the first wave is added: the factor by which the gains grow from one wave
to the next, the ratios of the couplings at which the waves are switched on, the lengths of the time
intervals, the gain of the reference solution. Later steps use each of them, and the proof of a
number often shows more than its statement keeps. Which values does Lean prove, which follow from
which, and how much room do the later steps have? This module registers these numbers in the web
of constants of `Constants.Web`, with the theorems that link them, so that `propagate_constants`
proves the values that follow and the site shows what depends on what.

## The idea

Each constant is a statement about every parameter record of the induction
(`InductiveEulerParameters`: a schedule (1.14) with the floor (1.13)), about the first couplings at
the successive crossings of its waves (`Crossings`), or about the reference Riccati solution of
Lemma 2.4. Three chains link them.

*The couplings.* The gains `L_j = 4 log λ_{j+1}` grow by a factor of at least `640` from one wave
to the next (`torus.gainRatio`), so the ratios `ε = L⁻²` prescribed at successive crossings fall by
a factor `ρ` of at most `1/640²` (`torus.ratioStep`). A crossing changes the logarithm of the first
coupling by at most twice the ratio, so `|log (ν_j / 2π)| ≤ 2 ε₁ / (1 - ρ)` (`torus.drift`). The
floor (1.13) makes `log λ₀ ≥ 4 · 960³` (`torus.firstFrequency`), so the first ratio `ε₁` is tiny
(`torus.firstRatio`), and the first couplings stay within the factor `exp (c ε₁)` of `2π`
(`torus.couplingUpper`, `torus.couplingLower`). Two conditions read what later steps ask:
Proposition 2.6 needs `0 < ε₊ ≤ ε/32` (`torus.crossingRatio`), and the choice of a later wave needs
`π ≤ ν ≤ 4π`, which holds when `c ε₁ ≤ log 2` (`torus.couplingWindow`).

*The lifespan.* Above a common first frequency the half lengths of the time intervals satisfy
`τ_{j+1} ≤ ρ τ_j` (`torus.halfLengthRatio`), so `∑_{n ≥ 0} τ_{j+n} ≤ τ_j / (1 - ρ)`
(`torus.lifespanFactor`), and the limit of the activation times stays below every endpoint
`S_j = t_j + 2 τ_j` as long as this factor is below `2` (`torus.lifespanInside`).

*The early bound.* A function `Y = s (1 + e) - ε τ x s² / 2` with `0 ≤ e ≤ ε/8`, the form of the
reference solution of Lemma 2.4, that is nonnegative up to a time `τm ≥ 2/ε` gains
`∫₀^τm Y ≥ ε^(-1/2) - d` (`torus.gainDeficit`). An amplitude that follows the reference amplitude
`exp (∫ Y)` within the factors `e^(±ε)` of (2.9) is then, on the first unit of time, at most
`exp (2 + d - ε^(-1/2))` times its value at `τm` (`torus.earlyExponent`).

## Main results

The proved values are those of the authors' theorems, read for every parameter record:
`gainRatio_ge` (`640`), `firstFrequency_ge` (`log λ₀ ≥ 4 · 960³`), `ratioStep_le` (`1/32`),
`drift_le` (`4`), `couplingUpper_le` (`4π`), `couplingLower_ge` (`π`), `halfLengthRatio_le`
(`1/4`), `lifespanFactor_le` (`4/3`), `TorusEuler.ReferenceRiccati.riccati_gain_bound`, tagged
here (`1`), and `earlyExponent_le` (`3`).

The derivations, each for every value of its inputs:
* `ratioStep_le_of_gainRatio`: a gain ratio `g > 0` gives the ratio step `1/g²`.
* `firstRatio_le`: a gain ratio `g > 0` and `log λ₀ ≥ ℓ > 0` give `ε₁ ≤ 1/(16 g⁴ ℓ²)`.
* `drift_le_of_ratioStep`: a ratio step `0 ≤ ρ < 1` gives the drift `2/(1 - ρ)`.
* `couplingUpper_le_of_drift` and `couplingLower_ge_of_drift`: a drift `c ≥ 0` and `ε₁ ≤ e` give
  `ν_j ≤ 2π exp (c e)` and `ν_j ≥ 2π exp (-c e)`.
* `lifespanFactor_le_of_halfLengthRatio`: a ratio `0 ≤ ρ < 1` gives the factor `1/(1 - ρ)`.
* `earlyExponent_le_of_gainDeficit`: a deficit `d` gives the exponent `2 + d`.

The conditions: `ratiosAdmissible_of_ratioStep` (closed by `ρ ≤ 1/32`), `couplingWindow_of_drift`
(closed by `c e ≤ log 2`) and `lifespanInside_of_lifespanFactor` (closed by `c < 2`).

`propagate_constants` at the end of the module proves, in the namespace
`TorusEuler.Constants.certified`: the ratio step `1/409600`, the drift `819200/409599`, the first
ratio `ε₁ ≤ 2.97449156 × 10⁻³²` (rounded outward to nine digits), the first couplings between
`6.2831853` and `6.28318531`, and the three conditions, with the margins `1/32 - 1/409600`,
`log 2` up to `6 × 10⁻³²`, and `2/3`.

## Relations

The proved values are `frequencySchedule_gain_ratio`, the floor `threshold_floor` of the record,
`frequencySchedule_crossing_ratios`, `frequencySchedule_physical_coupling_prefix_bounds`,
`InductiveEulerParameters.exists_lifetime_threshold` with `activationLifetime_tail`,
`riccati_gain_bound` and `amplitude_initial_window_of_reference_comparison`. Three derivations
run the argument of one of those theorems for every value of the number that it fixes:
`drift_le_of_ratioStep` sums the changes of the first coupling as
`firstCoupling_cumulative_log_bound` does, which has the step `1/32` and states the factor `4`
where `64/31` follows; `lifespanFactor_le_of_halfLengthRatio` sums the half lengths as
`activationLifetime_tail` does for the ratio `1/4`; and `earlyExponent_le_of_gainDeficit` is
`amplitude_initial_window_of_reference_comparison`, which has the deficit `1`, for every deficit.
`ratioStep_le_of_gainRatio` keeps all of `ε' = (L/L')² ε`, of which `couplingRatioOfGain_step`
keeps `ε' ≤ ε/32`. The first couplings at the crossings are the numbers that
`TorusEuler.InductiveEulerPrefix.next_coupling_bounds` bounds in the induction. No module of the
library imports this one; `scripts/ConstantsWeb.lean` reads its record.

## What stays open

The proof of `riccati_gain_bound` shows the deficit `1/4`, and the proof of Lemma 2.4 in the paper
shows `(log 2)/4`; the statement keeps `1`, so the exponent of (2.15) stays `3` where
`earlyExponent_le_of_gainDeficit` would give `9/4`. The proof of (7.7) gives the ratio `1/4` from
`λ^(1/8) ≥ 4`; the same argument with `λ^(1/8) ≥ 1/ρ` would give a ratio `ρ < 1/4` above a larger
first frequency, which is not proved here, so the factor stays `4/3`. The early bound keeps `2ε ≤ 1`, although the smallness (2.5) with `C₀ ≥ 240`
gives `ε ≤ 1/240`. The thresholds that the proof does not compute (the first frequencies of (7.7)
and of Theorem 7.1, the constant `C₀` of (2.5)) are not registered, nor are the strength
constants `e⁻¹/4` and `18 e³` of (7.3), which only such thresholds use.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TorusEuler.Constants

open InductiveEulerParameters
open ReferenceRiccati (referenceY referenceV riccati_gain_bound
  amplitude_initial_window_of_reference_comparison)

/-! ## Facts about every parameter record -/

/-- On every parameter record every frequency is larger than one. -/
private theorem one_lt_frequency (P : InductiveEulerParameters) (i : ℕ) : 1 < P.frequency i :=
  P.terminal_frequency_zero_gt_one.trans_le (P.terminal_frequency_mono (Nat.zero_le i))

/-- On every parameter record the gain `4 log λ_i` is positive. -/
private theorem gain_pos (P : InductiveEulerParameters) (i : ℕ) :
    0 < 4 * Real.log (P.frequency i) :=
  mul_pos (by norm_num) (Real.log_pos (one_lt_frequency P i))

/-- Every prescribed ratio of the couplings is nonnegative. -/
private theorem scheduledCrossingRatio_nonneg (freq : ℕ → ℝ) (i : ℕ) :
    0 ≤ scheduledCrossingRatio freq i :=
  inv_nonneg.2 (sq_nonneg _)

/-- On every parameter record every half length `τ_j` is positive. -/
private theorem halfLength_pos (P : InductiveEulerParameters) (j : ℕ) :
    0 < inductionHalfLength P.frequency j :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_frequency P j)) _)
    (pow_pos (gain_pos P (j + 3)) 3)

/-! ## The first couplings at the crossings -/

/-- `Crossings P ν n`: the numbers `ν 0, …, ν n` are the first couplings at the successive
crossings of the waves of the parameter record `P`. The first is `2π`, the value of the stationary
shear, and for `i < n` the numbers `ν i` and `ν (i + 1)` are joined by a growing crossing with the
prescribed ratios of the transitions `i` and `i + 1` (`IsScheduledPhysicalCrossing`). For `n = 0`
this is `ν 0 = 2π` alone. The induction of `TorusEuler.finiteTimeSingularity` builds such a chain
from the crossings of a finite sequence of steps, in the proof of
`TorusEuler.InductiveEulerPrefix.next_coupling_bounds`. -/
def Crossings (P : InductiveEulerParameters) (ν : ℕ → ℝ) (n : ℕ) : Prop :=
  ν 0 = 2 * Real.pi ∧ ∀ i < n, IsScheduledPhysicalCrossing (ν i) (ν (i + 1))
    (scheduledCrossingRatio P.frequency i) (scheduledCrossingRatio P.frequency (i + 1))

/-- The first couplings of a chain of crossings are positive: `ν 0 = 2π`, and every later one
is positive by `IsScheduledPhysicalCrossing.coupling_step`. -/
theorem Crossings.pos {P : InductiveEulerParameters} {ν : ℕ → ℝ} {n : ℕ} (h : Crossings P ν n)
    {j : ℕ} (hj : j ≤ n) : 0 < ν j := by
  cases j with
  | zero => rw [h.1]; positivity
  | succ j => exact (h.2 j (by omega)).coupling_step.2.1

/-! ## The constants -/

register_constant torus.gainRatio "the factor by which the logarithmic gain L_j = 4 log λ_{j+1} \
  grows from one wave to the next, on every schedule of the induction" lower
  mono (fun _ _ hv hwv P i ↦ (mul_le_mul_of_nonneg_right hwv (gain_pos P (i + 1)).le).trans
    (hv P i))
  := fun g ↦ ∀ (P : InductiveEulerParameters) (i : ℕ),
    g * (4 * Real.log (P.frequency (i + 1))) ≤ 4 * Real.log (P.frequency (i + 2))

register_constant torus.firstFrequency "the logarithm of the first frequency λ₀ = N of every \
  schedule of the induction" lower
  mono (fun _ _ hv hwv P ↦ hwv.trans (hv P))
  := fun v ↦ ∀ P : InductiveEulerParameters, v ≤ Real.log (P.frequency 0)

register_constant torus.ratioStep "the factor by which the ratio of the couplings prescribed at \
  a crossing falls from one crossing to the next, on every schedule of the induction" upper
  mono (fun _ _ hv hvw P i ↦ (hv P i).trans
    (mul_le_mul_of_nonneg_right hvw (scheduledCrossingRatio_nonneg P.frequency i)))
  := fun ρ ↦ ∀ (P : InductiveEulerParameters) (i : ℕ),
    scheduledCrossingRatio P.frequency (i + 1) ≤ ρ * scheduledCrossingRatio P.frequency i

register_constant torus.firstRatio "the first prescribed ratio of the couplings, \
  ε₁ = (4 log λ₃)⁻², on every schedule of the induction" upper
  mono (fun _ _ hv hvw P ↦ (hv P).trans hvw)
  := fun v ↦ ∀ P : InductiveEulerParameters, scheduledCrossingRatio P.frequency 0 ≤ v

register_constant torus.drift "the factor c in |log (ν_j / 2π)| ≤ c ε₁ for the first couplings \
  ν_j at the successive crossings of every schedule of the induction" upper
  mono (fun _ _ hv hvw P ν n h j hj ↦ (hv P ν n h j hj).trans
    (mul_le_mul_of_nonneg_right hvw (scheduledCrossingRatio_nonneg P.frequency 0)))
  := fun c ↦ ∀ (P : InductiveEulerParameters) (ν : ℕ → ℝ) (n : ℕ), Crossings P ν n →
    ∀ j ≤ n, |Real.log (ν j / (2 * Real.pi))| ≤ c * scheduledCrossingRatio P.frequency 0

register_constant torus.couplingUpper "an upper bound of the first couplings at the successive \
  crossings of every schedule of the induction" upper
  mono (fun _ _ hv hvw P ν n h j hj ↦ (hv P ν n h j hj).trans hvw)
  := fun v ↦ ∀ (P : InductiveEulerParameters) (ν : ℕ → ℝ) (n : ℕ), Crossings P ν n →
    ∀ j ≤ n, ν j ≤ v

register_constant torus.couplingLower "a lower bound of the first couplings at the successive \
  crossings of every schedule of the induction" lower
  mono (fun _ _ hv hwv P ν n h j hj ↦ hwv.trans (hv P ν n h j hj))
  := fun v ↦ ∀ (P : InductiveEulerParameters) (ν : ℕ → ℝ) (n : ℕ), Crossings P ν n →
    ∀ j ≤ n, v ≤ ν j

register_constant torus.halfLengthRatio "the factor ρ in τ_{j+1} ≤ ρ τ_j for the half lengths \
  τ_j = λ_{j-1}^(-1/8) L_{j+1}³ of the time intervals of the waves, on every schedule of the \
  induction above a common first frequency" upper
  mono (by
    rintro v w ⟨N, hN⟩ hvw
    exact ⟨N, fun P hP j ↦ (hN P hP j).trans
      (mul_le_mul_of_nonneg_right hvw (halfLength_pos P j).le)⟩)
  := fun ρ ↦ ∃ N : ℝ, ∀ P : InductiveEulerParameters, N ≤ P.frequency 0 → ∀ j,
    inductionHalfLength P.frequency (j + 1) ≤ ρ * inductionHalfLength P.frequency j

register_constant torus.lifespanFactor "the factor c in ∑_{n ≥ 0} τ_{j+n} ≤ c τ_j for the half \
  lengths of the time intervals, which bounds the time left after the activation of a wave, on \
  every schedule of the induction above a common first frequency" upper
  mono (by
    rintro v w ⟨N, hN⟩ hvw
    exact ⟨N, fun P hP j ↦ ⟨(hN P hP j).1, (hN P hP j).2.trans
      (mul_le_mul_of_nonneg_right hvw (halfLength_pos P j).le)⟩⟩)
  := fun c ↦ ∃ N : ℝ, ∀ P : InductiveEulerParameters, N ≤ P.frequency 0 → ∀ j,
    Summable (fun n ↦ inductionHalfLength P.frequency (j + n)) ∧
      ∑' n, inductionHalfLength P.frequency (j + n) ≤ c * inductionHalfLength P.frequency j

register_constant torus.gainDeficit "the deficit d in the gain ∫₀^τm Y ≥ ε^(-1/2) - d of Lemma 2.4, \
  for every function Y of the form of the reference Riccati solution that is nonnegative up to a \
  time τm ≥ 2/ε" upper
  mono (by
    intro v w hv hvw ε τm hε hε₁ hm Y e hform he hY hnonneg
    exact (sub_le_sub_left hvw _).trans (hv hε hε₁ hm hform he hY hnonneg))
  := fun d ↦ ∀ {ε τm : ℝ}, 0 < ε → ε ≤ 1 → 2 / ε ≤ τm → ∀ {Y e : ℝ → ℝ},
    Y = referenceY ε e → MapsTo e (Ici 0) (Icc 0 (ε / 8)) → ContinuousOn Y (Ici 0) →
    (∀ τ ∈ Icc 0 τm, 0 ≤ Y τ) → (Real.sqrt ε)⁻¹ - d ≤ ∫ τ in 0..τm, Y τ

register_constant torus.earlyExponent "the exponent c of the early bound |a(τ)| ≤ \
  exp (c - ε^(-1/2)) |a(τm)| on the first unit of time, for an amplitude that follows the \
  reference amplitude within the factors e^(±ε) of (2.9)" upper
  mono (by
    intro v w hv hvw ε T τm τ Y e A hε h2ε hm hform he hY hcap hnonneg hτ hτT hmT hcompare
    have hpeak : 0 ≤ A τm := le_trans (mul_nonneg (Real.exp_pos _).le
      (Real.exp_pos _).le) (hcompare τm ⟨(div_pos two_pos hε).le.trans hm, hmT⟩).1
    exact (hv hε h2ε hm hform he hY hcap hnonneg hτ hτT hmT hcompare).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpeak))
  := fun c ↦ ∀ {ε T τm τ : ℝ} {Y e A : ℝ → ℝ}, 0 < ε → 2 * ε ≤ 1 → 2 / ε ≤ τm →
    Y = referenceY ε e → MapsTo e (Ici 0) (Icc 0 (ε / 8)) → ContinuousOn Y (Ici 0) →
    (∀ t ∈ Ici 0, Y t ≤ 1) → (∀ t ∈ Icc 0 τm, 0 ≤ Y t) → τ ∈ Icc 0 1 → τ ≤ T → τm ≤ T →
    (∀ t ∈ Icc 0 T, Real.exp (-ε) * referenceV Y t ≤ A t ∧ A t ≤ Real.exp ε * referenceV Y t) →
    A τ ≤ Real.exp (c - (Real.sqrt ε)⁻¹) * A τm

register_condition torus.couplingWindow "the first couplings at the crossings lie in [π, 4π], \
  as the choice of a later wave assumes"
  := torus.couplingUpper.holds (4 * Real.pi) ∧ torus.couplingLower.holds Real.pi
register_condition torus.lifespanInside "the limit of the activation times lies below the end \
  S_j = t_j + 2 τ_j of the time interval of every wave"
  := ∃ N : ℝ, ∀ P : InductiveEulerParameters, N ≤ P.frequency 0 → ∀ t : ℕ → ℝ,
    (∀ j, 0 ≤ t (j + 1) - t j ∧ t (j + 1) - t j ≤ inductionHalfLength P.frequency j) →
      ∃ T : ℝ, Tendsto t atTop (𝓝 T) ∧ ∀ j, T < P.slab (j + 1) (t j)

constant_source torus.gainRatio "Alpöge, Buckmaster and Coiculescu, proof of Theorem 7.1, item 3: \
  L_{j+1}/L_j = K_{j+2} ≥ 640" printed := 640
constant_source torus.firstFrequency "Alpöge, Buckmaster and Coiculescu, Subsection 1.5: N ≥ B(1) \
  and the floor (1.13), log B(s) ≥ 4 K(s+1)³ with K(s) = 320 b (s+1)"
constant_source torus.ratioStep "Alpöge, Buckmaster and Coiculescu, (7.9)" printed := 1 / 32
constant_source torus.firstRatio "Alpöge, Buckmaster and Coiculescu, proof of Theorem 7.1, item 3: \
  ε₁ ≤ (log N)⁻²"
constant_source torus.drift "Alpöge, Buckmaster and Coiculescu, proof of Theorem 7.1, item 3: \
  |log (ν_j(t_{j+1})/(2π))| ≤ 4 ε₁" printed := 4
constant_source torus.couplingUpper "Alpöge, Buckmaster and Coiculescu, (7.3)"
  printed := 4 * Real.pi
constant_source torus.couplingLower "Alpöge, Buckmaster and Coiculescu, (7.3)" printed := Real.pi
constant_source torus.halfLengthRatio "Alpöge, Buckmaster and Coiculescu, (7.7)" printed := 1 / 4
constant_source torus.lifespanFactor "Alpöge, Buckmaster and Coiculescu, end of the proof of \
  Theorem 7.1: T_∞ - t_j ≤ ∑_{p ≥ j} τ_p ≤ (4/3) τ_j" printed := 4 / 3
constant_source torus.gainDeficit "Alpöge, Buckmaster and Coiculescu, Lemma 2.4" printed := 1
constant_source torus.gainDeficit "Alpöge, Buckmaster and Coiculescu, proof of Lemma 2.4: \
  ∫₀^τm Y ≥ 2^(-1/2) (2/ε)^(1/2) - (1/4) log 2" printed := Real.log 2 / 4
constant_source torus.earlyExponent "Alpöge, Buckmaster and Coiculescu, (2.15)" printed := 3

/-! ## The proved values -/

/-- **The gains grow by the factor `640`.** On every parameter record
`640 · 4 log λ_{i+1} ≤ 4 log λ_{i+2}` for all `i`. This is `frequencySchedule_gain_ratio`: the
order `q_{i+2}` is at least one, so the exponent `K(q_{i+2}) = 320 b (q_{i+2} + 1)` is at least
`640`. -/
@[bounds torus.gainRatio] theorem gainRatio_ge : torus.gainRatio.holds 640 := fun P i ↦
  (frequencySchedule_gain_ratio P.exponentParameter P.order P.frequency
    (fun j ↦ 4 * Real.log (P.frequency (j + 1))) i P.exponentParameter_ge
    (P.order_maximum i).1.1 (one_lt_frequency P (i + 1)) (P.frequency_step (i + 1))
    (fun _ ↦ rfl)).2

/-- **The first frequency is at least `exp (4 · 960³)`.** On every parameter record
`log λ₀ ≥ 4 · 960³`: the first frequency is at least the threshold `B(1)`, and the floor (1.13)
gives `log B(1) ≥ 4 K(2)³` with `K(2) = 960 b ≥ 960`. -/
@[bounds torus.firstFrequency] theorem firstFrequency_ge :
    torus.firstFrequency.holds (4 * 960 ^ 3) := by
  intro P
  have hb : (1 : ℝ) ≤ P.exponentParameter := by exact_mod_cast P.exponentParameter_ge
  have hK : (960 : ℝ) ≤ frequencyExponent P.exponentParameter (1 + 1) := by
    unfold frequencyExponent
    push_cast
    linarith
  calc (4 : ℝ) * 960 ^ 3 ≤ 4 * (frequencyExponent P.exponentParameter (1 + 1) : ℝ) ^ 3 := by
        gcongr
    _ ≤ Real.log (P.threshold 1) := P.threshold_floor 1 le_rfl
    _ ≤ Real.log (P.frequency 0) :=
        Real.log_le_log (P.threshold_pos 1 le_rfl) P.initial_threshold

/-- The first frequency of every parameter record is at least `e⁴`, as
`frequencySchedule_physical_coupling_prefix_bounds` asks: `firstFrequency_ge`. -/
private theorem exp_four_le_frequency (P : InductiveEulerParameters) :
    Real.exp 4 ≤ P.frequency 0 :=
  calc Real.exp 4 ≤ Real.exp (Real.log (P.frequency 0)) :=
        Real.exp_le_exp.2 (le_trans (by norm_num) (firstFrequency_ge P))
    _ = P.frequency 0 := Real.exp_log (zero_lt_one.trans (one_lt_frequency P 0))

/-- The bound of the authors for a chain of crossings: `|log (ν_j / 2π)| ≤ 4 ε₁`,
`4 ε₁ ≤ 4 (log λ₀)⁻²` and `π ≤ ν_j ≤ 4π` for every `j ≤ n`. -/
private theorem crossings_bounds {P : InductiveEulerParameters} {ν : ℕ → ℝ} {n : ℕ}
    (h : Crossings P ν n) :
    ∀ j ≤ n, |Real.log (ν j / (2 * Real.pi))| ≤ 4 * scheduledCrossingRatio P.frequency 0 ∧
      4 * scheduledCrossingRatio P.frequency 0 ≤ 4 * (Real.log (P.frequency 0) ^ 2)⁻¹ ∧
      Real.pi ≤ ν j ∧ ν j ≤ 4 * Real.pi :=
  frequencySchedule_physical_coupling_prefix_bounds n P.exponentParameter_ge
    (exp_four_le_frequency P) P.frequency_step P.order_maximum h.1 h.2

/-- **The ratios fall by the factor `32`.** On every parameter record the prescribed ratios of the
couplings satisfy `ε_{i+1} ≤ ε_i / 32`, which is (7.9) as `frequencySchedule_crossing_ratios`
states it. -/
@[bounds torus.ratioStep] theorem ratioStep_le : torus.ratioStep.holds (1 / 32) := by
  intro P i
  have h := ((frequencySchedule_crossing_ratios P.exponentParameter_ge
    P.terminal_frequency_zero_gt_one P.frequency_step P.order_maximum).1 i).2
  linarith

/-- **The first couplings drift by at most `4 ε₁`.** For every chain of crossings of a parameter
record, `|log (ν_j / 2π)| ≤ 4 ε₁` for all `j ≤ n`; this is
`frequencySchedule_physical_coupling_prefix_bounds`. -/
@[bounds torus.drift] theorem drift_le : torus.drift.holds 4 := fun _ _ _ h j hj ↦
  (crossings_bounds h j hj).1

/-- **The first couplings are at most `4π`.** For every chain of crossings of a parameter record,
`ν_j ≤ 4π` for all `j ≤ n`: the upper half of the bound `π ≤ ν_j ≤ 4π` of (7.3), from
`frequencySchedule_physical_coupling_prefix_bounds`. -/
@[bounds torus.couplingUpper] theorem couplingUpper_le : torus.couplingUpper.holds (4 * Real.pi) :=
  fun _ _ _ h j hj ↦ (crossings_bounds h j hj).2.2.2

/-- **The first couplings are at least `π`.** For every chain of crossings of a parameter record,
`π ≤ ν_j` for all `j ≤ n`: the lower half of the bound of (7.3), from
`frequencySchedule_physical_coupling_prefix_bounds`. -/
@[bounds torus.couplingLower] theorem couplingLower_ge : torus.couplingLower.holds Real.pi :=
  fun _ _ _ h j hj ↦ (crossings_bounds h j hj).2.2.1

/-- **The half lengths fall by the factor `4`.** There is a first frequency above which every
parameter record has `τ_{j+1} ≤ τ_j / 4` for all `j`: the second inequality of (7.7), from
`InductiveEulerParameters.exists_lifetime_threshold`. -/
@[bounds torus.halfLengthRatio] theorem halfLengthRatio_le :
    torus.halfLengthRatio.holds (1 / 4) := by
  obtain ⟨N, hN⟩ := exists_lifetime_threshold
  exact ⟨N, fun P hP j ↦ by linarith [((hN P hP).step j).2.2]⟩

/-- **The time left after an activation is at most `4/3` of the half length.** There is a first
frequency above which every parameter record has `∑_{n ≥ 0} τ_{j+n} ≤ (4/3) τ_j`, the series
converging, for all `j`: `activationLifetime_tail` with (7.7). -/
@[bounds torus.lifespanFactor] theorem lifespanFactor_le :
    torus.lifespanFactor.holds (4 / 3) := by
  obtain ⟨N, hN⟩ := exists_lifetime_threshold
  exact ⟨N, fun P hP j ↦ activationLifetime_tail (fun k ↦ ((hN P hP).step k).1.le)
    (fun k ↦ ((hN P hP).step k).2.2) j⟩

attribute [bounds torus.gainDeficit] riccati_gain_bound

/-- **The early bound (2.15) with the exponent `3`.** For `0 < ε ≤ 1/2`, a function
`Y = referenceY ε e` with `0 ≤ e ≤ ε/8`, continuous on `[0, ∞)`, at most one there and nonnegative
on `[0, τm]` for some `τm ≥ 2/ε`, and an amplitude `A` with `e^(-ε) v_g ≤ A ≤ e^ε v_g` on `[0, T]`,
where `v_g = referenceV Y` and `τm ≤ T`: `A τ ≤ exp (3 - ε^(-1/2)) A τm` for every `τ` in `[0, 1]`
with `τ ≤ T`. This is `amplitude_initial_window_of_reference_comparison` with the gain of
`riccati_gain_bound`. -/
@[bounds torus.earlyExponent] theorem earlyExponent_le : torus.earlyExponent.holds 3 := by
  intro ε T τm τ Y e A hε h2ε hm hform he hY hcap hnonneg hτ hτT hmT hcompare
  exact amplitude_initial_window_of_reference_comparison h2ε hY hcap
    (riccati_gain_bound hε (by linarith) hm hform he hY hnonneg) hτ hτT
    ⟨(div_pos two_pos hε).le.trans hm, hmT⟩ hcompare

/-! ## The derivations -/

/-- **The ratio step from the gain ratio.** If the gains of every parameter record grow by a
factor of at least `g > 0`, then every two successive prescribed ratios satisfy
`ε_{i+1} ≤ ε_i / g²`, because `ε_i = L_{i+2}⁻²` and `L_{i+3} ≥ g L_{i+2} > 0`. -/
@[derives torus.ratioStep] theorem ratioStep_le_of_gainRatio (g : ℝ)
    (hg : torus.gainRatio.holds g) (hpos : 0 < g) : torus.ratioStep.holds (1 / g ^ 2) := by
  intro P i
  have hga : 0 < g * (4 * Real.log (P.frequency (i + 3))) := mul_pos hpos (gain_pos P (i + 3))
  have hstep : g * (4 * Real.log (P.frequency (i + 3))) ≤ 4 * Real.log (P.frequency (i + 4)) :=
    hg P (i + 2)
  change ((4 * Real.log (P.frequency (i + 4))) ^ 2)⁻¹ ≤
    1 / g ^ 2 * ((4 * Real.log (P.frequency (i + 3))) ^ 2)⁻¹
  rw [one_div, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (pow_pos hga 2) (pow_le_pow_left₀ hga.le hstep 2)

/-- **The first ratio from the gain ratio and the first frequency.** If the gains of every
parameter record grow by a factor of at least `g > 0` and `log λ₀ ≥ ℓ > 0`, then the first
prescribed ratio is `ε₁ = L₂⁻² ≤ 1/(16 g⁴ ℓ²)`, because `L₂ ≥ g² L₀` and `L₀ = 4 log λ₁ ≥ 4 ℓ`. -/
@[derives torus.firstRatio] theorem firstRatio_le (g ℓ : ℝ) (hg : torus.gainRatio.holds g)
    (hℓ : torus.firstFrequency.holds ℓ) (hgpos : 0 < g) (hℓpos : 0 < ℓ) :
    torus.firstRatio.holds (1 / (16 * g ^ 4 * ℓ ^ 2)) := by
  intro P
  have h₀ : 4 * ℓ ≤ 4 * Real.log (P.frequency 1) := by
    have := Real.log_le_log (zero_lt_one.trans (one_lt_frequency P 0))
      (P.terminal_frequency_mono (Nat.zero_le 1))
    linarith [hℓ P]
  have h₁ : g * (4 * Real.log (P.frequency 1)) ≤ 4 * Real.log (P.frequency 2) := hg P 0
  have h₂ : g * (4 * Real.log (P.frequency 2)) ≤ 4 * Real.log (P.frequency 3) := hg P 1
  have hlow : 4 * g ^ 2 * ℓ ≤ 4 * Real.log (P.frequency 3) :=
    calc 4 * g ^ 2 * ℓ = g * (g * (4 * ℓ)) := by ring
      _ ≤ g * (g * (4 * Real.log (P.frequency 1))) := by gcongr
      _ ≤ g * (4 * Real.log (P.frequency 2)) := by gcongr
      _ ≤ 4 * Real.log (P.frequency 3) := h₂
  have hpos : 0 < 4 * g ^ 2 * ℓ := by positivity
  change ((4 * Real.log (P.frequency 3)) ^ 2)⁻¹ ≤ 1 / (16 * g ^ 4 * ℓ ^ 2)
  rw [show (16 : ℝ) * g ^ 4 * ℓ ^ 2 = (4 * g ^ 2 * ℓ) ^ 2 by ring, one_div]
  exact inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hlow 2)

/-- **The drift of the first coupling from the ratio step.** If every two successive prescribed
ratios satisfy `ε_{i+1} ≤ ρ ε_i` with `0 ≤ ρ < 1`, then every chain of crossings of a parameter
record has `|log (ν_j / 2π)| ≤ 2 ε₁ / (1 - ρ)` for all `j ≤ n`. A crossing changes the logarithm
of the first coupling by at most `2 ε_i ≤ 2 ρ^i ε₁`, and the geometric sum of these changes is at
most `2 ε₁ / (1 - ρ)`. For `ρ = 1/32` this is `64/31`, where
`firstCoupling_cumulative_log_bound` states `4`. -/
@[derives torus.drift] theorem drift_le_of_ratioStep (ρ : ℝ) (hρ : torus.ratioStep.holds ρ)
    (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) : torus.drift.holds (2 / (1 - ρ)) := by
  intro P ν n h j hj
  have hgeom (i : ℕ) : scheduledCrossingRatio P.frequency i ≤
      ρ ^ i * scheduledCrossingRatio P.frequency 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc scheduledCrossingRatio P.frequency (i + 1)
          ≤ ρ * scheduledCrossingRatio P.frequency i := hρ P i
        _ ≤ ρ * (ρ ^ i * scheduledCrossingRatio P.frequency 0) := mul_le_mul_of_nonneg_left ih h₀
        _ = ρ ^ (i + 1) * scheduledCrossingRatio P.frequency 0 := by ring
  have hterm : ∀ i ∈ Finset.range j,
      Real.log (ν (i + 1) / ν i) = Real.log (ν (i + 1)) - Real.log (ν i) := by
    intro i hi
    have hi' : i < j := Finset.mem_range.1 hi
    exact Real.log_div (h.pos (by omega)).ne' (h.pos (by omega)).ne'
  have htel : Real.log (ν j / ν 0) = ∑ i ∈ Finset.range j, Real.log (ν (i + 1) / ν i) := by
    rw [Finset.sum_congr rfl hterm, Real.log_div (h.pos hj).ne' (h.pos (Nat.zero_le n)).ne']
    exact (Finset.sum_range_sub (fun i ↦ Real.log (ν i)) j).symm
  have hsum : ∑ i ∈ Finset.range j, ρ ^ i ≤ 1 / (1 - ρ) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := j) h₀ h₁
    rwa [pow_zero, ← Finset.range_eq_Ico] at this
  have hε₀ : 0 ≤ scheduledCrossingRatio P.frequency 0 := scheduledCrossingRatio_nonneg P.frequency 0
  calc |Real.log (ν j / (2 * Real.pi))|
      = |∑ i ∈ Finset.range j, Real.log (ν (i + 1) / ν i)| := by rw [← h.1, htel]
    _ ≤ ∑ i ∈ Finset.range j, |Real.log (ν (i + 1) / ν i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range j, 2 * (ρ ^ i * scheduledCrossingRatio P.frequency 0) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i < n := by have := Finset.mem_range.1 hi; omega
        exact (h.2 i hi').coupling_step.2.2.trans (by linarith [hgeom i])
    _ = 2 * scheduledCrossingRatio P.frequency 0 * ∑ i ∈ Finset.range j, ρ ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ 2 * scheduledCrossingRatio P.frequency 0 * (1 / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hε₀)
    _ = 2 / (1 - ρ) * scheduledCrossingRatio P.frequency 0 := by ring

/-- **The first couplings from above, from the drift.** If `|log (ν_j / 2π)| ≤ c ε₁` for every
chain of crossings, with `c ≥ 0`, and `ε₁ ≤ e` on every parameter record, then every first
coupling at a crossing is at most `2π exp (c e)`. -/
@[derives torus.couplingUpper] theorem couplingUpper_le_of_drift (c e : ℝ)
    (hc : torus.drift.holds c) (he : torus.firstRatio.holds e) (hc₀ : 0 ≤ c) :
    torus.couplingUpper.holds (2 * Real.pi * Real.exp (c * e)) := by
  intro P ν n h j hj
  have hp : 0 < 2 * Real.pi := by positivity
  have hlog : Real.log (ν j / (2 * Real.pi)) ≤ c * e :=
    (le_abs_self _).trans ((hc P ν n h j hj).trans (mul_le_mul_of_nonneg_left (he P) hc₀))
  have hle := (Real.log_le_iff_le_exp (div_pos (h.pos hj) hp)).1 hlog
  rw [div_le_iff₀ hp] at hle
  calc ν j ≤ Real.exp (c * e) * (2 * Real.pi) := hle
    _ = 2 * Real.pi * Real.exp (c * e) := by ring

/-- **The first couplings from below, from the drift.** If `|log (ν_j / 2π)| ≤ c ε₁` for every
chain of crossings, with `c ≥ 0`, and `ε₁ ≤ e` on every parameter record, then every first
coupling at a crossing is at least `2π exp (-c e)`. -/
@[derives torus.couplingLower] theorem couplingLower_ge_of_drift (c e : ℝ)
    (hc : torus.drift.holds c) (he : torus.firstRatio.holds e) (hc₀ : 0 ≤ c) :
    torus.couplingLower.holds (2 * Real.pi * Real.exp (-(c * e))) := by
  intro P ν n h j hj
  have hp : 0 < 2 * Real.pi := by positivity
  have hlog : -(c * e) ≤ Real.log (ν j / (2 * Real.pi)) :=
    (neg_le_neg ((hc P ν n h j hj).trans (mul_le_mul_of_nonneg_left (he P) hc₀))).trans
      (neg_abs_le _)
  have hle := (Real.le_log_iff_exp_le (div_pos (h.pos hj) hp)).1 hlog
  rw [le_div_iff₀ hp] at hle
  calc 2 * Real.pi * Real.exp (-(c * e)) = Real.exp (-(c * e)) * (2 * Real.pi) := by ring
    _ ≤ ν j := hle

/-- A geometric tail: if `0 ≤ τ j` and `τ (j + 1) ≤ ρ τ j` for all `j`, with `0 ≤ ρ < 1`, then
`∑ n, τ (j + n)` converges and is at most `τ j / (1 - ρ)`. -/
private theorem tail_le_of_ratio {τ : ℕ → ℝ} {ρ : ℝ} (hτ : ∀ j, 0 ≤ τ j) (h₀ : 0 ≤ ρ)
    (h₁ : ρ < 1) (hstep : ∀ j, τ (j + 1) ≤ ρ * τ j) (j : ℕ) :
    Summable (fun n ↦ τ (j + n)) ∧ ∑' n, τ (j + n) ≤ 1 / (1 - ρ) * τ j := by
  have hterm (n : ℕ) : τ (j + n) ≤ τ j * ρ ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc τ (j + (n + 1)) ≤ ρ * τ (j + n) := hstep (j + n)
        _ ≤ ρ * (τ j * ρ ^ n) := mul_le_mul_of_nonneg_left ih h₀
        _ = τ j * ρ ^ (n + 1) := by ring
  have hg := summable_geometric_of_lt_one h₀ h₁
  have hs : Summable (fun n ↦ τ (j + n)) :=
    (hg.mul_left (τ j)).of_nonneg_of_le (fun n ↦ hτ (j + n)) hterm
  refine ⟨hs, ?_⟩
  calc ∑' n, τ (j + n) ≤ ∑' n, τ j * ρ ^ n := hs.tsum_le_tsum hterm (hg.mul_left (τ j))
    _ = 1 / (1 - ρ) * τ j := by rw [tsum_mul_left, tsum_geometric_of_lt_one h₀ h₁]; ring

/-- **The time left after an activation, from the ratio of the half lengths.** If above some
first frequency every parameter record has `τ_{j+1} ≤ ρ τ_j` with `0 ≤ ρ < 1`, then above the same
first frequency `∑_{n ≥ 0} τ_{j+n}` converges and is at most `τ_j / (1 - ρ)`. For `ρ = 1/4` this
is `activationLifetime_tail`. -/
@[derives torus.lifespanFactor] theorem lifespanFactor_le_of_halfLengthRatio (ρ : ℝ)
    (hρ : torus.halfLengthRatio.holds ρ) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    torus.lifespanFactor.holds (1 / (1 - ρ)) := by
  obtain ⟨N, hN⟩ := hρ
  exact ⟨N, fun P hP j ↦ tail_le_of_ratio (fun k ↦ (halfLength_pos P k).le) h₀ h₁ (hN P hP) j⟩

/-- **The early bound from the gain of Lemma 2.4.** If the reference solution gains
`∫₀^τm Y ≥ ε^(-1/2) - d`, then, in the setting of `earlyExponent_le`,
`A τ ≤ exp (2 + d - ε^(-1/2)) A τm` for every `τ` in `[0, 1]` with `τ ≤ T`: the reference amplitude
is at most `e` on `[0, 1]` because `Y ≤ 1`, it is at least `exp (ε^(-1/2) - d)` at `τm`, and the
comparison at both times costs `e^(2ε) ≤ e`. For `d = 1` this is
`amplitude_initial_window_of_reference_comparison`. -/
@[derives torus.earlyExponent] theorem earlyExponent_le_of_gainDeficit (d : ℝ)
    (hd : torus.gainDeficit.holds d) : torus.earlyExponent.holds (2 + d) := by
  intro ε T τm τ Y e A hε h2ε hm hform he hY hcap hnonneg hτ hτT hmT hcompare
  have hgain := hd hε (by linarith) hm hform he hY hnonneg
  have hYi : IntervalIntegrable Y MeasureTheory.volume 0 τ :=
    (hY.mono fun t ht ↦ by rw [uIcc_of_le hτ.1] at ht; exact ht.1).intervalIntegrable
  have hint : (∫ t in (0 : ℝ)..τ, Y t) ≤ 1 := by
    have hi := intervalIntegral.integral_mono_on hτ.1 hYi
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (1 : ℝ)))
      (fun t ht ↦ hcap t ht.1)
    simpa using hi.trans (by simpa using hτ.2)
  have hnow := (hcompare τ ⟨hτ.1, hτT⟩).2
  have hpeak := (hcompare τm ⟨(div_pos two_pos hε).le.trans hm, hmT⟩).1
  have key : Real.exp ε * Real.exp 1 ≤
      Real.exp (2 + d - (Real.sqrt ε)⁻¹) * (Real.exp (-ε) * Real.exp ((Real.sqrt ε)⁻¹ - d)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc A τ ≤ Real.exp ε * Real.exp (∫ t in (0 : ℝ)..τ, Y t) := hnow
    _ ≤ Real.exp ε * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hint) (Real.exp_pos _).le
    _ ≤ Real.exp (2 + d - (Real.sqrt ε)⁻¹) *
          (Real.exp (-ε) * Real.exp ((Real.sqrt ε)⁻¹ - d)) := key
    _ ≤ Real.exp (2 + d - (Real.sqrt ε)⁻¹) *
          (Real.exp (-ε) * Real.exp (∫ t in (0 : ℝ)..τm, Y t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hgain)
          (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ Real.exp (2 + d - (Real.sqrt ε)⁻¹) * A τm :=
        mul_le_mul_of_nonneg_left hpeak (Real.exp_pos _).le

/-! ## The conditions -/

/-- `RatiosAdmissible`: on every parameter record, any two successive ratios of the couplings that
the schedule prescribes satisfy the hypothesis `0 < ε₊ ≤ ε/32` of Proposition 2.6. -/
def RatiosAdmissible : Prop := ∀ (P : InductiveEulerParameters) (i : ℕ),
  0 < scheduledCrossingRatio P.frequency (i + 1) ∧
    scheduledCrossingRatio P.frequency (i + 1) ≤ scheduledCrossingRatio P.frequency i / 32

register_condition torus.crossingRatio "two successive ratios prescribed by the schedule meet \
  the hypothesis 0 < ε₊ ≤ ε/32 of Proposition 2.6"
  := RatiosAdmissible

/-- **Proposition 2.6 can take the prescribed ratios.** If every two successive prescribed ratios
satisfy `ε_{i+1} ≤ ρ ε_i` with `ρ ≤ 1/32`, then `RatiosAdmissible` holds; the prescribed ratios
are positive because the gains are. -/
@[closes torus.crossingRatio] theorem ratiosAdmissible_of_ratioStep (ρ : ℝ)
    (hρ : torus.ratioStep.holds ρ) (h : ρ ≤ 1 / 32) : RatiosAdmissible := by
  intro P i
  refine ⟨inv_pos.2 (pow_pos (gain_pos P (i + 1 + 3)) 2), (hρ P i).trans ?_⟩
  calc ρ * scheduledCrossingRatio P.frequency i ≤ 1 / 32 * scheduledCrossingRatio P.frequency i :=
        mul_le_mul_of_nonneg_right h (scheduledCrossingRatio_nonneg P.frequency i)
    _ = scheduledCrossingRatio P.frequency i / 32 := by ring

/-- **The first couplings stay in `[π, 4π]`.** If `|log (ν_j / 2π)| ≤ c ε₁` for every chain of
crossings, with `c ≥ 0`, and `ε₁ ≤ e` on every parameter record, and `c e ≤ log 2`, then every
first coupling at a crossing lies between `π` and `4π`, the window that the choice of a later wave
assumes (`TorusEuler.MovingWaveVector.exists_frequencySchedule_selectLaterWave`). -/
@[closes torus.couplingWindow] theorem couplingWindow_of_drift (c e : ℝ)
    (hc : torus.drift.holds c) (he : torus.firstRatio.holds e) (hc₀ : 0 ≤ c)
    (h : c * e ≤ Real.log 2) :
    torus.couplingUpper.holds (4 * Real.pi) ∧ torus.couplingLower.holds Real.pi := by
  refine ⟨torus.couplingUpper.mono _ _ (couplingUpper_le_of_drift c e hc he hc₀) ?_,
    torus.couplingLower.mono _ _ (couplingLower_ge_of_drift c e hc he hc₀) ?_⟩
  · have h2 : Real.exp (c * e) ≤ 2 :=
      (Real.exp_le_exp.2 h).trans_eq (Real.exp_log two_pos)
    nlinarith [Real.pi_pos]
  · have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(c * e)) := by
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log two_pos, one_div]
        _ ≤ Real.exp (-(c * e)) := Real.exp_le_exp.2 (neg_le_neg h)
    nlinarith [Real.pi_pos]

/-- **The limit of the activation times lies inside every time interval.** If above some first
frequency every parameter record has `∑_{n ≥ 0} τ_{j+n} ≤ c τ_j`, the series converging, with
`c < 2`, then above the same first frequency, for activation times `t` whose increments lie in
`[0, τ_j]`, the times converge to some `T` with `T < S_j = t_j + 2 τ_j` for all `j`
(`InductiveEulerParameters.slab`): what is left after `t_j` is at most `∑_{n ≥ 0} τ_{j+n}`. This is
the last clause of Theorem 7.1, `T_∞ < S_j`. -/
@[closes torus.lifespanInside] theorem lifespanInside_of_lifespanFactor (c : ℝ)
    (hc : torus.lifespanFactor.holds c) (h : c < 2) :
    ∃ N : ℝ, ∀ P : InductiveEulerParameters, N ≤ P.frequency 0 → ∀ t : ℕ → ℝ,
      (∀ j, 0 ≤ t (j + 1) - t j ∧ t (j + 1) - t j ≤ inductionHalfLength P.frequency j) →
      ∃ T : ℝ, Tendsto t atTop (𝓝 T) ∧ ∀ j, T < P.slab (j + 1) (t j) := by
  obtain ⟨N, hN⟩ := hc
  refine ⟨N, fun P hP t ht ↦ ?_⟩
  have hτ : Summable (inductionHalfLength P.frequency) := by
    simpa using (hN P hP 0).1
  have hd : Summable fun n ↦ t (n + 1) - t n :=
    hτ.of_nonneg_of_le (fun j ↦ (ht j).1) (fun j ↦ (ht j).2)
  refine ⟨t 0 + ∑' n, (t (n + 1) - t n), ?_, fun j ↦ ?_⟩
  · refine (hd.hasSum.tendsto_sum_nat.const_add (t 0)).congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [Finset.sum_range_sub]
    ring
  · have hadd := hd.sum_add_tsum_nat_add j
    simp only [Finset.sum_range_sub] at hadd
    have htail : ∑' n, (t (n + j + 1) - t (n + j)) ≤ c * inductionHalfLength P.frequency j :=
      calc ∑' n, (t (n + j + 1) - t (n + j)) ≤ ∑' n, inductionHalfLength P.frequency (j + n) :=
            ((summable_nat_add_iff j).2 hd).tsum_le_tsum
              (fun n ↦ by rw [Nat.add_comm n j]; exact (ht (j + n)).2) (hN P hP j).1
        _ ≤ c * inductionHalfLength P.frequency j := (hN P hP j).2
    have hlt : c * inductionHalfLength P.frequency j < 2 * inductionHalfLength P.frequency j :=
      mul_lt_mul_of_pos_right h (halfLength_pos P j)
    rw [slab_succ]
    linarith

propagate_constants

end TorusEuler.Constants
