/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AmplificationCrossing.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.ReferenceLateBounds
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The crossing of Proposition 2.6: existence and location

After its peak a wave must reach a crossing, where the ratio of its two couplings equals the value
`ε₊` prescribed for the next wave.
`TorusEuler.AmplificationCrossing.exists_crossing_of_couplingRatio` finds one strictly between `τm`
and `2/√(εε₊) ≤ T` for every continuous `ρ` with `s/2 ≤ ρ ≤ 3s/2` on `[√2/ε, T]`, and shows
`1/(4ε₊) ≤ x ≤ 3/(2ε₊)` at every crossing in `[τm, T]`. Here `0 < ε₊ ≤ ε/32`, `2/ε ≤ τm ≤ 3/ε`,
`x = ετ²/2`, `s = (1+x²)^(-1/2)`. `Euler.Torus.Amplification.GrowingAmplitudePeak` turns the bounds
on `x` into bounds on the wave strength.

## Motivation

After its peak a wave must reach a time at which the ratio `η₊/ν₊` of its two couplings equals
the value `ε₊` prescribed for the wave after it. The paper calls such a time a crossing, and the
next wave is activated there. Is there a crossing, and where is it? This module carries the
second paragraph of the proof of Proposition 2.6 of the paper (Section 2.2): a crossing exists
between the peak time `τm` of the reference solution and `2(εε₊)^(-1/2)`, and at every crossing
after `τm` the reference clock `x = ετ²/2` is comparable to `1/ε₊`. In the proof of Theorem 1.1
the crossing is the activation time of the next wave, and the bounds on `x` give the strength of
the current wave at that time.

## The idea

By (2.10) of Lemma 2.5 the ratio lies between `s/2` and `3s/2` for `τ ≥ √2/ε`, where
`s = (1 + x²)^(-1/2)`. After `τm ≥ 2/ε` the clock satisfies `x ≥ 2/ε ≥ 1`, so
`1/(2x) ≤ s ≤ 1/x`, and the ratio lies between `1/(4x)` and `3/(2x)`. At `τm` the clock is at
most `9/(2ε)`, so the ratio is at least `ε/18`, which is more than `ε₊` because `ε₊ ≤ ε/32`. At
`τ = 2(εε₊)^(-1/2)` the clock is `2/ε₊` and the ratio is at most `3ε₊/4`. The ratio is
continuous, so it takes the value `ε₊` strictly between the two times. At any crossing the
two-sided bound for the ratio reads `1/(4ε₊) ≤ x ≤ 3/(2ε₊)`.

## Main results

* **definition** `TorusEuler.AmplificationCrossing.crossingHorizon`: the time `2/√(ε ε₊)`, the
  right end of the interval in which the crossing is sought.
* **lemma** `TorusEuler.AmplificationCrossing.exists_crossing_and_x_bounds`: let `ε > 0`,
  `0 < ε₊ ≤ ε/32`, `2/ε ≤ τm ≤ 3/ε` and `2/√(ε ε₊) ≤ T`. For every function `ρ` that is
  continuous on `[τm, T]` and satisfies `1/(4x) ≤ ρ ≤ 3/(2x)` there, some `τ` strictly between
  `τm` and `2/√(ε ε₊)` has `ρ(τ) = ε₊`, and every `τ` in `[τm, T]` with `ρ(τ) = ε₊` has
  `1/(4ε₊) ≤ x(τ) ≤ 3/(2ε₊)`.
* **lemma** `TorusEuler.AmplificationCrossing.exists_crossing_of_couplingRatio`: the same
  conclusions for `0 < ε ≤ 1` when, instead of the bounds by `x`, the function satisfies
  `s/2 ≤ ρ ≤ 3s/2` on `[√2/ε, T]`, the late bounds of (2.10).

## Relations

The clock `TorusEuler.ReferenceRiccati.x`, the factor `TorusEuler.ReferenceRiccati.s` and the
bounds `TorusEuler.ReferenceRiccati.x_bounds_of_turning_time`,
`TorusEuler.ReferenceRiccati.s_le_inv_x` and `TorusEuler.ReferenceRiccati.inv_two_mul_x_le_s` are
from `Euler.Torus.Amplification.ReferenceRiccati` and
`Euler.Torus.Amplification.ReferenceLateBounds`. The second lemma is a corollary of the first.
`TorusEuler.ReferenceAmplitude.growing_amplitude_crossing_strength_and_gain`
(`Euler.Torus.Amplification.GrowingAmplitudePeak`) uses it and turns the bounds on `x` into the
strength bounds (2.14). The horizon appears in the statements of
`TorusEuler.MovingWaveVector.AmplificationWindow.exists_growingWave_crossing`, of
`TorusEuler.MovingWaveVector.PhysicalAmplification.GrowingCrossing` and of the later-wave
selection in `Euler.Torus.Amplification.LaterPhysicalAmplification`, and
`TorusEuler.crossingHorizon_eq_of_gains` (`Euler.Torus.Limit.InductiveActivationClock`) evaluates
it on the schedule.

## What stays open

The function `ρ` is any continuous function with the stated bounds. That the coupling ratio of
the growing wave is continuous and satisfies them is proved in
`Euler.Torus.Amplification.Couplings`. The time `τm` is an input; it is the zero of the Riccati
solution given by `TorusEuler.ReferenceRiccati.riccati_turning_time`. The crossing need not be
unique: `TorusEuler.AmplificationCrossing.exists_least_crossing_Icc`
(`Euler.Torus.Amplification.PhysicalAmplificationCrossing`) selects the first one.
-/

@[expose] public section

open Set

namespace TorusEuler.AmplificationCrossing

open ReferenceRiccati (x s x_bounds_of_turning_time s_le_inv_x inv_two_mul_x_le_s)

noncomputable section

/-- The right endpoint of the crossing interval in Proposition 2.6: the normalized time
`2 (ε next)^(-1/2)`, where `ε` is the coupling ratio of the current wave and `next` the ratio
prescribed for the wave after it. The crossing is sought between the peak time of the reference
solution and this time. -/
def crossingHorizon (ε next : ℝ) : ℝ := 2 / Real.sqrt (ε * next)

/-- If `0 < next ≤ ε/32`, the crossing horizon is at least `8/ε`. So it lies after the zero
`τm ≤ 3/ε` of the reference Riccati solution, and the interval of the crossing is not empty. -/
theorem eight_div_le_crossingHorizon {ε next : ℝ} (hε : 0 < ε) (hn : 0 < next)
    (hsmall : next ≤ ε / 32) : 8 / ε ≤ crossingHorizon ε next := by
  have hprod : 0 < ε * next := mul_pos hε hn
  have hsqrt : 0 < Real.sqrt (ε * next) := Real.sqrt_pos.2 hprod
  have hsquare : ε * next ≤ (ε / 4) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsmall hε.le
    nlinarith [sq_nonneg ε]
  have hroot : Real.sqrt (ε * next) ≤ ε / 4 := by
    calc
      Real.sqrt (ε * next) ≤ Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_le_sqrt hsquare
      _ = ε / 4 := Real.sqrt_sq (by positivity)
  unfold crossingHorizon
  apply (div_le_div_iff₀ hε hsqrt).2
  linarith

/-- At the crossing horizon the reference clock `x = ε τ²/2` has the value `2/next`, for positive
`ε` and `next`. -/
theorem x_crossingHorizon {ε next : ℝ} (hε : 0 < ε) (hn : 0 < next) :
    x ε (crossingHorizon ε next) = 2 / next := by
  have hprod : 0 < ε * next := mul_pos hε hn
  rw [x, crossingHorizon, div_pow, Real.sq_sqrt hprod.le]
  field_simp

/-- The existence and location estimates for the crossing in Proposition 2.6.
The hypotheses supply the continuous physical coupling ratio and its two late bounds.

Let `ε > 0`, `0 < next ≤ ε/32`, `2/ε ≤ τm ≤ 3/ε` and `crossingHorizon ε next ≤ T`. Let `ρ` be
continuous on `[τm, T]` with `1/(4 x) ≤ ρ ≤ 3/(2 x)` there, where `x = ε τ²/2`. Then some `τ`
strictly between `τm` and the horizon has `ρ(τ) = next`, and every `τ` in `[τm, T]` with
`ρ(τ) = next` has `1/(4 next) ≤ x(τ) ≤ 3/(2 next)`. In the application `ρ` is the coupling ratio
`η₊/ν₊` of the new wave and `τm` the peak time of the reference solution;
`exists_crossing_of_couplingRatio` derives the bounds by `x` from (2.10). The proof compares
`ρ` with `next` at the two ends, where `x ≤ 9/(2 ε)` and `x = 2/next`, and applies the
intermediate value theorem. -/
theorem exists_crossing_and_x_bounds {ε next τm T : ℝ} {ρ : ℝ → ℝ}
    (hε : 0 < ε) (hn : 0 < next) (hsmall : next ≤ ε / 32)
    (hτm : τm ∈ Icc (2 / ε) (3 / ε)) (hT : crossingHorizon ε next ≤ T)
    (hρ : ContinuousOn ρ (Icc τm T))
    (hbounds : ∀ τ ∈ Icc τm T, 1 / (4 * x ε τ) ≤ ρ τ ∧ ρ τ ≤ 3 / (2 * x ε τ)) :
    (∃ τ ∈ Ioo τm (crossingHorizon ε next), ρ τ = next) ∧
      ∀ τ ∈ Icc τm T, ρ τ = next → 1 / (4 * next) ≤ x ε τ ∧ x ε τ ≤ 3 / (2 * next) := by
  let b := crossingHorizon ε next
  -- the time `τm ≤ 3/ε` is before the horizon, which is at least `8/ε`
  have hmb : τm < b := hτm.2.trans_lt <|
    (div_lt_div_of_pos_right (by norm_num : (3 : ℝ) < 8) hε).trans_le
      (eight_div_le_crossingHorizon hε hn hsmall)
  have hx (τ : ℝ) (hτ : τm ≤ τ) : 0 < x ε τ := by
    have hτ₀ : 0 < τ := (div_pos (by norm_num : (0 : ℝ) < 2) hε).trans_le (hτm.1.trans hτ)
    unfold x
    positivity
  -- at `τm` the ratio is above `next`, because `x ≤ 9/(2ε)` there
  have hm : next < ρ τm := by
    have hm_bound := (hbounds τm ⟨le_rfl, hmb.le.trans hT⟩).1
    apply lt_of_lt_of_le _ hm_bound
    have hxm := (x_bounds_of_turning_time hε hτm).2
    have hmul : next * (4 * x ε τm) ≤ (ε / 32) * (4 * (9 / (2 * ε))) :=
      mul_le_mul hsmall (mul_le_mul_of_nonneg_left hxm (by norm_num))
        (mul_nonneg (by norm_num) (hx τm le_rfl).le)
        (div_nonneg hε.le (by norm_num))
    have hcancel : (ε / 32) * (4 * (9 / (2 * ε))) = 9 / 16 := by field_simp; norm_num
    rw [lt_div_iff₀ (mul_pos (by norm_num) (hx τm le_rfl))]
    rw [hcancel] at hmul
    linarith
  -- at the horizon the ratio is below `next`, because `x = 2/next` there
  have hb : ρ b < next := by
    apply lt_of_le_of_lt (hbounds b ⟨hmb.le, hT⟩).2
    change 3 / (2 * x ε (crossingHorizon ε next)) < next
    rw [x_crossingHorizon hε hn, div_lt_iff₀ (by positivity)]
    have hcancel : next * (2 * (2 / next)) = 4 := by field_simp; norm_num
    rw [hcancel]
    norm_num
  -- a crossing by the intermediate value theorem; then the bounds on `x` at any crossing
  constructor
  · obtain ⟨τ, hτ, hroot⟩ := intermediate_value_Icc' hmb.le
      (hρ.mono (Icc_subset_Icc_right hT)) (show next ∈ Icc (ρ b) (ρ τm) from ⟨hb.le, hm.le⟩)
    exact ⟨τ, ⟨hτ.1.lt_of_ne (by intro heq; subst τ; exact hm.ne hroot.symm),
      hτ.2.lt_of_ne (by intro heq; subst τ; exact hb.ne hroot)⟩, hroot⟩
  · intro τ hτ hcross
    obtain ⟨hl, hu⟩ := hbounds τ hτ
    rw [hcross, div_le_iff₀ (mul_pos (by norm_num) (hx τ hτ.1))] at hl
    rw [hcross, le_div_iff₀ (mul_pos (by norm_num) (hx τ hτ.1))] at hu
    constructor
    · rw [div_le_iff₀ (by positivity)]
      convert hl using 1; ring
    · rw [le_div_iff₀ (by positivity)]
      convert hu using 1; ring

/-- The late bounds of Lemma 2.5 imply the crossing in Proposition 2.6.

Let `0 < ε ≤ 1`, `0 < next ≤ ε/32`, `2/ε ≤ τm ≤ 3/ε` and `crossingHorizon ε next ≤ T`. Let `ρ` be
continuous on `[τm, T]` with `s/2 ≤ ρ ≤ 3 s/2` on `[√2/ε, T]`, where `s = (1 + x²)^(-1/2)`; this
is the second estimate of (2.10) for the ratio `η₊/ν₊`. Then the conclusions of
`exists_crossing_and_x_bounds` hold: a crossing strictly between `τm` and the horizon, and
`1/(4 next) ≤ x ≤ 3/(2 next)` at every crossing in `[τm, T]`.
`ReferenceAmplitude.growing_amplitude_crossing_strength_and_gain` uses this form. The proof:
after `τm` the clock is at least one, so `1/(2 x) ≤ s ≤ 1/x`, and the bounds by `s` give the
bounds by `x` that `exists_crossing_and_x_bounds` asks for. -/
theorem exists_crossing_of_couplingRatio {ε next τm T : ℝ} {ρ : ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hn : 0 < next) (hsmall : next ≤ ε / 32)
    (hτm : τm ∈ Icc (2 / ε) (3 / ε)) (hT : crossingHorizon ε next ≤ T)
    (hρ : ContinuousOn ρ (Icc τm T))
    (hcomp : ∀ τ ∈ Icc (Real.sqrt 2 / ε) T, s ε τ / 2 ≤ ρ τ ∧ ρ τ ≤ 3 / 2 * s ε τ) :
    (∃ τ ∈ Ioo τm (crossingHorizon ε next), ρ τ = next) ∧
      ∀ τ ∈ Icc τm T, ρ τ = next → 1 / (4 * next) ≤ x ε τ ∧ x ε τ ≤ 3 / (2 * next) := by
  apply exists_crossing_and_x_bounds hε hn hsmall hτm hT hρ
  intro τ hτ
  have hstart : 0 ≤ τm := (by positivity : 0 ≤ 2 / ε).trans hτm.1
  have hsqrt : Real.sqrt (2 : ℝ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hτ' : τ ∈ Icc (Real.sqrt 2 / ε) T :=
    ⟨(div_le_div_of_nonneg_right hsqrt hε.le).trans (hτm.1.trans hτ.1), hτ.2⟩
  have h1m : 1 ≤ x ε τm := by
    apply le_trans _ (x_bounds_of_turning_time hε hτm).1
    rw [le_div_iff₀ hε]
    linarith
  have h1 : 1 ≤ x ε τ := h1m.trans (by
    unfold x
    gcongr
    exact hτ.1)
  have hx : 0 < x ε τ := zero_lt_one.trans_le h1
  obtain ⟨hl, hu⟩ := hcomp τ hτ'
  constructor
  · apply le_trans _ hl
    have h := div_le_div_of_nonneg_right (inv_two_mul_x_le_s h1) (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1
    field_simp
    norm_num
  · apply hu.trans
    have h := mul_le_mul_of_nonneg_left (s_le_inv_x hx) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    convert h using 1
    field_simp

end
end TorusEuler.AmplificationCrossing
