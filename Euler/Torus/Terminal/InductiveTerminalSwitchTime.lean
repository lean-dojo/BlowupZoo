/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveTerminalSwitchTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalVelocityBounds
public import Euler.Torus.Induction.LaterStageAssembly
public import Euler.Torus.Terminal.SwitchTime

/-!
# The switch of each later wave: its time derivatives and the size of the seed while it acts

Each wave after the first is switched on by a smooth `χ̃(t)` that rises from `0` to `1` on
`[t₀, t₀ + 1/r]`. `TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_switchTimeJetBudget`: on a
schedule with a large first frequency and a strength constant at least `2`, `r ≤ μ`, the size of the
seed is at most `e³ λ₊⁻⁴` on this interval, and `|χ̃⁽q⁾| ≤ C q * μ^q` at all times. Here `μ` is the
frequency of the parent and `λ₊` the frequency after the new one.
`Euler.Torus.Terminal.ScheduledProfileBounds` and `Euler.Torus.Terminal.AuxiliaryTerminalSmoothness`
use it.

## Motivation

Each wave after the first is switched on by a smooth function `χ̃(t)` that rises from `0` to
`1` on the interval `[t₀, t₀ + 1/r]` after the activation time `t₀`, where `r` is the rate of
the comparison. The time estimates of Section 2 of the auxiliary note use three facts about
it: `|χ̃⁽ˡ⁾| ≤ C_l rˡ` with `r` at most the frequency `μ` of the parent; the switching term
`R_χ̃ = χ̃'(A₁ + C[A₁])` vanishes, with its time derivatives, outside that interval; and on the
interval the size `γ` of the seed is at most a constant times the next frequency to the power
`-4`, by (6.8) and (1.14) of the paper. Do they hold for the wave that the induction selects at
every step, with constants fixed before the schedule? This module proves them. They are used in
the bounds for the leading wave and for the residual in the proof of the auxiliary theorem on
terminal smoothness.

## The idea

The switch is a fixed transition profile evaluated at `r (t - t₀)`. Its derivative of order
`l` is `rˡ` times the derivative of the profile, so it is at most `C_l rˡ`, and for `l ≥ 1` it
vanishes outside `[t₀, t₀ + 1/r]`. The rate is bounded by the frequency of the parent for a
large first frequency. While the switch acts, the wave is at the start of its growth: the
comparison with the reference wave bounds its size relative to its peak by `exp(3 - L)` with
`L = 4 log` of the next frequency, which is `e³` times the next frequency to the power `-4`.
For `l ≥ 1` the product `|χ̃⁽ˡ⁾| γ` is then small at every time, because one of the two factors
is small on the interval and the other vanishes off it.

## Main results

* **family** `InductiveEulerTip.SelectedLaterInput.exists_switchTimeJetBudget`: for every
  strength constant at least `2` there are constants `C q ≥ 0` and `N > 1` such that for every
  selected later wave on a schedule with first frequency at least `N` and that strength
  constant: `r ≤ μ`; `γ(t) ≤ e³ λ₊⁻⁴` on `[t₀, t₀ + 1/r]`, with `λ₊` the frequency after the new
  one; `|χ̃⁽q⁾(t)| ≤ C q * μ^q` for all `q` and `t`; and `|χ̃⁽q⁾(t)| γ(t) ≤ C q * e³ * μ^q * λ₊⁻⁴`
  for all `q ≥ 1` and `t`.
* **family** `InductiveEulerTip.SelectedLaterInput.activationSwitch_eq_zero_outside`: for every
  selected later wave, the sum of the two switching terms of its expansion vanishes at every
  time of the slab outside `[t₀, t₀ + 1/r]`, at every label and phase.

## Relations

The bounds for the derivatives of the switch are
`TorusEuler.exists_waveSwitch_iteratedDeriv_bound` and
`TorusEuler.iteratedDeriv_waveSwitch_zero_of_not_mem` (`Euler.Torus.Terminal.SwitchTime`). The
bound for the rate and the size of the seed during the switch come from
`TorusEuler.exists_inductiveEulerTip_switch_time_data` (`Euler.Torus.Induction.WaveSwitchBound`)
and `TorusEuler.frequencySchedule_switchGain`. The first theorem is used in
`ScheduledEulerConstruction.exists_scheduledProfileBounds` (the derivatives of the switch) and
in `TorusEuler.auxiliaryTerminalSmoothness` (the size of the seed), the second in
`Euler.Torus.Terminal.ScheduledGraphReadout`.

## What stays open

Nothing of interest is assumed: the statements hold for every selected later wave on a
schedule with a large first frequency. The constants `C q` are not computed. The first wave has
no switch of this kind and is not covered.
-/

@[expose] public section

open Set

namespace TorusEuler.InductiveEulerTip.SelectedLaterInput

/-- Both selected activation sources vanish outside the time switch, at
every label and phase on the physical slab. For the selected later wave `d` at a tip, with
activation time `t₀` and rate `r`, the sum of the two switching terms of its expansion, which is
the derivative of the switch times the leading wave and its divergence correction, is zero at
every time of the slab of the new stage that is not in `[t₀, t₀ + 1 / r]`. So the part of the
residual that comes from the switch needs a bound only on that interval, where the seed is
small. The proof uses that the derivative of the switch vanishes outside the interval. -/
theorem activationSwitch_eq_zero_outside
    {P : InductiveEulerParameters} {n : ℕ} {tip : InductiveEulerTip P n}
    {Cenv : ℝ} {a : ℕ} (d : tip.SelectedLaterInput Cenv a)
    {t : ℝ} (ht : t ∈ Icc 0 (P.slab (n + 2) tip.nextActivation))
    (hOutside : t ∉ Icc tip.nextActivation (tip.nextActivation + 1 / d.window.physical.rate))
    (x : Vec3) (s : ℝ) :
    (d.approximation.leading.leadingSwitch + d.approximation.leading.completionSwitch).val.val.val
      (t, x, s) = 0 := by
  have hDeriv : deriv (waveSwitch tip.nextActivation d.window.physical.rate) t = 0 := by
    rw [← iteratedDeriv_one]
    exact iteratedDeriv_waveSwitch_zero_of_not_mem Nat.one_pos d.window.physical.rate_pos hOutside
  have h := d.approximation.activationSwitch_slice_eq d.seed d.regularity d.parent.deformationOn.flow
    d.parent.smooth_velocity (fun u _ => tip.parent.periodic_velocity u)
    (fun u hu => tip.parent.odd_velocity u (d.parent.subset hu)) d.seed_even rfl ht x s
  rw [hDeriv, zero_smul] at h
  exact h

/-- On the same prescribed later wave, the rate is bounded by the old
frequency and every positive-order switch derivative retains the early
growth gain `next^(-4)`. The threshold is independent of the derivative
order and the constants depend only on that order. Precisely: for `Cstrength ≥ 2` there are
constants `C q ≥ 0` and a number `N > 1` such that for every selected later wave `d` on a
schedule with `N ≤ P.frequency 0` and strength constant `Cstrength`, with `t₀` its activation
time, `r` its rate, `μ` the frequency of the parent and `next` the frequency after the new one,
four things hold. The rate satisfies `r ≤ μ`. The size of the seed `d.centerWeight t` is at most
`Real.exp 3 * next ^ (-4)` on `[t₀, t₀ + 1 / r]`. The derivative of order `q` of the switch is
at most `C q * μ ^ q` in absolute value, for all `q` and all times. And for `q ≥ 1` its product
with the size of the seed is at most `C q * Real.exp 3 * μ ^ q * next ^ (-4)` at all times.
These are the facts about the switch that the time estimates of the leading wave and of the
residual use. The proof combines the scaling of the derivatives of the switch with the bounds
for the rate and for the early size of the wave from the amplification step. -/
theorem exists_switchTimeJetBudget (Cstrength : ℝ) (hCstrength : 2 ≤ Cstrength) :
    ∃ (C : ℕ → ℝ) (N : ℝ), (∀ q, 0 ≤ C q) ∧ 1 < N ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {tip : InductiveEulerTip P n}
        {Cenv : ℝ} {a : ℕ} (d : tip.SelectedLaterInput Cenv a),
        N ≤ P.frequency 0 → P.strengthConstant = Cstrength →
        let t₀ := tip.nextActivation
        let r := d.window.physical.rate
        let μ := P.frequency (n + 1)
        let next := P.frequency (n + 3)
        r ≤ μ ∧
          (∀ t ∈ Icc t₀ (t₀ + 1 / r), d.centerWeight t ≤ Real.exp 3 * next ^ (-4 : ℝ)) ∧
          (∀ q t, |iteratedDeriv q (waveSwitch t₀ r) t| ≤ C q * μ ^ q) ∧
          (∀ {q}, 0 < q → ∀ t,
            |iteratedDeriv q (waveSwitch t₀ r) t| * d.centerWeight t ≤
              (C q * Real.exp 3) * μ ^ q * next ^ (-4 : ℝ)) := by
  -- the constants for the derivatives of the switch, and the floor for the first frequency
  obtain ⟨C, hC, hSwitch⟩ := exists_waveSwitch_iteratedDeriv_bound
  obtain ⟨N, hN, hData⟩ := exists_inductiveEulerTip_switch_time_data Cstrength 1 hCstrength zero_le_one
  refine ⟨C, N, hC, hN, ?_⟩
  intro P n tip Cenv a d hBase hStrength t₀ r μ next
  -- the bounds for the rate and for the early size of the wave, from the amplification step
  obtain ⟨hNext, hRate, hEarly⟩ := hData tip hBase hStrength d.window d.selection
  have hr : 0 < r := d.window.physical.rate_pos
  have hExp : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hμ : r ≤ μ := (le_mul_of_one_le_right hr.le hExp).trans (by
    simpa only [one_mul] using hRate)
  have hInv : (next ^ (4 : ℕ))⁻¹ = next ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hNext.le, Real.rpow_ofNat]
  -- the size of the seed while the switch acts: `exp (3 - 4 log next) = e³ next⁻⁴`
  have hGamma (t : ℝ) (ht : t ∈ Icc t₀ (t₀ + 1 / r)) :
      d.centerWeight t ≤ Real.exp 3 * next ^ (-4 : ℝ) := by
    have h : |d.centerWeight t| ≤ Real.exp (3 - 4 * Real.log next) := hEarly t ht
    rw [frequencySchedule_switchGain hNext, hInv] at h
    exact (le_abs_self _).trans h
  -- the derivatives of the switch: `C q * r ^ q ≤ C q * μ ^ q`
  have hDerivative (q : ℕ) (t : ℝ) :
      |iteratedDeriv q (waveSwitch t₀ r) t| ≤ C q * μ ^ q :=
    (hSwitch q t₀ r t hr).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hμ q) (hC q))
  refine ⟨hμ, hGamma, hDerivative, fun {q} hq t => ?_⟩
  have hμ₀ : 0 ≤ μ := hr.le.trans hμ
  have hGammaBound : 0 ≤ Real.exp 3 * next ^ (-4 : ℝ) :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hNext.le _)
  have hGammaNonneg : 0 ≤ d.centerWeight t :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans d.child_frequency_ge_one) _) (norm_nonneg _)
  -- the product: on the interval both bounds hold, and off it the derivative vanishes
  by_cases ht : t ∈ Icc t₀ (t₀ + 1 / r)
  · calc
      _ ≤ (C q * μ ^ q) * (Real.exp 3 * next ^ (-4 : ℝ)) :=
        mul_le_mul (hDerivative q t) (hGamma t ht) hGammaNonneg (mul_nonneg (hC q) (pow_nonneg hμ₀ _))
      _ = _ := by ring
  · rw [iteratedDeriv_waveSwitch_zero_of_not_mem hq hr ht, abs_zero, zero_mul]
    calc
      0 ≤ (C q * μ ^ q) * (Real.exp 3 * next ^ (-4 : ℝ)) :=
        mul_nonneg (mul_nonneg (hC q) (pow_nonneg hμ₀ _)) hGammaBound
      _ = _ := by ring

end TorusEuler.InductiveEulerTip.SelectedLaterInput
