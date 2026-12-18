/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Profiles.Heat.ViscousPropagator
import NavierStokes.Waves.Primary.Bounds.PulseBounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import FloatLib.Tactic.Interval
import Questions.NavierStokes

/-!
# The reference pulse equation in closed form, with certified gains at `u = 1`

## Motivation

Question `perturbation` (Hou's first question; thought experiment `perturb`): what does a small
change do to the mechanism of the blowup? Each pulse of Section 7 of the paper grows by the
shear of the vortex and is damped by viscosity. This module asks, for the pulse equation
without its error terms: by how much does a pulse grow from its seed to the middle of its slot,
and by how much does that change when the growth term is wrong by a factor `1 + μ`? The answers
are exact formulas for a reduced model. They are not statements about the flow of Theorem 1.1
or about a perturbation of it.

## The idea

Without the error terms of its amplitude equation, the growing mode of the first harmonic has
the net rate `λ(v) - d_ref(v) = λ₀ / √(1 + s²) - λ₀ (1 + s²) / (1 + u²)^(3/2)` of (7.10) and
(7.11) along the schedule `s(v) = u/2 + u v / L` of (7.2) on the slot `0 ≤ v ≤ L`, and the
envelope `P` of (7.12) solves `P' = (λ - d_ref) P` with `P (L/2) = 1`. The rate is an explicit
function of `s`, and `s` is affine in the slot time, so the equation can be integrated in closed
form: `P v = exp (-(λ₀ L) gain u (v / L))`, where the gain exponent
`gain u ρ = (G u u - G u (u/2 + u ρ)) / u`, `G u s = arsinh s - (s + s³/3) / (1 + u²)^(3/2)`,
depends on the schedule magnitude `u` and on the slot position `ρ = v / L` only. So in this
reduced model, for `u ≠ 0` and `L ≠ 0`, a seed at slot position `ρ` reaches the midpoint of the
slot multiplied by `exp (λ₀ L gain u ρ)`, exactly. For `λ₀ > 0` and `L > 0` the envelope is
largest on the slot at the midpoint (`PrimaryPulseBounds.referenceP_le_one`). The closed form
holds for every real `λ₀`, also a negative one, and says nothing about a maximum. The gain is
`shearGain u ρ - dampingLoss u ρ`. If the growth term of the rate is multiplied by `1 + μ` and
the schedule and the damping term are kept, the value at the midpoint, for a given seed at slot
position `ρ`, is multiplied by `exp (μ λ₀ L shearGain u ρ)`, and its square by the square of
that factor. The averaged stress of a pulse is not computed here. For the one example value
`u = 1` the gain from the start of the slot and the shear gain at the slot positions
`1/6 ≤ ρ ≤ 3/10` are enclosed between rational numbers.

## Main results

The names are in the namespace `NavierStokes.ReducedPulse`. The closed forms are for `u ≠ 0`,
`ell ≠ 0` and all real `lam`, `a`, `b`, `μ`, `v`, unless said otherwise.

* **definition** `NavierStokes.ReducedPulse.primitive`, `NavierStokes.ReducedPulse.gain`,
  `NavierStokes.ReducedPulse.shearGain`, `NavierStokes.ReducedPulse.dampingLoss`: the primitive
  `G` and the three exponents at slot position `ρ`, with
  `s = PulseGrowth.slotMagnitude u 1 ρ = u/2 + u ρ`.
* **definition** `NavierStokes.ReducedPulse.rate`:
  `rate a b u ell v = a / √(1 + s²) - b (1 + s²) / (1 + u²)^(3/2)` with
  `s = PulseGrowth.slotMagnitude u ell v`, the rate with separate coefficients for the shear
  growth and for the damping. `rate lam lam u ell` is the reference rate
  (`NavierStokes.ReducedPulse.rate_self`).
* **definition** `NavierStokes.ReducedPulse.amplitudeRatio`:
  `amplitudeRatio μ lam ell u ρ = exp (μ lam ell shearGain u ρ)`.
* **general lemma** `NavierStokes.ReducedPulse.envelope_eq_exp`: the envelope of `rate a b u ell`
  centered at `ell / 2` is `exp (-(ell (a shearGain u (v / ell) - b dampingLoss u (v / ell))))`.
* **general lemma** `NavierStokes.ReducedPulse.referenceP_eq_exp`:
  `referenceP lam u ell v = exp (-(lam ell) gain u (v / ell))`.
* **general lemma** `NavierStokes.ReducedPulse.referenceP_mid`: `P (ell / 2) = 1` (all `lam`, `u`,
  `ell`).
* **general lemma** `NavierStokes.ReducedPulse.eq_mul_envelope`,
  `NavierStokes.ReducedPulse.peak_eq_seed_mul`, `NavierStokes.ReducedPulse.sheared_peak_eq`: for
  every continuous rate `r`, every solution `z` of the scalar equation `z' = r z` on the real
  line is its midpoint value times the envelope of `r`. So every solution of the equation with
  the rate `rate a b u ell` satisfies
  `z (ell / 2) = z v exp (ell (a shearGain u (v / ell) - b dampingLoss u (v / ell)))`, whatever
  the seed `z v`. With the shear coefficient `(1 + μ) lam` and the damping coefficient `lam`
  the right side is `z v exp (lam ell gain u (v / ell)) amplitudeRatio μ lam ell u (v / ell)`.
* **general lemma** `NavierStokes.ReducedPulse.sq_amplitudeRatio_sub_one_le_iff` (all `u`, `ell`,
  `ρ`): the square of that ratio is at most `1 + m` iff `μ lam ell shearGain u ρ ≤ log (1 + m) / 2`
  (for `m > -1`).
* **general lemma** `NavierStokes.ReducedPulse.sq_amplitudeRatio_sub_one_le`,
  `NavierStokes.ReducedPulse.lt_sq_amplitudeRatio_sub_one` (all `u`, `ell`, `ρ`): for
  `μ lam ell ≥ 0` and `m > -1`, an upper bound `g` of the shear gain with
  `μ lam ell g ≤ log (1 + m) / 2` gives `amplitudeRatio ^ 2 ≤ 1 + m`, and a lower bound `g` with
  `log (1 + m) / 2 < μ lam ell g` gives `amplitudeRatio ^ 2 > 1 + m`.
* **general lemma** `NavierStokes.ReducedPulse.shearGain_antitone`: for every schedule magnitude
  `u > 0` the shear gain is nonincreasing in `ρ`.

Certified values for the one example value `u = 1` (FloatLib's `interval`):

* **one example** `NavierStokes.ReducedPulse.gain_one_zero_mem`: the gain from the start of the
  slot is in `(0.1202, 0.1203)`.
* **one example** `NavierStokes.ReducedPulse.shearGain_one_sixth_mem`,
  `NavierStokes.ReducedPulse.shearGain_one_three_tenths_mem`: the shear gains from `ρ = 1/6` and
  from `ρ = 3/10` are in `(0.2562, 0.2563)` and `(0.1487, 0.1488)`.
* **one example** `NavierStokes.ReducedPulse.shearGain_one_window`: on the window
  `1/6 ≤ ρ ≤ 3/10` of slot positions in which the time cutoff of a pulse switches on (6.16), the
  shear gain is in `(0.1487, 0.2563)`.
* **one example** `NavierStokes.ReducedPulse.sq_amplitudeRatio_one_window_le`,
  `NavierStokes.ReducedPulse.lt_sq_amplitudeRatio_one_window`: for `u = 1`, `μ lam ell ≥ 0` and
  a slot position `ρ` of the switch-on window, `amplitudeRatio μ lam ell 1 ρ ^ 2 ≤ 1 + m` if
  `m ≥ 0` and `0.2563 μ lam ell ≤ log (1 + m) / 2`, and
  `amplitudeRatio μ lam ell 1 ρ ^ 2 > 1 + m` if `m > -1` and
  `log (1 + m) / 2 < 0.1487 μ lam ell`. By `sheared_peak_eq`, for `ell ≠ 0` this compares the
  squares of the midpoint values of two solutions with the same seed at slot time `ρ ell`, one
  with the factor `1 + μ` on the growth term and one of the reference equation. The strict
  comparison needs a nonzero seed.

## Relations

* `NavierStokes.ReducedPulse.referenceP_eq_exp` is the case `a = b = lam` of
  `NavierStokes.ReducedPulse.envelope_eq_exp`, by `NavierStokes.ReducedPulse.rate_self`.
* `NavierStokes.ReducedPulse.peak_eq_seed_mul` follows from
  `NavierStokes.ReducedPulse.eq_mul_envelope` and `envelope_eq_exp`, and
  `NavierStokes.ReducedPulse.sheared_peak_eq` is its case `a = (1 + μ) lam`, `b = lam`.
* `NavierStokes.ReducedPulse.sq_amplitudeRatio_sub_one_le` and
  `NavierStokes.ReducedPulse.lt_sq_amplitudeRatio_sub_one` are corollaries of
  `NavierStokes.ReducedPulse.sq_amplitudeRatio_sub_one_le_iff`. The statements on the window at
  `u = 1` are their corollaries with the enclosure
  `NavierStokes.ReducedPulse.shearGain_one_window`, which follows from the two certified values
  and `NavierStokes.ReducedPulse.shearGain_antitone`.
* The envelope is `NavierStokes.PrimaryPulseBounds.referenceP`, the envelope of
  `NavierStokes.GaussianEnvelope.referenceRate`. `NavierStokes.PulseSeed` bounds the same
  envelope by Gaussians in the band index; the closed form here is exact.
* `NavierStokes.Amplification.family_amplification` and
  `NavierStokes.Precision.Lower.one_le_pulseEnvelope` use
  `NavierStokes.ReducedPulse.referenceP_mid`.

## What stays open

* The reference equation is the pulse equation without its error terms: the entries of the
  error matrix, which the construction bounds by `C / S`, and the difference between the damping
  and the reference damping, which it bounds by `D / S`. It computes neither. At bands with the
  cone condition `2 coneConstant lamMin C ≤ S` the radial component of the pulse of the
  construction lies between `exp (-(D + 2 C) K) / 2` and `3 exp ((D + 2 C) K) / 2` times `P`,
  where `K` is a constant such that the slot is at most `K S` long
  (`PrimaryODE.primary_bounds`; `K = 2 r₀ T_g` for the construction); for the selected
  construction the condition holds from a band on that is not computed. Nothing sharper is used.
* It is the equation of the first harmonic. The damping of harmonic `m` is `m² d` (7.17).
* `u = 1` is an example value. The schedule magnitude of the construction exists by choice; the
  library knows `0 < u ≤ M` and no value, and whether `u = 1` is admissible is not known: the
  paper asks that `u / √(1 + u²)` exceed a supremum that depends on the profile (the paragraph
  before (7.2)). The eigenvalue `lam` and the slot length `ell` of a label are bounded there by
  constants that are not computed; `SlotScale.selected_lam_mul_length_ge` proves `lam ell ≥ 10¹²⁶`.
* The rate with the coefficient `(1 + μ) lam` in the first term and `lam` in the second is the
  reference rate with its growth term multiplied by `1 + μ`, with `μ` constant along the slot.
  The schedule `s(v)` and the damping term are kept. It is not derived from a flow: in the paper
  the radial wave number of the phase is `x₀ - v (p F_R + p_z G_R)` (7.4), so the slope of the
  schedule is fixed by the shear (Lemma 7.1, (7.9), and Step 1 of its proof), and a mean flow
  with another shear changes the schedule, the growth term and the damping term together. No
  statement here relates `μ` to a perturbation of the flow.
* The averaged stress (7.27) is an integral over the slot of a quadratic expression in the
  pulse. It is not computed here, and a wrong growth rate does not multiply it by
  `amplitudeRatio ^ 2`, because the factor `amplitudeRatio μ lam ell u (v / ell)` of
  `sheared_peak_eq` depends on the slot time `v`; the difference is of relative order
  `1 / (lam ell)` in an example computed outside Lean
  (`u = 1`, `μ lam ell = 1`). The statements with `amplitudeRatio ^ 2` are about the square of
  the value at the midpoint of the slot. For `μ lam ≠ 0` a nonzero solution does not have its
  maximum at the midpoint.
* Slot position `0` is the start of the uncut solution of Lemma 7.4. The wave of the
  construction is that solution times a time cutoff which vanishes for `v ≤ ell / 6` and equals
  one from `v = 3 ell / 10` to the midpoint (6.16). The closed window `1/6 ≤ ρ ≤ 3/10` covers
  the rise of the cutoff; at its left endpoint the cutoff is still zero. The statements for the
  window are statements about the reduced equation at every position of that closed window.
* Nothing here is about the flow of Theorem 1.1, about its force, or about a perturbation of
  either.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The schedule (7.2), the reference rates (7.10) and (7.11), the envelope (7.12), and the net
  rate in Step 1 of the proof of Proposition 7.2. The phase normal
  (7.4) and its reference value (7.9) in Lemma 7.1; the harmonics (7.17); Lemma 7.4 for the
  pulse; the averaged products (7.27); the time cutoff (6.16).
-/

noncomputable section

open Set
open NavierStokes.PrimaryPulseBounds (referenceP)

namespace NavierStokes.ReducedPulse

/-! ## The gain exponents -/

/-- The function `G u s = arsinh s - (s + s³/3) / (1 + u²)^(3/2)` of the schedule magnitude `s`.
It is a primitive in `s` of the reference rate with eigenvalue one,
`1 / √(1 + s²) - (1 + s²) / (1 + u²)^(3/2)`. -/
def primitive (u s : ℝ) : ℝ :=
  Real.arsinh s - (s + s ^ 3 / 3) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))

/-- The shear part of the gain exponent at slot position `ρ`: `(arsinh u - arsinh s) / u` with
`s = u/2 + u ρ`. It is the part that multiplies the growth rate. -/
def shearGain (u ρ : ℝ) : ℝ :=
  (Real.arsinh u - Real.arsinh (PulseGrowth.slotMagnitude u 1 ρ)) / u

/-- The damping part of the gain exponent at slot position `ρ`:
`((u + u³/3) - (s + s³/3)) / (1 + u²)^(3/2) / u` with `s = u/2 + u ρ`. -/
def dampingLoss (u ρ : ℝ) : ℝ :=
  ((u + u ^ 3 / 3) -
      (PulseGrowth.slotMagnitude u 1 ρ + PulseGrowth.slotMagnitude u 1 ρ ^ 3 / 3)) /
    ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) / u

/-- The gain exponent at slot position `ρ`: `(G u u - G u s) / u` with `s = u/2 + u ρ` and
`G = primitive`. The reference envelope is `exp (-(lam ell) gain u (v / ell))`
(`referenceP_eq_exp`). -/
def gain (u ρ : ℝ) : ℝ :=
  (primitive u u - primitive u (PulseGrowth.slotMagnitude u 1 ρ)) / u

/-- The gain is the shear gain minus the damping loss, for all `u` and `ρ`. -/
theorem gain_eq (u ρ : ℝ) : gain u ρ = shearGain u ρ - dampingLoss u ρ := by
  unfold gain shearGain dampingLoss primitive
  ring

/-- At slot position `1/2` the schedule magnitude is `u`. -/
private theorem slotMagnitude_half (u : ℝ) : PulseGrowth.slotMagnitude u 1 (1 / 2) = u := by
  unfold PulseGrowth.slotMagnitude
  ring

/-- The shear gain vanishes at the peak `ρ = 1/2`, for every `u`. -/
theorem shearGain_half (u : ℝ) : shearGain u (1 / 2) = 0 := by
  unfold shearGain
  rw [slotMagnitude_half, sub_self, zero_div]

/-- The damping loss vanishes at the peak `ρ = 1/2`, for every `u`. -/
theorem dampingLoss_half (u : ℝ) : dampingLoss u (1 / 2) = 0 := by
  unfold dampingLoss
  rw [slotMagnitude_half, sub_self, zero_div, zero_div]

/-! ## The closed form of the envelope -/

/-- The net rate of the reference model with separate coefficients: `a` for the shear growth
`a / √(1 + s²)` and `b` for the damping `b (1 + s²) / (1 + u²)^(3/2)`, along the schedule
`s = PulseGrowth.slotMagnitude u ell v = u/2 + u v / ell`. -/
def rate (a b u ell v : ℝ) : ℝ :=
  a / Real.sqrt (1 + PulseGrowth.slotMagnitude u ell v ^ 2) -
    b * (1 + PulseGrowth.slotMagnitude u ell v ^ 2) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))

/-- With equal coefficients the rate is the reference rate of the library, for all `lam`, `u`,
`ell`.

Why it matters: the statements for `rate a b u ell` contain the reference equation as the case
`a = b`.
Proof idea: the two definitions agree term by term. -/
theorem rate_self (lam u ell : ℝ) :
    rate lam lam u ell = GaussianEnvelope.referenceRate lam u ell := by
  rfl

/-- The schedule magnitude is affine in slot time, with slope `u / ell`. -/
private theorem hasDerivAt_slotMagnitude (u ell x : ℝ) :
    HasDerivAt (PulseGrowth.slotMagnitude u ell) (u / ell) x := by
  change HasDerivAt (fun y : ℝ ↦ u / 2 + u * y / ell) (u / ell) x
  convert! (((hasDerivAt_id x).const_mul u).div_const ell).const_add (u / 2) using 1
  simp

/-- The rate is continuous in slot time. -/
private theorem rate_continuous (a b u ell : ℝ) : Continuous (rate a b u ell) := by
  have hs : Continuous (PulseGrowth.slotMagnitude u ell) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_slotMagnitude u ell x).continuousAt
  have hq : Continuous fun v ↦ 1 + PulseGrowth.slotMagnitude u ell v ^ 2 :=
    continuous_const.add (hs.pow 2)
  change Continuous fun v ↦ a / Real.sqrt (1 + PulseGrowth.slotMagnitude u ell v ^ 2) -
    b * (1 + PulseGrowth.slotMagnitude u ell v ^ 2) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))
  exact (continuous_const.div hq.sqrt fun v ↦ (PulseGrowth.radius_pos _).ne').sub
    ((continuous_const.mul hq).div_const _)

/-- The schedule magnitude depends on slot time through the slot position `v / ell` only. -/
private theorem slotMagnitude_div (u ell v : ℝ) :
    PulseGrowth.slotMagnitude u 1 (v / ell) = PulseGrowth.slotMagnitude u ell v := by
  unfold PulseGrowth.slotMagnitude
  ring

/-- The exponent of the closed form is a primitive of the rate, for `u ≠ 0` and `ell ≠ 0`. -/
private theorem hasDerivAt_exponent (a b : ℝ) {u ell : ℝ} (hu : u ≠ 0) (hell : ell ≠ 0)
    (x : ℝ) :
    HasDerivAt (fun v ↦ -(ell * (a * shearGain u (v / ell) - b * dampingLoss u (v / ell))))
      (rate a b u ell x) x := by
  have hs := hasDerivAt_slotMagnitude u ell x
  have hcd : ell / u * (u / ell) = 1 := by
    rw [div_mul_div_comm, mul_comm u ell, div_self (mul_ne_zero hell hu)]
  have hfun : (fun v ↦ -(ell * (a * shearGain u (v / ell) - b * dampingLoss u (v / ell)))) =
      fun v ↦ ell / u * (a * Real.arsinh (PulseGrowth.slotMagnitude u ell v) -
          b * ((PulseGrowth.slotMagnitude u ell v + PulseGrowth.slotMagnitude u ell v ^ 3 / 3) /
            ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)))) -
        ell / u * (a * Real.arsinh u -
          b * ((u + u ^ 3 / 3) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)))) := by
    funext v
    simp only [shearGain, dampingLoss, slotMagnitude_div]
    ring
  rw [hfun]
  have hG := (((hs.arsinh.const_mul a).fun_sub
    (((hs.fun_add ((hs.fun_pow 3).div_const 3)).div_const
      ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))).const_mul b)).const_mul (ell / u)).sub_const
    (ell / u * (a * Real.arsinh u -
      b * ((u + u ^ 3 / 3) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)))))
  refine hG.congr_deriv ?_
  simp only [rate, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
  linear_combination (a / Real.sqrt (1 + PulseGrowth.slotMagnitude u ell x ^ 2) -
    b * (1 + PulseGrowth.slotMagnitude u ell x ^ 2) /
      ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) * hcd

/-- **The envelope of the reference model in closed form.** For `u ≠ 0`, `ell ≠ 0` and all
coefficients `a`, `b` the envelope of `rate a b u ell` centered at the midpoint `ell / 2` is
`exp (-(ell (a shearGain u (v / ell) - b dampingLoss u (v / ell))))` at every slot time `v`.

Why it matters: it is the closed form with the growth and the damping kept apart, so that one
of the two coefficients can be changed; `referenceP_eq_exp` and `sheared_peak_eq` are cases.
Proof idea: the envelope is the exponential of the integral of the rate from the midpoint. The
exponent of the closed form is a primitive of the rate, because `arsinh` is a primitive of
`1 / √(1 + s²)` and `s + s³ / 3` of `1 + s²`, and it vanishes at the midpoint. -/
theorem envelope_eq_exp (a b : ℝ) {u ell : ℝ} (hu : u ≠ 0) (hell : ell ≠ 0) (v : ℝ) :
    GaussianEnvelope.envelope (rate a b u ell) (ell / 2) v =
      Real.exp (-(ell * (a * shearGain u (v / ell) - b * dampingLoss u (v / ell)))) := by
  have hint : IntervalIntegrable (rate a b u ell) MeasureTheory.volume (ell / 2) v :=
    (rate_continuous a b u ell).intervalIntegrable _ _
  have hhalf : ell / 2 / ell = 1 / 2 := by
    rw [div_div, mul_comm, ← div_div, div_self hell]
  unfold GaussianEnvelope.envelope
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_exponent a b hu hell x) hint]
  change Real.exp (-(ell * (a * shearGain u (v / ell) - b * dampingLoss u (v / ell))) -
    -(ell * (a * shearGain u (ell / 2 / ell) - b * dampingLoss u (ell / 2 / ell)))) = _
  rw [hhalf, shearGain_half, dampingLoss_half]
  congr 1
  ring

/-- **The reference envelope in closed form.** For `u ≠ 0`, `ell ≠ 0` and every `lam` and `v`:
`referenceP lam u ell v = exp (-(lam ell) gain u (v / ell))`.

Why it matters: the amplification of a pulse of the reference equation from a seed to the
middle of the slot is `exp (lam ell gain u ρ)` exactly, with an exponent that depends on the
schedule magnitude and the slot position only. It is a statement about the reference equation,
not about the pulse of the construction.
Proof idea: `envelope_eq_exp` with both coefficients equal to `lam`, and `gain_eq`. -/
@[answers perturbation : lemma]
theorem referenceP_eq_exp (lam : ℝ) {u ell : ℝ} (hu : u ≠ 0) (hell : ell ≠ 0) (v : ℝ) :
    referenceP lam u ell v = Real.exp (-(lam * ell) * gain u (v / ell)) := by
  have h := envelope_eq_exp lam lam hu hell v
  rw [rate_self] at h
  change GaussianEnvelope.envelope (GaussianEnvelope.referenceRate lam u ell) (ell / 2) v = _
  rw [h, gain_eq]
  congr 1
  ring

/-- An envelope is one at its midpoint, for every rate. -/
theorem envelope_mid (r : ℝ → ℝ) (m : ℝ) : GaussianEnvelope.envelope r m m = 1 := by
  unfold GaussianEnvelope.envelope
  rw [intervalIntegral.integral_same, Real.exp_zero]

/-- The reference envelope is one at the midpoint of the slot, for all `lam`, `u`, `ell`.

Why it matters: it is the normalization of the envelope;
`NavierStokes.Amplification.family_amplification` evaluates the envelope at the midpoint with it.
Proof idea: the integral of the rate from the midpoint to itself is zero (`envelope_mid`). -/
theorem referenceP_mid (lam u ell : ℝ) : referenceP lam u ell (ell / 2) = 1 :=
  envelope_mid _ _

/-! ## A wrong growth rate -/

/-- The factor by which the value at the midpoint of the slot changes, for a given seed at slot
position `ρ`, when the growth term of the reference rate is multiplied by `1 + μ`:
`exp (μ lam ell shearGain u ρ)` (`sheared_peak_eq`). -/
def amplitudeRatio (μ lam ell u ρ : ℝ) : ℝ := Real.exp (μ * lam * ell * shearGain u ρ)

/-! ## Every solution of the reduced equation -/

/-- **A solution is its midpoint value times the envelope.** For a continuous rate `r` and every
function `z` with `z' = r z` on the real line, `z v = z m · envelope r m v` for all `m`, `v`.

Why it matters: the closed form of the envelope then describes every solution of the reduced
equation, with any seed.
Proof idea: the quotient of `z` by the envelope has derivative zero, so it is constant, and at
`m` the envelope is one. -/
theorem eq_mul_envelope {r : ℝ → ℝ} (hr : Continuous r) {z : ℝ → ℝ}
    (hz : ∀ v, HasDerivAt z (r v * z v) v) (m v : ℝ) :
    z v = z m * GaussianEnvelope.envelope r m v := by
  have hpos (x : ℝ) := GaussianEnvelope.envelope_pos r m x
  have hq (x : ℝ) : HasDerivAt (fun y ↦ z y / GaussianEnvelope.envelope r m y) 0 x := by
    refine ((hz x).fun_div (ViscousPropagator.hasDerivAt_envelope hr m x)
      (hpos x).ne').congr_deriv ?_
    ring
  have h1 : z v / GaussianEnvelope.envelope r m v = z m / GaussianEnvelope.envelope r m m :=
    is_const_of_deriv_eq_zero (fun x ↦ (hq x).differentiableAt) (fun x ↦ (hq x).deriv) v m
  rw [envelope_mid, div_one, div_eq_iff (hpos v).ne'] at h1
  exact h1

/-- **Seed and midpoint value in the reduced model.** For `u ≠ 0`, `ell ≠ 0`, all coefficients
`a`, `b` and every solution `z` of `z' = (rate a b u ell) z` on the real line: the value at the
midpoint is the value at any slot time `v` times the exponential of
`ell (a shearGain u (v / ell) - b dampingLoss u (v / ell))`. The seed `z v` is arbitrary,
because the equation is linear.

Why it matters: it is the amplification from any slot time to the midpoint with the growth and
the damping coefficient kept apart; `sheared_peak_eq` is a case.
Proof idea: `eq_mul_envelope` at the midpoint and the closed form `envelope_eq_exp`. -/
theorem peak_eq_seed_mul (a b : ℝ) {u ell : ℝ} (hu : u ≠ 0) (hell : ell ≠ 0) {z : ℝ → ℝ}
    (hz : ∀ v, HasDerivAt z (rate a b u ell v * z v) v) (v : ℝ) :
    z (ell / 2) =
      z v * Real.exp (ell * (a * shearGain u (v / ell) - b * dampingLoss u (v / ell))) := by
  have h := eq_mul_envelope (rate_continuous a b u ell) hz (ell / 2) v
  rw [envelope_eq_exp a b hu hell] at h
  rw [h, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Seed and midpoint value for a wrong growth rate.** For `u ≠ 0`, `ell ≠ 0` and every
solution `z` of the equation with the shear coefficient `(1 + μ) lam` and the damping
coefficient `lam`: the value at the midpoint is the seed `z v` times the reference factor
`exp (lam ell gain u (v / ell))` times `amplitudeRatio μ lam ell u (v / ell)`. This is an
identity at the midpoint for solutions with the same seed. The factor depends on the slot time
`v` of the seed, so the pulse as a whole is not multiplied by a constant.

Why it matters: it is the exact sensitivity of the reduced pulse to its growth rate: a relative
error `μ` of the growth term changes the value at the midpoint by the factor
`exp (μ lam ell shearGain u ρ)`. No statement relates `μ` to a perturbation of the flow.
Proof idea: `peak_eq_seed_mul` with `a = (1 + μ) lam` and `b = lam`; the exponent splits into
`lam ell gain` and `μ lam ell shearGain`. -/
@[answers perturbation : lemma]
theorem sheared_peak_eq (μ lam : ℝ) {u ell : ℝ} (hu : u ≠ 0) (hell : ell ≠ 0) {z : ℝ → ℝ}
    (hz : ∀ v, HasDerivAt z (rate ((1 + μ) * lam) lam u ell v * z v) v) (v : ℝ) :
    z (ell / 2) = z v *
      (Real.exp (lam * ell * gain u (v / ell)) * amplitudeRatio μ lam ell u (v / ell)) := by
  have he : ell * ((1 + μ) * lam * shearGain u (v / ell) - lam * dampingLoss u (v / ell)) =
      lam * ell * (shearGain u (v / ell) - dampingLoss u (v / ell)) +
        μ * lam * ell * shearGain u (v / ell) := by ring
  rw [peak_eq_seed_mul _ _ hu hell hz v, amplitudeRatio, gain_eq, ← Real.exp_add, he]

/-! ## The square of the midpoint ratio -/

/-- The square of the amplitude ratio is `exp (2 μ lam ell shearGain u ρ)`. -/
private theorem sq_amplitudeRatio (μ lam ell u ρ : ℝ) :
    amplitudeRatio μ lam ell u ρ ^ 2 = Real.exp (2 * (μ * lam * ell * shearGain u ρ)) := by
  rw [amplitudeRatio, ← Real.exp_natCast_mul]
  norm_num

/-- **The squared midpoint ratio, from above.** For `m > -1`,
`amplitudeRatio μ lam ell u ρ ^ 2 - 1 ≤ m` iff `μ lam ell shearGain u ρ ≤ log (1 + m) / 2`. All
`μ`, `lam`, `ell`, `u`, `ρ`. This is about the value at the midpoint. A wrong growth rate does
not multiply the whole pulse by a constant (the factor `amplitudeRatio μ lam ell u (v / ell)` of
`sheared_peak_eq` depends on the slot time `v`), so it is not a statement about the averaged
stress (7.27).

Why it matters: it turns a tolerance `m` for the square of the midpoint value into a condition
on `μ lam ell` and the shear gain.
Proof idea: the square of the ratio is `exp (2 μ lam ell shearGain u ρ)`; take logarithms. -/
theorem sq_amplitudeRatio_sub_one_le_iff (μ lam ell u ρ : ℝ) {m : ℝ} (hm : -1 < m) :
    amplitudeRatio μ lam ell u ρ ^ 2 - 1 ≤ m ↔
      μ * lam * ell * shearGain u ρ ≤ Real.log (1 + m) / 2 := by
  have h1 : (0 : ℝ) < 1 + m := by linarith
  rw [sq_amplitudeRatio, sub_le_iff_le_add', ← Real.le_log_iff_exp_le h1]
  constructor <;> intro h <;> linarith

/-- **The squared midpoint ratio from an upper bound of the shear gain.** If `μ lam ell ≥ 0`,
`shearGain u ρ ≤ g` and `μ lam ell g ≤ log (1 + m) / 2` with `m > -1`, then
`amplitudeRatio μ lam ell u ρ ^ 2 - 1 ≤ m`. All `u`, `ρ`.

Why it matters: an enclosure of the shear gain, as the certified one at `u = 1`, then gives a
bound for the squared ratio.
Proof idea: `sq_amplitudeRatio_sub_one_le_iff` and monotonicity in the shear gain, since
`μ lam ell ≥ 0`. -/
theorem sq_amplitudeRatio_sub_one_le {μ lam ell u ρ g m : ℝ} (hμ : 0 ≤ μ * lam * ell)
    (hm : -1 < m) (hg : shearGain u ρ ≤ g)
    (h : μ * lam * ell * g ≤ Real.log (1 + m) / 2) :
    amplitudeRatio μ lam ell u ρ ^ 2 - 1 ≤ m :=
  (sq_amplitudeRatio_sub_one_le_iff μ lam ell u ρ hm).mpr
    ((mul_le_mul_of_nonneg_left hg hμ).trans h)

/-- **The squared midpoint ratio from a lower bound of the shear gain.** If `μ lam ell ≥ 0`,
`g ≤ shearGain u ρ` and `log (1 + m) / 2 < μ lam ell g` with `m > -1`, then
`m < amplitudeRatio μ lam ell u ρ ^ 2 - 1`. All `u`, `ρ`.

Why it matters: it is the companion of `sq_amplitudeRatio_sub_one_le`: a lower bound of the
shear gain shows that the squared ratio exceeds a tolerance.
Proof idea: the negation of `sq_amplitudeRatio_sub_one_le_iff` and monotonicity in the shear
gain. -/
theorem lt_sq_amplitudeRatio_sub_one {μ lam ell u ρ g m : ℝ} (hμ : 0 ≤ μ * lam * ell)
    (hm : -1 < m) (hg : g ≤ shearGain u ρ)
    (h : Real.log (1 + m) / 2 < μ * lam * ell * g) :
    m < amplitudeRatio μ lam ell u ρ ^ 2 - 1 := by
  rw [← not_le, sq_amplitudeRatio_sub_one_le_iff μ lam ell u ρ hm, not_le]
  exact h.trans_le (mul_le_mul_of_nonneg_left hg hμ)

/-! ## Monotonicity of the shear gain -/

/-- For `u > 0` the shear gain is nonincreasing in the slot position: a wrong growth rate that
acts from a later slot position changes the value at the midpoint less.

Why it matters: two values of the shear gain enclose it on the whole window between them
(`shearGain_one_window`).
Proof idea: the schedule magnitude `u/2 + u ρ` increases with `ρ`, and `arsinh` is
increasing. -/
theorem shearGain_antitone {u : ℝ} (hu : 0 < u) : Antitone (shearGain u) := by
  intro ρ₁ ρ₂ h12
  have hs : PulseGrowth.slotMagnitude u 1 ρ₁ ≤ PulseGrowth.slotMagnitude u 1 ρ₂ := by
    unfold PulseGrowth.slotMagnitude
    nlinarith [mul_le_mul_of_nonneg_left h12 hu.le]
  unfold shearGain
  exact div_le_div_of_nonneg_right (by linarith [Real.arsinh_le_arsinh.mpr hs]) hu.le

/-! ## Certified values at `u = 1` -/

/-- One example value, `u = 1`: the gain from the start of the slot to the midpoint is between
`0.1202` and `0.1203`. Slot position `0` is the start of the uncut solution of Lemma 7.4; the
time cutoff of the wave vanishes there.

Why it matters: it gives a number for the amplification in one example: for `u = 1` a seed at
the start of the slot reaches the midpoint multiplied by `exp (lam ell gain 1 0)`, with
`0.1202 < gain 1 0 < 0.1203`. Whether `u = 1` is admissible in the construction is not known.
Proof idea: the gain at `u = 1`, `ρ = 0` is an explicit expression in `arsinh` and square roots;
interval arithmetic encloses it. -/
@[answers perturbation : example]
theorem gain_one_zero_mem : gain 1 0 ∈ Ioo (1202 / 10000 : ℝ) (1203 / 10000) := by
  simp only [gain, primitive, PulseGrowth.slotMagnitude, Real.arsinh]
  constructor <;> interval

/-- One example value, `u = 1`: the shear gain from slot position `1/6` is between `0.2562`
and `0.2563`.

Why it matters: `ρ = 1/6` is the left end of the window in which the time cutoff of a pulse
switches on; this is the largest shear gain of that window.
Proof idea: interval arithmetic for the explicit expression. -/
theorem shearGain_one_sixth_mem :
    shearGain 1 (1 / 6) ∈ Ioo (2562 / 10000 : ℝ) (2563 / 10000) := by
  simp only [shearGain, PulseGrowth.slotMagnitude, Real.arsinh]
  constructor <;> interval

/-- One example value, `u = 1`: the shear gain from slot position `3/10` is between `0.1487`
and `0.1488`.

Why it matters: `ρ = 3/10` is the right end of the window in which the time cutoff of a pulse
switches on; this is the smallest shear gain of that window.
Proof idea: interval arithmetic for the explicit expression. -/
theorem shearGain_one_three_tenths_mem :
    shearGain 1 (3 / 10) ∈ Ioo (1487 / 10000 : ℝ) (1488 / 10000) := by
  simp only [shearGain, PulseGrowth.slotMagnitude, Real.arsinh]
  constructor <;> interval

/-- One example value, `u = 1`: on the window `1/6 ≤ ρ ≤ 3/10` of slot positions in which the
time cutoff of a pulse switches on, the shear gain is between `0.1487` and `0.2563`.

Why it matters: it encloses the shear gain at every position at which the wave of the
construction is switched on, for the example `u = 1`.
Proof idea: the shear gain is nonincreasing in `ρ` (`shearGain_antitone`), so its values at the
two ends of the window enclose it. -/
theorem shearGain_one_window {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 6 : ℝ) (3 / 10)) :
    shearGain 1 ρ ∈ Ioo (1487 / 10000 : ℝ) (2563 / 10000) :=
  ⟨shearGain_one_three_tenths_mem.1.trans_le (shearGain_antitone one_pos hρ.2),
    (shearGain_antitone one_pos hρ.1).trans_lt shearGain_one_sixth_mem.2⟩

/-- One example value, `u = 1`, and a slot position `ρ` of the switch-on window
`1/6 ≤ ρ ≤ 3/10`, with `μ lam ell ≥ 0` and `m ≥ 0`: if `0.2563 μ lam ell ≤ log (1 + m) / 2`,
then `amplitudeRatio μ lam ell 1 ρ ^ 2 ≤ 1 + m`. For `ell ≠ 0` and two solutions with the same
seed at slot time `ρ ell`, one of the equation with the growth term multiplied by `1 + μ` and
one of the reference equation, the square of the midpoint value of the first is at most
`1 + m` times that of the second (`sheared_peak_eq`).

Why it matters: for the example `u = 1` it gives an explicit size of `μ lam ell` below which a
wrong growth rate changes the square of the midpoint value by at most the factor `1 + m`.
Proof idea: `sq_amplitudeRatio_sub_one_le` with the upper bound `0.2563` of
`shearGain_one_window`. -/
theorem sq_amplitudeRatio_one_window_le {μ lam ell m ρ : ℝ} (hμ : 0 ≤ μ * lam * ell)
    (hm : 0 ≤ m) (hρ : ρ ∈ Icc (1 / 6 : ℝ) (3 / 10))
    (h : μ * lam * ell * (2563 / 10000) ≤ Real.log (1 + m) / 2) :
    amplitudeRatio μ lam ell 1 ρ ^ 2 - 1 ≤ m :=
  sq_amplitudeRatio_sub_one_le hμ (by linarith) (shearGain_one_window hρ).2.le h

/-- One example value, `u = 1`, and a slot position `ρ` of the switch-on window
`1/6 ≤ ρ ≤ 3/10`, with `μ lam ell ≥ 0` and `m > -1`: if `log (1 + m) / 2 < 0.1487 μ lam ell`,
then `amplitudeRatio μ lam ell 1 ρ ^ 2 > 1 + m`. For `ell ≠ 0` and two solutions with the same
nonzero seed at slot time `ρ ell`, one of the equation with the growth term multiplied by
`1 + μ` and one of the reference equation, the square of the midpoint value of the first is
more than `1 + m` times that of the second (`sheared_peak_eq`). For a zero seed both midpoint
values vanish and the strict comparison fails.

Why it matters: for the example `u = 1` it gives an explicit size of `μ lam ell` above which a
wrong growth rate changes the square of the midpoint value by more than the factor `1 + m`.
Proof idea: `lt_sq_amplitudeRatio_sub_one` with the lower bound `0.1487` of
`shearGain_one_window`. -/
theorem lt_sq_amplitudeRatio_one_window {μ lam ell m ρ : ℝ} (hμ : 0 ≤ μ * lam * ell)
    (hm : -1 < m) (hρ : ρ ∈ Icc (1 / 6 : ℝ) (3 / 10))
    (h : Real.log (1 + m) / 2 < μ * lam * ell * (1487 / 10000)) :
    m < amplitudeRatio μ lam ell 1 ρ ^ 2 - 1 :=
  lt_sq_amplitudeRatio_sub_one hμ hm (shearGain_one_window hρ).1.le h

end NavierStokes.ReducedPulse
