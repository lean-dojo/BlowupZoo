/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Waves.Primary.Bounds.PulseBounds
import NavierStokes.Waves.Primary.Covariance.Bounds
import NavierStokes.Torus.Charts.ChartScales

/-!
# The reference envelope of a pulse: Gaussian bounds in the band index

## Motivation

Question `precision` (Hou's sixth question; thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? The waves are pulses, and a pulse
is small away from the middle of its time slot. This module asks: how small is the reference
envelope of a pulse of band `n` at a given place of its slot, as a function of `n`? It is a
module of lemmas. The precision law of `NavierStokes.Robustness.Precision` uses both bounds
(`NavierStokes.PrecisionLaw.lost`, `NavierStokes.PrecisionLaw.kept`). The lower bound is also
the source of the factor `exp (-C n²)` in the lower bounds for the force, which answer the
question `force` (Hou's second question).

## The idea

A pulse of band `n` (band scale `Q = 2⁻ⁿ`) of the Navier–Stokes paper lives on the slot
`[0, L_s]` of fast time, with `2 r₀ n² ≤ L_s ≤ 2 r₀ T_g n²` for `n ≥ 4` and `h ≥ 0`. Its reference
envelope `P` of (7.12) is `1` at the midpoint of the slot, and (7.16) bounds it by two Gaussians
around the midpoint, with exponents that are constants times `(v - L_s / 2)² / L_s`. At a slot
time whose distance from the midpoint is a fixed fraction of the slot length, such an exponent
is a constant times `L_s`, which is of the order of `n²`. So `P` lies between two Gaussians in
the band index, with explicit rates. The primary pulse of Lemma 7.4 is the solution of the
homogeneous pulse equation that starts from `P(0)` times the first coordinate vector of the
frame, and the wave contains this solution times a time cutoff that vanishes for
`|v - L_s / 2| ≥ L_s / 3` and is one for `|v - L_s / 2| ≤ L_s / 5`.

In this file `u` is the schedule magnitude `u∗` of (7.2), a parameter of the pulse; it is not a
unit roundoff.

## Main results

The statements are for all `lam > 0`, `r₀ > 0`, `h ≥ 0`, all real `u`, all bands `n ≥ 4` and
every slot time `v ∈ [0, L_s]`.

* **definition** `NavierStokes.PulseSeed.slowRate`, `NavierStokes.PulseSeed.fastRate`: the rates
  `c = lam (u² / (1 + u²)^(3/2)) r₀ / 4` and
  `C = lam (3 u² / 2 + 3 u² / (1 + u²)^(3/2)) r₀ T_g / 4`,
  with `lam` the eigenvalue of the label, `u` the schedule magnitude and `r₀` the slot radius.
* **general lemma** `NavierStokes.PulseSeed.le_envelope`: if `|v - L_s / 2| ≤ b L_s`, then
  `exp (-4 b² C n²) ≤ P(v)`.
* **general lemma** `NavierStokes.PulseSeed.envelope_le`: if `a ≥ 0` and `a L_s ≤ |v - L_s / 2|`,
  then `P(v) ≤ exp (-4 a² c n²)`.
* **general lemma** `NavierStokes.PulseSeed.le_referenceP`, `NavierStokes.PulseSeed.referenceP_le`:
  the same two bounds on a slot of arbitrary length `ell > 0`, with the exponents
  `(u · referenceMaxSlope λ u) b² ell / 2` and `(u · referenceMinSlope λ u) a² ell / 2`; the band
  forms follow from `2 r₀ n² ≤ L_s ≤ 2 r₀ T_g n²`.
* **general lemma** `NavierStokes.PulseSeed.slowRate_eq`, `NavierStokes.PulseSeed.fastRate_eq`,
  `NavierStokes.PulseSeed.slowRate_pos`, `NavierStokes.PulseSeed.fastRate_pos`,
  `NavierStokes.PulseSeed.slowRate_mono`, `NavierStokes.PulseSeed.fastRate_mono`: the two rates
  written out; they are positive for `u ≠ 0` and nondecreasing in the eigenvalue.

## Relations

* The Gaussian bounds (7.16) of the envelope on a slot are
  `NavierStokes.GaussianEnvelope.reference_gaussian_bounds`, and the bounds of the slot length
  are `NavierStokes.ChartScales.slotLength_bounds`.
* `NavierStokes.PulseSeed.le_envelope` is a corollary of `NavierStokes.PulseSeed.le_referenceP`,
  and `NavierStokes.PulseSeed.envelope_le` of `NavierStokes.PulseSeed.referenceP_le`.
* `NavierStokes.PrecisionLaw.lost` uses `envelope_le` and `NavierStokes.PrecisionLaw.kept` uses
  `le_envelope`.
* `NavierStokes.GaussianError.exp_le_pulseEnvelope` uses `le_referenceP`,
  `NavierStokes.SeedLowerBound.pulseFloor_le` uses `le_envelope`,
  `NavierStokes.SlotScale.selected_envelope_le` uses `referenceP_le`, and
  `NavierStokes.Amplification.family_amplification` and
  `NavierStokes.Amplification.family_norm_le` use `envelope_le` and `le_envelope`.

## What stays open

These are bounds for the reference envelope `P`, a function given by a formula. The pulse itself
is compared with `P` in `NavierStokes.SeedLowerBound` (from below, at bands with a cone
condition). At `v = 0` the time cutoff vanishes, so `P(0)` is the factor of the initial datum of
the uncut solution and not a value that the wave takes.

## Implementation notes

The parameters `lam`, `u`, `r₀` and `h` are variables here. For the pulses of the selected
construction they are the eigenvalue of the label, the schedule magnitude of the prepared
geometry, the slot radius and the exponent of the profile; the construction fixes them by
existence proofs, so the rates are formulas and are not numerically computed.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the band scales (6.1). Section 6.2: the slot length (6.11) and the time cutoff
  (6.16). Section 7.2: the envelope (7.12); the proof of Proposition 7.2, Step 1: its Gaussian
  bounds (7.16); Lemma 7.4: the primary pulse.
-/

noncomputable section

namespace NavierStokes.PulseSeed

open Set

/-- The rate `c` of the upper Gaussian bounds of the envelope (`envelope_le`). -/
def slowRate (lam u r0 : ℝ) : ℝ :=
  u * GaussianEnvelope.referenceMinSlope lam u * r0 / 4

/-- The rate `C` of the lower Gaussian bounds of the envelope (`le_envelope`). -/
def fastRate (lam u r0 : ℝ) : ℝ :=
  u * GaussianEnvelope.referenceMaxSlope lam u * r0 * ChartScales.Tg / 4

/-- The slow rate is `lam (u² / (1 + u²)^(3/2)) r₀ / 4`.

Why it matters: the rate of the upper Gaussian bound is an explicit formula in the eigenvalue,
the schedule magnitude and the slot radius.
Proof idea: unfold the slope `referenceMinSlope` of the reference rate. -/
theorem slowRate_eq (lam u r0 : ℝ) :
    slowRate lam u r0 = lam * (u ^ 2 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) * r0 / 4 := by
  unfold slowRate GaussianEnvelope.referenceMinSlope
  ring

/-- The fast rate is `lam (3 u² / 2 + 3 u² / (1 + u²)^(3/2)) r₀ T_g / 4`.

Why it matters: the rate of the lower Gaussian bound is an explicit formula. From it and
`slowRate_eq` a computation by hand gives `fastRate / slowRate ≥ 9 T_g / 2`, for `u ≠ 0`; this
ratio is not a theorem of the library.
Proof idea: unfold the slope `referenceMaxSlope` of the reference rate. -/
theorem fastRate_eq (lam u r0 : ℝ) :
    fastRate lam u r0 =
      lam * (3 * u ^ 2 / 2 + 3 * u ^ 2 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) * r0 *
        ChartScales.Tg / 4 := by
  unfold fastRate GaussianEnvelope.referenceMaxSlope
  ring

/-- The slow rate is positive for `lam > 0`, `u ≠ 0` and `r₀ > 0`.

Why it matters: with a positive rate the upper bound `exp (-4 a² c n²)` decays in the band
index, which bounds the visible bands of the precision law.
Proof idea: each factor of the formula `slowRate_eq` is positive. -/
theorem slowRate_pos {lam u r0 : ℝ} (hlam : 0 < lam) (hu : u ≠ 0) (hr : 0 < r0) :
    0 < slowRate lam u r0 := by
  rw [slowRate_eq]
  exact div_pos (mul_pos (mul_pos hlam
    (div_pos (sq_pos_iff.2 hu) (PulseGrowth.dampingDenominator_pos u))) hr) (by norm_num)

/-- The fast rate is positive for `lam > 0`, `u ≠ 0` and `r₀ > 0`.

Why it matters: the lower bound of the precision law divides by this rate.
Proof idea: each factor of the formula `fastRate_eq` is positive. -/
theorem fastRate_pos {lam u r0 : ℝ} (hlam : 0 < lam) (hu : u ≠ 0) (hr : 0 < r0) :
    0 < fastRate lam u r0 := by
  rw [fastRate_eq]
  have hu2 : 0 < u ^ 2 := sq_pos_iff.2 hu
  have hD := PulseGrowth.dampingDenominator_pos u
  have hsum : 0 < 3 * u ^ 2 / 2 + 3 * u ^ 2 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) :=
    add_pos (by linarith) (div_pos (by linarith) hD)
  exact div_pos (mul_pos (mul_pos (mul_pos hlam hsum) hr) ChartScales.Tg_pos) (by norm_num)

/-- The slow rate is nondecreasing in the eigenvalue, for `r₀ ≥ 0`.

Why it matters: the eigenvalue depends on the label; a lower bound for the eigenvalues gives
one rate for all labels.
Proof idea: by `slowRate_eq` the rate is the eigenvalue times a nonnegative factor. -/
theorem slowRate_mono {lam lam' u r0 : ℝ} (hr : 0 ≤ r0) (hl : lam ≤ lam') :
    slowRate lam u r0 ≤ slowRate lam' u r0 := by
  rw [slowRate_eq, slowRate_eq]
  have hK : 0 ≤ u ^ 2 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) :=
    div_nonneg (sq_nonneg u) (PulseGrowth.dampingDenominator_pos u).le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hK) hr) (by norm_num)

/-- The fast rate is nondecreasing in the eigenvalue, for `r₀ ≥ 0`.

Why it matters: the eigenvalue depends on the label; an upper bound for the eigenvalues gives
one rate for all labels.
Proof idea: by `fastRate_eq` the rate is the eigenvalue times a nonnegative factor. -/
theorem fastRate_mono {lam lam' u r0 : ℝ} (hr : 0 ≤ r0) (hl : lam ≤ lam') :
    fastRate lam u r0 ≤ fastRate lam' u r0 := by
  rw [fastRate_eq, fastRate_eq]
  have hK : 0 ≤ 3 * u ^ 2 / 2 + 3 * u ^ 2 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) :=
    add_nonneg (by positivity)
      (div_nonneg (by positivity) (PulseGrowth.dampingDenominator_pos u).le)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl hK) hr) ChartScales.Tg_pos.le) (by norm_num)

/-! ## The Gaussian bounds on a slot -/

/-- The rate `u · referenceMinSlope λ u` of the upper Gaussian bound in (7.16) is nonnegative for
`λ ≥ 0`. -/
theorem mul_referenceMinSlope_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (u : ℝ) :
    0 ≤ u * GaussianEnvelope.referenceMinSlope lam u := by
  have he : u * GaussianEnvelope.referenceMinSlope lam u =
      lam * u ^ 2 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) := by
    unfold GaussianEnvelope.referenceMinSlope
    ring
  rw [he]
  exact div_nonneg (mul_nonneg hlam (sq_nonneg u)) (PulseGrowth.dampingDenominator_pos u).le

/-- `u · referenceMaxSlope λ u` is `λ` times a nonnegative function of `u`. -/
private theorem mul_referenceMaxSlope (lam u : ℝ) :
    u * GaussianEnvelope.referenceMaxSlope lam u =
      lam * (3 * u ^ 2 / 2 + 3 * u ^ 2 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) := by
  unfold GaussianEnvelope.referenceMaxSlope
  ring

/-- The rate `u · referenceMaxSlope λ u` of the lower Gaussian bound in (7.16) is nonnegative for
`λ ≥ 0`. -/
theorem mul_referenceMaxSlope_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (u : ℝ) :
    0 ≤ u * GaussianEnvelope.referenceMaxSlope lam u := by
  rw [mul_referenceMaxSlope]
  positivity

/-- The rate `u · referenceMaxSlope λ u` is nondecreasing in `λ`. -/
theorem mul_referenceMaxSlope_mono {lam lam' : ℝ} (h : lam ≤ lam') (u : ℝ) :
    u * GaussianEnvelope.referenceMaxSlope lam u ≤
      u * GaussianEnvelope.referenceMaxSlope lam' u := by
  rw [mul_referenceMaxSlope, mul_referenceMaxSlope]
  exact mul_le_mul_of_nonneg_right h (by positivity)

section Slot

variable {lam u ell : ℝ}

/-- **The envelope from below on a slot.** For `λ > 0` and a slot `[0, ell]` with `ell > 0`: at
every `v ∈ [0, ell]` with `|v - ell / 2| ≤ b ell`, the reference envelope satisfies
`exp (-(u · referenceMaxSlope λ u) b² ell / 2) ≤ P(v)`.

Why it matters: it is the lower bound of the envelope without the band, for a slot of any
length; `NavierStokes.GaussianError.exp_le_pulseEnvelope` uses it.
Proof idea: the lower Gaussian bound `GaussianEnvelope.reference_gaussian_bounds` has the
exponent `(v - ell / 2)² / (2 ell)`, which is at most `b² ell / 2`. -/
theorem le_referenceP (hlam : 0 < lam) (hell : 0 < ell) {b v : ℝ} (hv : v ∈ Icc 0 ell)
    (hvb : |v - ell / 2| ≤ b * ell) :
    Real.exp (-(u * GaussianEnvelope.referenceMaxSlope lam u) * b ^ 2 * ell / 2) ≤
      PrimaryPulseBounds.referenceP lam u ell v := by
  have hsq : (v - ell / 2) ^ 2 ≤ (b * ell) ^ 2 := by
    rw [← sq_abs (v - ell / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hvb 2
  have h1 : (v - ell / 2) ^ 2 / (2 * ell) ≤ b ^ 2 * ell / 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact hsq.trans (le_of_eq (by ring))
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_referenceMaxSlope_nonneg hlam.le u)
  refine le_trans (Real.exp_le_exp.2 ?_)
    (GaussianEnvelope.reference_gaussian_bounds (lam := lam) (u := u) hlam hell hv).1
  have e1 : -(u * GaussianEnvelope.referenceMaxSlope lam u) * b ^ 2 * ell / 2 =
      -(u * GaussianEnvelope.referenceMaxSlope lam u * (b ^ 2 * ell / 2)) := by ring
  have e2 : -(u * GaussianEnvelope.referenceMaxSlope lam u) * (v - ell / 2) ^ 2 / (2 * ell) =
      -(u * GaussianEnvelope.referenceMaxSlope lam u * ((v - ell / 2) ^ 2 / (2 * ell))) := by ring
  rw [e1, e2, neg_le_neg_iff]
  exact h2

/-- **The envelope from above on a slot.** For `λ > 0` and a slot `[0, ell]` with `ell > 0`: at
every `v ∈ [0, ell]` with `a ell ≤ |v - ell / 2|`, where `a ≥ 0`, the reference envelope
satisfies `P(v) ≤ exp (-(u · referenceMinSlope λ u) a² ell / 2)`.

Why it matters: it is the upper bound of the envelope without the band, for a slot of any
length; `NavierStokes.SlotScale.selected_envelope_le` uses it.
Proof idea: the upper Gaussian bound `GaussianEnvelope.reference_gaussian_bounds` has the
exponent `(v - ell / 2)² / (2 ell)`, which is at least `a² ell / 2`. -/
theorem referenceP_le (hlam : 0 < lam) (hell : 0 < ell) {a v : ℝ} (ha : 0 ≤ a)
    (hv : v ∈ Icc 0 ell) (hav : a * ell ≤ |v - ell / 2|) :
    PrimaryPulseBounds.referenceP lam u ell v ≤
      Real.exp (-(u * GaussianEnvelope.referenceMinSlope lam u) * a ^ 2 * ell / 2) := by
  have hsq : (a * ell) ^ 2 ≤ (v - ell / 2) ^ 2 := by
    rw [← sq_abs (v - ell / 2)]
    exact pow_le_pow_left₀ (mul_nonneg ha hell.le) hav 2
  have h1 : a ^ 2 * ell / 2 ≤ (v - ell / 2) ^ 2 / (2 * ell) := by
    rw [le_div_iff₀ (by positivity)]
    exact (le_of_eq (by ring)).trans hsq
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_referenceMinSlope_nonneg hlam.le u)
  refine (GaussianEnvelope.reference_gaussian_bounds (lam := lam) (u := u) hlam hell hv).2.trans
    (Real.exp_le_exp.2 ?_)
  have e1 : -(u * GaussianEnvelope.referenceMinSlope lam u) * a ^ 2 * ell / 2 =
      -(u * GaussianEnvelope.referenceMinSlope lam u * (a ^ 2 * ell / 2)) := by ring
  have e2 : -(u * GaussianEnvelope.referenceMinSlope lam u) * (v - ell / 2) ^ 2 / (2 * ell) =
      -(u * GaussianEnvelope.referenceMinSlope lam u * ((v - ell / 2) ^ 2 / (2 * ell))) := by ring
  rw [e1, e2, neg_le_neg_iff]
  exact h2

end Slot

/-! ## The Gaussian bounds in the band index -/

section Envelope

variable {lam u r0 h : ℝ} {n : ℕ}

/-- **The envelope from below.** For `lam > 0`, `r₀ > 0`, `h ≥ 0` and a band `n ≥ 4` with slot
length `L_s`: at every slot time `v ∈ [0, L_s]` with `|v - L_s / 2| ≤ b L_s`, the reference
envelope satisfies `exp (-4 b² fastRate n²) ≤ P(v)`.

Why it matters: near the middle of the slot the envelope is not smaller than a Gaussian in the
band index; `NavierStokes.PrecisionLaw.kept` turns this into a precision that still sees it.
Proof idea: `le_referenceP` with the upper bound `L_s ≤ 2 r₀ T_g n²` of the slot length. -/
theorem le_envelope (hlam : 0 < lam) (hr : 0 < r0) (hh : 0 ≤ h) (hn : 4 ≤ n) {b v : ℝ}
    (hv : v ∈ Icc 0 (ChartScales.slotLength r0 h n))
    (hvb : |v - ChartScales.slotLength r0 h n / 2| ≤ b * ChartScales.slotLength r0 h n) :
    Real.exp (-(4 * b ^ 2 * fastRate lam u r0 * (n : ℝ) ^ 2)) ≤
      PrimaryPulseBounds.referenceP lam u (ChartScales.slotLength r0 h n) v := by
  have hhi := (ChartScales.slotLength_bounds r0 h hr.le hh hn).2
  simp only [ChartScales.S] at hhi
  refine le_trans (Real.exp_le_exp.2 ?_) (le_referenceP hlam
    (PrimaryCovarianceBounds.slotLength_pos hr h n) hv hvb)
  have h1 := mul_le_mul_of_nonneg_left hhi
    (mul_nonneg (mul_referenceMaxSlope_nonneg hlam.le u) (sq_nonneg b))
  unfold fastRate
  linarith

/-- **The envelope from above.** For `lam > 0`, `r₀ > 0`, `h ≥ 0` and a band `n ≥ 4` with slot
length `L_s`: at every slot time `v ∈ [0, L_s]` with `a L_s ≤ |v - L_s / 2|`, where `a ≥ 0`, the
reference envelope satisfies `P(v) ≤ exp (-4 a² slowRate n²)`.

Why it matters: away from the middle of the slot the envelope is at most a Gaussian in the band
index; `NavierStokes.PrecisionLaw.lost` turns this into a precision that absorbs it.
Proof idea: `referenceP_le` with the lower bound `2 r₀ n² ≤ L_s` of the slot length. -/
theorem envelope_le (hlam : 0 < lam) (hr : 0 < r0) (hh : 0 ≤ h) (hn : 4 ≤ n) {a v : ℝ}
    (ha : 0 ≤ a) (hv : v ∈ Icc 0 (ChartScales.slotLength r0 h n))
    (hav : a * ChartScales.slotLength r0 h n ≤ |v - ChartScales.slotLength r0 h n / 2|) :
    PrimaryPulseBounds.referenceP lam u (ChartScales.slotLength r0 h n) v ≤
      Real.exp (-(4 * a ^ 2 * slowRate lam u r0 * (n : ℝ) ^ 2)) := by
  have hlo := (ChartScales.slotLength_bounds r0 h hr.le hh hn).1
  simp only [ChartScales.S] at hlo
  refine (referenceP_le hlam (PrimaryCovarianceBounds.slotLength_pos hr h n) ha hv hav).trans
    (Real.exp_le_exp.2 ?_)
  have h1 := mul_le_mul_of_nonneg_left hlo
    (mul_nonneg (mul_referenceMinSlope_nonneg hlam.le u) (sq_nonneg a))
  unfold slowRate
  linarith

end Envelope

end NavierStokes.PulseSeed
