/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhysicalAmplification.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.Assembly
public import Euler.Torus.Amplification.PhysicalBounds

/-!
# The data of an amplification step in physical time

The hypotheses on a new wave, with their error size `δ`, are stated in the time `t`, and the
estimates are proved in the normalized time `τ = r (t - t₀)`.
`TorusEuler.MovingWaveVector.PhysicalAmplification.toNormalized` turns the data into an
`AmplificationWindow T ε S δ` if `C₀ ε ≤ 1` and `C₀ T^C₀ δ ≤ ε` for a natural `C₀ ≥ 240`.
`TorusEuler.MovingWaveVector.PhysicalAmplification.rescale_wave` shows that a wave over
`B + ap⊗kp + E` becomes a wave over the gradient of that window, and
`Euler.Torus.Amplification.PhysicalAmplificationCrossing` carries the conclusions back to the time
`t`.

## Motivation

Section 2.2 of the paper states its hypotheses in physical time: a preceding wave over an older
gradient `B`, an error `E`, the error size `δ` of (2.4) and the smallness condition (2.5). Its
lemmas are proved in the normalized time `τ = r (t - t₀)`. How do the first give the second?
This module records the data of Section 2.2 and shows that the physical assumptions (2.4) and
(2.5) supply a single normalized amplification window for the wave-vector and amplitude
comparisons (Lemmas 2.3 and 2.5) and for the crossing (Proposition 2.6). Section 6.2 applies it
with `M = B + 𝐚_p⊗κ_p + E_c` of (6.5), the gradient of the parent at the origin.

## The idea

Freeze at the activation time `t₀` the strength `σ = |k_p| |𝐚_p|` and the couplings `ν = B₁₂`
and `η = B₃₂`, and put `r = √(2σν)`, `S = σ/r`, `ε = η/ν`. In the time `τ` every rate is divided
by `r`: the wave equations keep their form over `B/r` and `E/r`, and the shear of the preceding
wave becomes `S (σ_♯/σ) E₂⊗E₁`. Since `r/S = 2ν`, each of the four terms of `δ` bounds one
normalized coefficient: `‖B/r‖ ≤ δ`, `S ‖E/r‖ = ‖E‖/(2ν) ≤ δ`,
`|2S b₁₂ - 1| = |B₁₂/ν - 1| ≤ δ` and `|2S b₃₂ - ε| = ε |B₃₂/η - 1| ≤ δ` when `ε ≤ 1`. Also
`1/S = 2 b₁₂(t₀) ≤ 2δ`, so a small `δ` forces a strong shear. The condition (2.5), with a natural
number `C₀ ≥ 240` in the place of the paper's constant, then gives `ε ≤ 1/2`, `240 δ T⁶ ≤ 1` and
`S ≥ T²`. These are the fields of the normalized window.

## Main results

* **definition** `TorusEuler.MovingWaveVector.PhysicalAmplification`: the data on a compact set
  of times `I` that contains `t₀`: a pair `(kp, ap)` that is nonzero, perpendicular and solves the
  wave equations over a continuous trace-free `B` on `I`, a continuous error `E`, and the two
  couplings `B₁₂` and `B₃₂` positive at `t₀`.
* **definition** `TorusEuler.MovingWaveVector.PhysicalAmplification.rate`,
  `TorusEuler.MovingWaveVector.PhysicalAmplification.ratio`,
  `TorusEuler.MovingWaveVector.PhysicalAmplification.shear`,
  `TorusEuler.MovingWaveVector.PhysicalAmplification.errorSize` and
  `TorusEuler.MovingWaveVector.PhysicalAmplification.clock`: the rate `r`, the ratio `ε`, the
  shear ratio `S`, the error size `δ` of (2.4) with its suprema over `I`, and the time
  `t₀ + τ/r` that corresponds to `τ`.
* **definition** `TorusEuler.MovingWaveVector.PhysicalAmplification.gradient`: the gradient
  `M = B + ap⊗kp + E` over which the new wave evolves.
* **family** `TorusEuler.MovingWaveVector.PhysicalAmplification.toNormalized`: for every such
  record, every `T ≥ 2` for which the clock maps `[0, T]` into `I`, and every natural number
  `C₀ ≥ 240` with `C₀ ε ≤ 1` and `C₀ T^C₀ δ ≤ ε`, the data read in the time `τ` form an
  `AmplificationWindow T ε S δ`. This is a definition whose fields are the bounds listed above.
* **family** `TorusEuler.MovingWaveVector.PhysicalAmplification.rescale_wave`: under the same
  hypotheses, every pair `(k, a)` that solves the two wave equations over `M` on `I` solves,
  after composition with the clock, the two wave equations over the gradient of the normalized
  window on `[0, T]`.

## Relations

The normalized window `TorusEuler.MovingWaveVector.AmplificationWindow` is in
`Euler.Torus.Amplification.Assembly`. The bounds on the normalized coefficients are
`TorusEuler.MovingWaveVector.normalized_rates_of_physical_error` and
`TorusEuler.MovingWaveVector.amplification_normalized_smallness`
(`Euler.Torus.Amplification.PhysicalBounds`), and the change of time is
`TorusEuler.MovingWaveVector.normalized_affineWave_derivatives` and
`TorusEuler.MovingWaveVector.normalized_newWave_derivatives`
(`Euler.Torus.Amplification.TimeRescaling`).

`Euler.Torus.Amplification.PhysicalAmplificationCrossing` and
`Euler.Torus.Amplification.PhysicalGrowthPropagator` read the conclusions of the normalized window
back in physical time. `Euler.Torus.Amplification.LaterPhysicalAmplification` builds the record for
a later wave from a stage of the induction
(`TorusEuler.MovingWaveVector.exists_laterPhysicalWindow_of_stage`), with `I = [t₀, finish]`. The
folders `Induction` and `Limit` use the quantities
`TorusEuler.MovingWaveVector.PhysicalAmplification.firstCoupling`,
`TorusEuler.MovingWaveVector.PhysicalAmplification.initialStrength`,
`TorusEuler.MovingWaveVector.PhysicalAmplification.rate` and
`TorusEuler.MovingWaveVector.PhysicalAmplification.clock` of the selected waves.
`Euler.Torus.Paper.AffineStatements` uses
`TorusEuler.MovingWaveVector.PhysicalAmplification.toNormalized` and
`TorusEuler.MovingWaveVector.PhysicalAmplification.rescale_wave` to state Lemmas 2.3 and 2.5 and
Proposition 2.6 for an arbitrary wave with the prescribed initial values.

## What stays open

The record and the smallness conditions are inputs.
`TorusEuler.MovingWaveVector.exists_laterPhysicalWindow_of_stage` supplies the record for the later
waves, and `TorusEuler.MovingWaveVector.PhysicalAmplification.errorSize_le_of_older_gradient` bounds
the error size as in (6.6). The suprema of (2.4) are taken over all of `I`, which contains the image
of `[0, T]` under the clock and may be larger. The constant of (2.5) is a natural number `C₀ ≥ 240`;
the further thresholds that the comparison of Lemma 2.5 needs are chosen in the modules that prove
it. This module says nothing yet about the new wave: its growth and its crossing are in
`Euler.Torus.Amplification.Couplings` and `Euler.Torus.Amplification.PhysicalAmplificationCrossing`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler.MovingWaveVector

noncomputable section

/-- The older wave and the two physical strains on the prescribed time window. These are the
data of Section 2.2 of the paper on a compact set of times `I` that contains the activation time
`t₀`: the preceding pair `(kp, ap)`, nonzero, perpendicular and solving the wave equations (2.1)
over the older gradient `B` within `I`; `B` continuous and trace-free; a continuous error `E`;
and the two couplings `ν = B₁₂` and `η = B₃₂` in the frame of the pair positive at `t₀`. No
equation is asked of `B` or `E`. The new wave evolves over `B + ap⊗kp + E`. The record is the
input of every statement of the folder about a wave in physical time. -/
structure PhysicalAmplification (I : Set ℝ) (t₀ : ℝ) where
  kp : ℝ → Space
  ap : ℝ → Space
  B : ℝ → Space →L[ℝ] Space
  E : ℝ → Space →L[ℝ] Space
  compact : IsCompact I
  activation : t₀ ∈ I
  older_continuous : ContinuousOn B I
  error_continuous : ContinuousOn E I
  trace_zero : ∀ t ∈ I, LinearMap.trace ℝ Space (B t).toLinearMap = 0
  preceding_data : ∀ t ∈ I, kp t ≠ 0 ∧ ap t ≠ 0 ∧ ⟪kp t, ap t⟫_ℝ = 0
  preceding_vector : ∀ t ∈ I, HasDerivWithinAt kp (-((B t).adjoint (kp t))) I t
  preceding_amplitude : ∀ t ∈ I,
    HasDerivWithinAt ap (affineWaveAmplitudeOperator (B t) (kp t) (ap t)) I t
  first_coupling_positive : 0 < entry (frame kp ap t₀) (B t₀) 0 1
  third_coupling_positive : 0 < entry (frame kp ap t₀) (B t₀) 2 1

namespace PhysicalAmplification

variable {I : Set ℝ} {t₀ T : ℝ} {C₀ : ℕ} (w : PhysicalAmplification I t₀)

/-- The moving frame `(E₁, E₂, E₃)` of the preceding pair, as a function of time. -/
abbrev basis : ℝ → Fin 3 → Space := frame w.kp w.ap
/-- The strength `σ = |kp| |ap|` of the preceding wave at the activation time `t₀`. -/
def initialStrength : ℝ := ‖w.kp t₀‖ * ‖w.ap t₀‖
/-- The coupling `ν = E₁·B E₂`, the entry `B₁₂` of the older gradient in the frame of the
preceding wave, at the activation time `t₀`. -/
def firstCoupling : ℝ := entry (w.basis t₀) (w.B t₀) 0 1
/-- The coupling `η = E₃·B E₂`, the entry `B₃₂` of the older gradient in the frame of the
preceding wave, at the activation time `t₀`. -/
def thirdCoupling : ℝ := entry (w.basis t₀) (w.B t₀) 2 1
/-- The growth rate `r = √(2σν)`, the unit of the normalized time. -/
def rate : ℝ := amplificationGrowthRate w.initialStrength w.firstCoupling
/-- The ratio `ε = η/ν` of the two couplings at the activation time. -/
def ratio : ℝ := w.thirdCoupling / w.firstCoupling
/-- The shear ratio `S = σ/r`, the shear rate of the preceding wave divided by the growth
rate. It also equals `r/(2ν)`. -/
def shear : ℝ := w.initialStrength / w.rate
/-- The error size `δ` of (2.4): the sum of the four suprema, taken over the time set `I`. -/
def errorSize : ℝ :=
  amplificationPhysicalError I w.basis w.B w.E w.firstCoupling w.thirdCoupling w.rate
/-- The physical time `t₀ + τ/r` that corresponds to the normalized time `τ`. -/
def clock (τ : ℝ) : ℝ := t₀ + τ / w.rate

/-- The gradient `M = B + ap⊗kp + E` over which the new wave evolves: the older gradient, the
gradient of the preceding wave at the origin, and the error. -/
def gradient (t : ℝ) : Space →L[ℝ] Space :=
  w.B t + InnerProductSpace.rankOne ℝ (w.ap t) (w.kp t) + w.E t

/-- The normalized time zero is the activation time. -/
@[simp] theorem clock_zero : w.clock 0 = t₀ := by simp [clock]

/-- The strength of the preceding wave at the activation time is positive. -/
theorem initialStrength_pos : 0 < w.initialStrength := by
  obtain ⟨hk, ha, _⟩ := w.preceding_data t₀ w.activation
  exact mul_pos (norm_pos_iff.mpr hk) (norm_pos_iff.mpr ha)

/-- The growth rate `r` is positive. -/
theorem rate_pos : 0 < w.rate :=
  amplificationGrowthRate_pos w.initialStrength_pos w.first_coupling_positive

/-- The ratio `ε` of the couplings is positive. -/
theorem ratio_pos : 0 < w.ratio :=
  div_pos w.third_coupling_positive w.first_coupling_positive

/-- Each vector of the frame of the preceding pair is a continuous function of time on `I`. -/
theorem continuousOn_basis (i : Fin 3) : ContinuousOn (fun t => w.basis t i) I := by
  intro t ht
  obtain ⟨hk, ha, hp⟩ := w.preceding_data t ht
  have h := hasDerivWithinAt_movingFrame ht (w.B t) (w.trace_zero t ht)
    hk ha hp (w.preceding_vector t ht)
    (by simpa only [affineWaveAmplitudeOperator_apply] using w.preceding_amplitude t ht)
  fin_cases i
  · exact h.1.continuousWithinAt
  · exact h.2.1.continuousWithinAt
  · exact h.2.2.1.continuousWithinAt

/-- The physical window, with the inverse clock restricted to the normalized
slab, supplies all the estimates used by the normalized assembly. Precisely: let `T ≥ 2`, let the
clock map `[0, T]` into `I`, and let `C₀ ≥ 240` be a natural number with `C₀ ε ≤ 1` and
`C₀ T^C₀ δ ≤ ε`, which is (2.5). Then the pair and the two gradients, read in the normalized
time and divided by the rate `r`, form an `AmplificationWindow T ε S δ`: `ε ≤ 1/2`, `S ≥ 1`,
`1/S ≤ 2δ`, `240 δ T⁶ ≤ 1`, `‖B/r‖ ≤ δ`, `‖E/r‖ ≤ δ/S`, `|2S b₁₂ - 1| ≤ δ` and
`|2S b₃₂ - ε| ≤ δ`. All statements about the new wave are proved on this window. The bounds come
from `normalized_rates_of_physical_error` and `amplification_normalized_smallness`, and the
wave equations of the pair from `normalized_affineWave_derivatives`. -/
def toNormalized (hT : 2 ≤ T) (hC₀ : 240 ≤ C₀)
    (hclock : MapsTo w.clock (Icc 0 T) I)
    (hsmallε : (C₀ : ℝ) * w.ratio ≤ 1)
    (hsmallδ : (C₀ : ℝ) * T ^ C₀ * w.errorSize ≤ w.ratio) :
    AmplificationWindow T w.ratio w.shear w.errorSize := by
  have hε := amplification_epsilon_le_half (by omega : 2 ≤ C₀) w.ratio_pos.le hsmallε
  have hp₀ := w.preceding_data t₀ w.activation
  -- the bounds for the normalized coefficients, from the error size (2.4)
  have hnorm := normalized_rates_of_physical_error (t₀ := t₀) (σ := w.initialStrength)
    (e := w.basis) (B := w.B) (E := w.E) w.compact w.activation
    (orthonormal_movingFrame hp₀.1 hp₀.2.1 hp₀.2.2) w.continuousOn_basis
    w.older_continuous w.error_continuous w.initialStrength_pos
    w.first_coupling_positive w.third_coupling_positive (hε.trans (by norm_num))
  have hδ : 0 ≤ w.errorSize := hnorm.1
  have hinv : w.shear⁻¹ ≤ 2 * w.errorSize := hnorm.2.1
  have hshear : 0 < w.shear := div_pos w.initialStrength_pos w.rate_pos
  -- what the smallness condition (2.5) gives
  have hsmall :=
    amplification_normalized_smallness hT hδ w.ratio_pos.le hshear hinv hC₀ hsmallε hsmallδ
  have hclockC : Continuous w.clock := continuous_const.add (continuous_id.div_const _)
  -- the pair and the two gradients, read in the normalized time and divided by the rate
  refine
    { kp := fun t => w.kp (w.clock t)
      ap := fun t => w.ap (w.clock t)
      B := fun t => (1 / w.rate) • w.B (w.clock t)
      E := fun t => (1 / w.rate) • w.E (w.clock t)
      timeLower := hT
      ratioPositive := w.ratio_pos
      ratioSmall := hε
      shearLower := (show 1 ≤ T ^ 2 by nlinarith [sq_nonneg (T - 2)]).trans hsmall.2.2.2
      inverseShear := hinv
      errorNonnegative := hδ
      smallness := hsmall.2.1
      older_continuous := (w.older_continuous.comp hclockC.continuousOn hclock).const_smul
        (1 / w.rate : ℝ)
      error_continuous := (w.error_continuous.comp hclockC.continuousOn hclock).const_smul
        (1 / w.rate : ℝ)
      trace_zero := fun t ht => normalized_trace_zero (w.trace_zero _ (hclock ht))
      preceding_data := fun t ht => w.preceding_data _ (hclock ht)
      preceding_vector := ?_
      preceding_amplitude := ?_
      older_bound := fun t ht => (hnorm.2.2 _ (hclock ht)).1
      error_bound := fun t ht => (hnorm.2.2 _ (hclock ht)).2.1
      first_coupling := fun t ht => (hnorm.2.2 _ (hclock ht)).2.2.1
      third_coupling := fun t ht => (hnorm.2.2 _ (hclock ht)).2.2.2 }
  -- the two wave equations of the preceding pair in the normalized time
  · intro t ht
    exact (normalized_affineWave_derivatives (a := w.ap) hclock (w.preceding_vector _ (hclock ht))
      (by simpa only [affineWaveAmplitudeOperator_apply, clock] using
        w.preceding_amplitude _ (hclock ht))).1
  · intro t ht
    simpa only [affineWaveAmplitudeOperator_apply, clock] using
      (normalized_affineWave_derivatives hclock (w.preceding_vector _ (hclock ht))
        (by simpa only [affineWaveAmplitudeOperator_apply, clock] using
          w.preceding_amplitude _ (hclock ht))).2

/-- A prescribed wave over the full physical strain obeys the normalized
equation for the same wave after the change of clock. Precisely: under the hypotheses of
`toNormalized`, if `k` and `a` solve the two wave equations (2.1) over the gradient
`B + ap⊗kp + E` at every time of `I`, then `k ∘ clock` and `a ∘ clock` solve them over the
gradient of the normalized window at every time of `[0, T]`. With this, a statement proved on
the normalized window holds for a wave given in physical time;
`Euler.Torus.Paper.AffineStatements` uses it. The proof is `normalized_newWave_derivatives` at
each time. -/
theorem rescale_wave {k a : ℝ → Space} (hT : 2 ≤ T) (hC₀ : 240 ≤ C₀)
    (hclock : MapsTo w.clock (Icc 0 T) I)
    (hsmallε : (C₀ : ℝ) * w.ratio ≤ 1)
    (hsmallδ : (C₀ : ℝ) * T ^ C₀ * w.errorSize ≤ w.ratio)
    (hk : ∀ t ∈ I, HasDerivWithinAt k (-((w.gradient t).adjoint (k t))) I t)
    (ha : ∀ t ∈ I,
      HasDerivWithinAt a (affineWaveAmplitudeOperator (w.gradient t) (k t) (a t)) I t) :
    let W := w.toNormalized hT hC₀ hclock hsmallε hsmallδ
    let K := k ∘ w.clock
    let A := a ∘ w.clock
    (∀ t ∈ Icc 0 T, HasDerivWithinAt K (-((W.gradient t).adjoint (K t))) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T,
      HasDerivWithinAt A (affineWaveAmplitudeOperator (W.gradient t) (K t) (A t)) (Icc 0 T) t) := by
  obtain ⟨hkp₀, hap₀, _⟩ := w.preceding_data t₀ w.activation
  have hrescale (t : ℝ) (ht : t ∈ Icc 0 T) :=
    normalized_newWave_derivatives (kp := w.kp) (ap := w.ap) (k := k) (a := a)
      (B := w.B (w.clock t)) (E := w.E (w.clock t)) w.rate_pos.ne' hclock hkp₀ hap₀
      (w.preceding_data _ (hclock ht)).1 (w.preceding_data _ (hclock ht)).2.1
      (hk _ (hclock ht))
      (by simpa only [gradient, affineWaveAmplitudeOperator_apply, clock] using ha _ (hclock ht))
  constructor
  · intro t ht
    simpa only [toNormalized, AmplificationWindow.gradient, AmplificationWindow.basis,
      AmplificationWindow.shearRatio, Function.comp_apply, Function.comp_def, shear,
      initialStrength, clock] using (hrescale t ht).1
  · intro t ht
    simpa only [toNormalized, AmplificationWindow.gradient, AmplificationWindow.basis,
      AmplificationWindow.shearRatio, Function.comp_apply, Function.comp_def, shear,
      initialStrength, clock, affineWaveAmplitudeOperator_apply] using (hrescale t ht).2

end PhysicalAmplification

end

end TorusEuler.MovingWaveVector
