/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Actual.Iteration.Candidate.Construction
import NavierStokes.Robustness.SlotRadius
import Questions.NavierStokes

/-!
# The first pulse band is at least `5 × 10⁶⁹`

## Motivation

Questions `zoom` (Hou's fifth question; thought experiment `depth`) and `precision` (Hou's sixth
question; thought experiment `precision`): at which band of scales do the waves of the
constructed flow begin, and how small is the parameter that scales them there? The primary waves
of the forced Navier–Stokes blowup live on the dyadic bands `Q = 2⁻ⁿ` of the similarity scale,
for `n` at least a threshold that the proof chooses. The threshold is not numerically specified
in the proof: it is the field `N` of prepared data that are chosen from an existence statement.
This module proves explicit lower bounds for it.

## The idea

The threshold comes from an existence statement, but every band above it has to satisfy one
explicit inequality between two constants of the phase geometry: the first, divided by the
square of the band number, is at most half of the second. Both are explicit functions of one
number `M`, the common bound of the construction. The first is a polynomial in `M` with positive
coefficients, and the second is at most `1 / (2 √M)`. So every lower bound for `M` gives a lower
bound for the band number. The construction asks `1 / (2 r₀) ≤ M`, where `r₀` is the radius of
the slots of the pulses. The slots of the `2250` colours are disjoint, which forces `r₀` to be
small, so `M ≥ 4,557,000` and the band number is at least `5 × 10⁶⁹`. The arithmetic is on
rational numbers.

In Lean: every band `n ≥ N` satisfies `BasePhaseGeometry.LargeBand`, whose last clause compares
two explicit functions of `M` with the slow scale `S = n²`:
`phaseConstant M / S ≤ normalLower M u / 2`. This file turns that clause into numbers.

## Main results

* **family** `NavierStokes.FirstBand.scale_lower`, `NavierStokes.FirstBand.scale_lower_of_le`:
  for `M ≥ 1` and every band `n` with `LargeBand h M u n`, `4 √M phaseConstant M ≤ n²`; if
  `1 ≤ M₀ ≤ M` and `s₀² ≤ M₀`, then `4 s₀ (512 F₀³ + 256 F₀⁴) ≤ n²` with
  `F₀ = frequencyBound M₀`.
* **family** `NavierStokes.FirstBand.band_lower`: for `M ≥ 1` and every band `n` with
  `LargeBand h M u n`, if `2 T_g ≤ M²`, then `12,370,000 ≤ n`.
* **family** `NavierStokes.FirstBand.band_lower_of_radius`: for every band `n` with
  `LargeBand h M u n`, if `4,557,000 ≤ M`, then `5 × 10⁶⁹ ≤ n`.
* **family** `NavierStokes.FirstBand.prepared_band_lower_of_slots`: the bound `5 × 10⁶⁹` holds
  for the threshold of every `Prepared` whose slot radius is the radius of a slot system with
  the directions `v_r`, `v_t` of the construction, because that radius is below
  `9 / (17,503,776 (16 - 8 √2))` (`NavierStokes.SlotRadius.radius_lt`) and `1 / (2 r₀) ≤ M`.
* **construction** `NavierStokes.FirstBand.firstBand_lower`, `NavierStokes.FirstBand.qbig_le`:
  the first band of the selected construction is at least `5 × 10⁶⁹` and its threshold `qbig` is
  at most `2^(-5 × 10⁶⁹)`, for every budget `B` and requested threshold `N0`.
* **family** `NavierStokes.FirstBand.sqrt_epsilon_mul_le`: for every band `n` with
  `LargeBand h M u n`, `√ε (n⁴ - 1) ≤ 1`, where `ε = Q^h` with `Q = 2⁻ⁿ` is the small parameter of
  the band. The wave amplitudes carry the factor `√ε`
  (`NavierStokes.PartitionedCovariance.amplitude`) times the square root of a covariance weight,
  which the library bounds only with constants that are not computed; no bound for the amplitude
  itself is proved here.

## Relations

* The chain inside the module: `scale_lower` gives `scale_lower_of_le`, which gives `band_lower`
  and `band_lower_of_radius`. `prepared_band_lower_of_slots` is `band_lower_of_radius` with the
  bound `M ≥ 4,557,000` of `M_lower_of_slots`. `firstBand_lower` is its case for the selected
  construction, and `qbig_le` is a corollary of `firstBand_lower`.
* Used here: `NavierStokes.BasePhaseGeometry.LargeBand` of the default library and
  `NavierStokes.SlotRadius.radius_lt`.
* Used later: `NavierStokesR3.selected_candidate_one_core` takes from `qbig_le` the time
  `1 - 2^(-5 × 10⁶⁹)` until which the fields of `NavierStokesR3.breakdown_refined` are at
  rest. `NavierStokes.BandScales.numbers_of_M`, `NavierStokes.BandScales.numbers_of_radius` and
  `NavierStokes.BandScales.selected_numbers` turn the bounds into numbers for the slow scale,
  the carrier frequency and `ε`. `NavierStokes.PrecisionLaw.epsilon_lost` and
  `NavierStokes.PrecisionLaw.selected_epsilon_lost` use `sqrt_epsilon_mul_le` and
  `band_lower_of_radius`. `NavierStokes.SlotScale.scale_ge` and
  `NavierStokes.SlotScale.selected_lam_mul_length_ge` use `scale_lower` and `M_lower_of_slots`.

## What stays open

The numbers are lower bounds for the threshold that this proof of the theorem uses. No upper
bound for the first band is proved, and the threshold `N` itself is not computed. The numbers
say nothing about the smallest band at which a construction of this kind could start. The second
bound depends on choices of this library that the paper leaves open: the `2250` colours and the
slot centres with denominator `2251 · 6^Δ` (`NavierStokes.SlotRadius`), the constant `M` as a
maximum that contains `1 / (2 r₀)`, and the polynomials `frequencyBound` and `phaseConstant`. No
bound for the amplitude of the waves is proved here: `sqrt_epsilon_mul_le` is about the factor
`ε` alone.

## Implementation notes

The first bound has the hypothesis `2 T_g ≤ M²` with `T_g = 4 + √2`, hence `M ≥ 3.2906` and
`n² ≥ 1.5307 × 10¹⁴`. The second uses the slot radius:
`M ≥ 1 / (2 r₀) > 4.557 × 10⁶`, `frequencyBound M ≥ 1.96 × 10³³` and `n² ≥ 3.2 × 10¹³⁹`. The
arithmetic is on rational numbers and is checked by `norm_num`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the band scales (6.1) and the carrier frequency; Lemma 6.1: the slots.
-/

noncomputable section

namespace NavierStokes.FirstBand

open BasePhaseGeometry

/-- `phaseConstant M = 512 F³ + 256 F⁴` at `F = frequencyBound M`. -/
theorem phaseConstant_eq (M : ℝ) :
    phaseConstant M = 512 * frequencyBound M ^ 3 + 256 * frequencyBound M ^ 4 := by
  unfold phaseConstant normalConstant PhaseEstimates.phaseConstant
  ring

/-- `normalLower M u ≤ 1 / (2 √M)` for `M ≥ 1` and every `u`. -/
theorem normalLower_le {M : ℝ} (hM : 1 ≤ M) (u : ℝ) :
    normalLower M u ≤ 1 / (2 * Real.sqrt M) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hD : 1 ≤ dampingDenominator u := by
    have h1 : 1 ≤ Real.sqrt (1 + u ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg u])
    unfold dampingDenominator
    nlinarith [sq_nonneg u]
  have hsq : (1 / (2 * Real.sqrt M)) ^ 2 = 1 / (4 * M) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hM0.le]
    norm_num
  unfold normalLower
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [hsq, div_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- **The slow scale of a large band.** For `M ≥ 1` and every band `n` with
`LargeBand h M u n`, `4 √M phaseConstant M ≤ S n = n²`.

Why it matters: the last clause of `LargeBand` becomes a lower bound for the band number in
terms of `M` alone.
Proof idea: the clause says `phaseConstant M / n² ≤ normalLower M u / 2`, and
`normalLower M u ≤ 1 / (2 √M)` (`normalLower_le`). -/
theorem scale_lower {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 1 ≤ M) :
    4 * Real.sqrt M * phaseConstant M ≤ ChartScales.S n := by
  have hS : 0 < ChartScales.S n := by linarith [hn.two_le_scale]
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 (zero_lt_one.trans_le hM)
  have h1 := (div_le_iff₀ hS).1 hn.small
  have h3 : phaseConstant M ≤ 1 / (2 * Real.sqrt M) / 2 * ChartScales.S n :=
    h1.trans (mul_le_mul_of_nonneg_right (by linarith [normalLower_le hM u]) hS.le)
  have h4 : 1 / (2 * Real.sqrt M) / 2 * ChartScales.S n =
      ChartScales.S n / (4 * Real.sqrt M) := by
    field_simp
    ring
  rw [h4, le_div_iff₀ (by positivity)] at h3
  linarith

/-- The frequency bound is nondecreasing on `[0, ∞)`. -/
theorem frequencyBound_mono {M₀ M : ℝ} (h0 : 0 ≤ M₀) (hM : M₀ ≤ M) :
    frequencyBound M₀ ≤ frequencyBound M := by
  have h2 : M₀ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 hM 2
  have h4 : M₀ ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ h0 hM 4
  have h5 : M₀ * (M₀ + M₀ ^ 4) ≤ M * (M + M ^ 4) :=
    mul_le_mul hM (add_le_add hM h4) (by positivity) (h0.trans hM)
  unfold frequencyBound
  linarith

/-- **The slow scale from a lower bound of `M`.** If `1 ≤ M₀ ≤ M` and `s₀² ≤ M₀`, every band `n`
with `LargeBand h M u n` has `4 s₀ (512 F₀³ + 256 F₀⁴) ≤ n²` with `F₀ = frequencyBound M₀`.

Why it matters: for rational `M₀` and `s₀` the left side is a rational number, so a lower bound
for `M` gives a number for the band.
Proof idea: `frequencyBound` is nondecreasing on `[0, ∞)` (`frequencyBound_mono`), so
`phaseConstant M` is at least `512 F₀³ + 256 F₀⁴`, and `s₀ ≤ √M`; then `scale_lower`. -/
theorem scale_lower_of_le {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) {M₀ s₀ : ℝ}
    (hM₀ : 1 ≤ M₀) (hs : s₀ ^ 2 ≤ M₀) (hM : M₀ ≤ M) :
    4 * s₀ * (512 * frequencyBound M₀ ^ 3 + 256 * frequencyBound M₀ ^ 4) ≤ (n : ℝ) ^ 2 := by
  have h0 : (0 : ℝ) ≤ M₀ := zero_le_one.trans hM₀
  have hF := frequencyBound_mono h0 hM
  have hF0 : 0 ≤ frequencyBound M₀ := by
    unfold frequencyBound
    positivity
  have hpc : 512 * frequencyBound M₀ ^ 3 + 256 * frequencyBound M₀ ^ 4 ≤ phaseConstant M := by
    rw [phaseConstant_eq]
    have h3 := pow_le_pow_left₀ hF0 hF 3
    have h4 := pow_le_pow_left₀ hF0 hF 4
    linarith
  have hsM : s₀ ≤ Real.sqrt M := Real.le_sqrt_of_sq_le (hs.trans hM)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hsM (by norm_num)) hpc (by positivity)
    (by positivity)).trans (scale_lower hn (hM₀.trans hM))

/-- A natural number whose square is at least `c` is at least `N`, if `(N - 1)² < c`. -/
private theorem le_of_sq_bound {n N : ℕ} {c : ℝ} (hc : c ≤ (n : ℝ) ^ 2)
    (hN : ((N : ℝ) - 1) ^ 2 < c) : N ≤ n := by
  by_contra hlt
  have h1 : n + 1 ≤ N := Nat.succ_le_of_lt (not_le.1 hlt)
  have h2 : (n : ℝ) ≤ (N : ℝ) - 1 := by
    have : ((n + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 h1
    push_cast at this
    linarith
  have h3 : (n : ℝ) ^ 2 ≤ ((N : ℝ) - 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) h2 2
  linarith

/-- **The first-band number.** For `M ≥ 1` with `2 T_g ≤ M²` and every band `n` with
`LargeBand h M u n`, `12,370,000 ≤ n`, for all real `h` and `u`.

Why it matters: this is a first number for the depth of the bands. It uses the hypothesis
`2 T_g ≤ M²` only and not the slots.
Proof idea: `T_g = 4 + √2` gives `M ≥ 3.2906`, and `scale_lower_of_le` with `M₀ = 3.2906` and
`s₀ = 1.8139` gives a lower bound for `n²` that exceeds `(12,370,000 - 1)²`. -/
theorem band_lower {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 1 ≤ M)
    (hT : 2 * ChartScales.Tg ≤ M ^ 2) : 12370000 ≤ n := by
  have hsqrt2 : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hTg : ChartScales.Tg = 4 + Real.sqrt 2 := rfl
  have hM2 : (32906 / 10000 : ℝ) ^ 2 ≤ M ^ 2 := by
    rw [hTg] at hT
    norm_num
    linarith
  have hM0 : (32906 / 10000 : ℝ) ≤ M :=
    le_of_sq_le_sq hM2 (zero_le_one.trans hM)
  have hS := scale_lower_of_le hn (M₀ := 32906 / 10000) (s₀ := 18139 / 10000) (by norm_num)
    (by norm_num) hM0
  refine le_of_sq_bound hS ?_
  norm_num [frequencyBound]

/-- **The first-band number from the slot radius.** For `M ≥ 4,557,000` and every band `n` with
`LargeBand h M u n`, `5 × 10⁶⁹ ≤ n`, for all real `h` and `u`.

Why it matters: the slots of the construction force `M ≥ 4,557,000` (`M_lower_of_slots`), and
with that bound this is the number `5 × 10⁶⁹` for the first pulse band.
Proof idea: `scale_lower_of_le` with `M₀ = 4,557,000` and `s₀ = 2134` gives a lower bound for
`n²` that exceeds `(5 × 10⁶⁹ - 1)²`. -/
theorem band_lower_of_radius {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n)
    (hM : 4557000 ≤ M) : 5 * 10 ^ 69 ≤ n := by
  have hS := scale_lower_of_le hn (M₀ := 4557000) (s₀ := 2134) (by norm_num) (by norm_num) hM
  refine le_of_sq_bound hS ?_
  norm_num [frequencyBound]

/-- **The small parameter of a large band.** For every band `n` with `LargeBand h M u n`,
`√ε (n⁴ - 1) ≤ 1`: the carrier frequency `k = ⌈ε^(-1/2)⌉` is at least `n⁴` and `k √ε ≤ 1 + √ε`.
This is a statement about `ε = Q^h` with `Q = 2⁻ⁿ`, not about the size of the waves: the wave
amplitude `PartitionedCovariance.amplitude` is `√ε` times the square root of a covariance weight
times a mask, and the library bounds the weight only with constants that are not computed.

Why it matters: it bounds the small parameter of every pulse band by the band number,
`√ε ≤ 1 / (n⁴ - 1)`. The statement on rounding `NavierStokes.PrecisionLaw.epsilon_lost` starts
from it.
Proof idea: the clause `carrier` of `LargeBand` gives `n⁴ ≤ k`. Multiply it by `√ε` and use
`k √ε ≤ 1 + √ε` (`NavierStokes.Scaling.carrier_frequency_sqrt_bounds`). -/
theorem sqrt_epsilon_mul_le {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) :
    Real.sqrt (ChartScales.epsilon h n) * ((n : ℝ) ^ 4 - 1) ≤ 1 := by
  have hε := ChartScales.epsilon_pos h n
  have hs0 : 0 < Real.sqrt (ChartScales.epsilon h n) := Real.sqrt_pos.2 hε
  obtain ⟨hk1, hk⟩ := Scaling.carrier_frequency_sqrt_bounds hε
  set k : ℝ := (Scaling.carrierFrequency (ChartScales.epsilon h n) : ℝ) with hkdef
  have hkpos : 0 < k := by
    by_contra hneg
    nlinarith [le_of_not_gt hneg]
  have hcar : ChartScales.S n ^ 2 / k ≤ 1 := hn.carrier
  rw [div_le_one hkpos] at hcar
  have hS : ChartScales.S n ^ 2 = (n : ℝ) ^ 4 := by
    unfold ChartScales.S
    ring
  rw [hS] at hcar
  nlinarith

section Slots

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  {H : NominalConeAssembly.Certificate W} {ld : ModulatedProfileAssembly.LoopData W}
  {v : ModulatedProfileAssembly.Witness ld} {upper : ℝ} {B N0 : ℕ} {D h : ℝ}

/-- Prepared data whose slot radius is the radius of a slot system with the directions `v_r`,
`v_t` of the construction, for `h ≥ 0`, have `M ≥ 4,557,000`: `1 / (2 r₀) ≤ M` and
`r₀ < 9 / (17,503,776 (16 - 8 √2))`. -/
theorem M_lower_of_slots (hh : 0 ≤ h)
    (sys : PartitionedCovariance.SlotSystem D h (TorusInverse.vector .radial)
      (TorusInverse.vector .temporal))
    (a : PrimaryGeometryAssembly.Prepared H v upper B sys.radius N0) : 4557000 ≤ a.M := by
  have hs : Real.sqrt 2 ≤ 141422 / 100000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hr := SlotRadius.radius_lt hh sys
  have hr0 := sys.radius_pos
  have hpos : 0 < 16 - 8 * Real.sqrt 2 := by linarith
  have h1 : sys.radius * (17503776 * (16 - 8 * Real.sqrt 2)) < 9 := by
    rwa [lt_div_iff₀ (by positivity)] at hr
  have h2 : 1 ≤ a.M * (2 * sys.radius) := by
    have := a.length_bound
    rwa [div_le_iff₀ (by positivity)] at this
  have hM0 : 0 < a.M := zero_lt_one.trans_le a.one_le_M
  by_contra hcon
  have hlt : a.M < 4557000 := lt_of_not_ge hcon
  nlinarith

/-- **The band threshold of the prepared geometry of a slot system** is at least `5 × 10⁶⁹`, for
`h ≥ 0`. The statement is for all prepared data whose slot radius is the radius of a slot system
with the directions `v_r`, `v_t` of the construction.

Why it matters: the bound holds for every such choice of prepared data, not only for the one
that the selected construction takes.
Proof idea: `M_lower_of_slots` gives `M ≥ 4,557,000`, and the threshold `N` is itself a band
with `LargeBand`, so `band_lower_of_radius` applies to it. -/
theorem prepared_band_lower_of_slots (hh : 0 ≤ h)
    (sys : PartitionedCovariance.SlotSystem D h (TorusInverse.vector .radial)
      (TorusInverse.vector .temporal))
    (a : PrimaryGeometryAssembly.Prepared H v upper B sys.radius N0) : 5 * 10 ^ 69 ≤ a.N :=
  band_lower_of_radius (a.large a.N le_rfl) (M_lower_of_slots hh sys a)

end Slots

/-- **The first band of the selected construction is at least `5 × 10⁶⁹`**, for every budget `B`
and every requested threshold `N0`. So every pulse band of the selected construction has an
index `n ≥ 5 × 10⁶⁹`.

Why it matters: a computation that zooms into the blowup of the constructed flow would have to
halve the scale at least `5 × 10⁶⁹` times before it meets the first wave. The number is a lower
bound that explicit choices of this library force (the slot radius, the phase constants); the
paper does not fix these choices.
Proof idea: the first band is at least the band threshold of the prepared data of the selected
construction, and `prepared_band_lower_of_slots` bounds that threshold. -/
@[answers zoom precision : construction]
theorem firstBand_lower (B N0 : ℕ) :
    5 * 10 ^ 69 ≤ SelectedCandidateConstruction.firstBand B N0 :=
  (prepared_band_lower_of_slots CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos.le
    CorrectionInitialization.SelectedPrimary.slots
    (CorrectionInitialization.SelectedPrimary.choice B N0).prepared).trans (le_max_right _ _)

/-- `Q n = 2⁻ⁿ` as an integer power. -/
theorem Q_eq_zpow (n : ℕ) : ChartScales.Q n = (2 : ℝ) ^ (-(n : ℤ)) := by
  change (2 : ℝ) ^ (-(n : ℝ)) = _
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, zpow_neg, zpow_natCast]

/-- The threshold `qbig = 2^(-firstBand)` of the selected construction is at most
`2^(-5 × 10⁶⁹)`, for every budget `B` and every requested threshold `N0`.

Why it matters: the stages of the construction are defined where the similarity scale is below
`qbig`. So this number bounds the time left before the blowup at which the constructed flow
starts to move (`NavierStokesR3.breakdown_refined`).
Proof idea: `qbig` is `2⁻ⁿ` at the first band `n`, and `n ≥ 5 × 10⁶⁹` by `firstBand_lower`. -/
theorem qbig_le (B N0 : ℕ) :
    SelectedCandidateConstruction.qbig B N0 ≤ (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) := by
  have h : ((5 * 10 ^ 69 : ℕ) : ℤ) ≤ (SelectedCandidateConstruction.firstBand B N0 : ℤ) :=
    Int.ofNat_le.2 (firstBand_lower B N0)
  have hQ : SelectedCandidateConstruction.qbig B N0 =
      (2 : ℝ) ^ (-(SelectedCandidateConstruction.firstBand B N0 : ℤ)) := Q_eq_zpow _
  rw [hQ]
  refine zpow_le_zpow_right₀ (by norm_num) (neg_le_neg ?_)
  push_cast at h
  exact h

end NavierStokes.FirstBand
