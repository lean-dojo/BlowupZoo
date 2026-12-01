/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.FirstBand
import Questions.NavierStokes

/-!
# The scales of a pulse band in numbers

## Motivation

Questions `zoom` (Hou's fifth question; thought experiment `depth`) and `precision` (Hou's sixth
question; thought experiment `precision`): how large, as numbers, are the scales of a band of
waves of the construction? A simulation that zooms into the blowup has to resolve the waves of a
band, and a computation has to represent them beside the vortex. This module bounds the four
numbers that set their frequency and their size.

## The idea

Every band `n` on which the forced Navier–Stokes blowup has pulses satisfies
`BasePhaseGeometry.LargeBand h M u n`. Its scales are the slow scale `S = n²`, the small
parameter `ε = Q^h` with `Q = 2⁻ⁿ`, and the carrier frequency `k = ⌈ε^(-1/2)⌉`. The number
`1/ε = Q^(-h)` is the order of the angular Reynolds number of the paper at the scale of the band
(Section 2.1 of the paper: `Re_θ ≍ τ^(-h)`, with constants that are not given). The four numbers
`S`, `k`, `√ε` and `1/ε` are bounded at every such band: first in terms of any lower bound of
`S`, then in terms of the common bound `M` of the construction, then as numbers.

All bounds come from two clauses of `LargeBand`. The clause `small`
(`phaseConstant M / S ≤ normalLower M u / 2`) bounds `S` from below by a polynomial in `M`:
`S ≥ 4 √M phaseConstant M`, where `phaseConstant M = 512 F³ + 256 F⁴` and `F = frequencyBound M`
has degree five in `M`. The clause `carrier` (`S² ≤ k`) turns the bound for `S` into bounds for
`k`, `√ε` and `1/ε`. For the selected construction `M ≥ 4,557,000`, because `M` is at least the
reciprocal of twice the slot radius. The arithmetic is on rational numbers.

## Main results

The bands are the bands `n` with `BasePhaseGeometry.LargeBand h M u n`, for arbitrary `h`, `M`
and `u`; `S`, `k` and `ε` are the scales of the band `n` and `Q_n = 2⁻ⁿ`.

* **family** `NavierStokes.BandScales.carrier_ge`: at every band, `S² ≤ k`.
* **family** `NavierStokes.BandScales.sqrt_epsilon_le`, `NavierStokes.BandScales.inv_epsilon_ge`:
  at every band, if `1 < s ≤ S` then `√ε ≤ 1 / (s² - 1)` and `(s² - 1)² ≤ 1/ε`.
  `NavierStokes.BandScales.numbers_of_scale` collects the three bounds.
* **family** `NavierStokes.BandScales.numbers_of_M`: at every band, for `M ≥ 1`, with
  `s = 4 √M phaseConstant M`: `s ≤ S`, `s² ≤ k`, `√ε ≤ 1 / (s² - 1)` and `(s² - 1)² ≤ 1/ε`.
  `NavierStokes.BandScales.inv_epsilon_ge_of_M` is the last bound in the form
  `(16 M (phaseConstant M)² - 1)² ≤ 1/ε`, a polynomial in `M` (leading term `2⁴⁰ M⁸²`, not in Lean).
* **family** `NavierStokes.BandScales.numbers_of_length`: at every band, if `M ≥ 1` and
  `2 T_g ≤ M²` then `S ≥ 1.53 × 10¹⁴`, `k ≥ 2.3 × 10²⁸`, `√ε ≤ 4.3 × 10⁻²⁹` and
  `1/ε ≥ 5.4 × 10⁵⁶`.
* **family** `NavierStokes.BandScales.numbers_of_radius`: at every band, if `M ≥ 4,557,000`
  (which holds when the slot radius is that of a slot system of the construction,
  `FirstBand.M_lower_of_slots`) then `S ≥ 3.2 × 10¹³⁹`, `k ≥ 10²⁷⁹`, `√ε ≤ 10⁻²⁷⁹` and
  `1/ε ≥ 10⁵⁵⁸`.
* **construction** `NavierStokes.BandScales.selected_numbers`: the second set of bounds holds at
  every band `n` from the band threshold of the prepared geometry of the selected construction
  on, for every budget `B` and requested threshold `N0`.
* **family** `NavierStokes.BandScales.rpow_neg_ge`: at every band, if `1 < s ≤ S` and
  `0 < τ ≤ Q_n` then `(s² - 1)² ≤ τ^(-h)`.
* **construction** `NavierStokes.BandScales.selected_rpow_neg_ge`: for the selected
  construction, every budget `B` and requested threshold `N0`, `10⁵⁵⁸ ≤ τ^(-h)` for
  `0 < τ ≤ qbig B N0`.

## Relations

* Uses `NavierStokes.FirstBand`: `scale_lower` (`4 √M phaseConstant M ≤ S` for `M ≥ 1`),
  `scale_lower_of_le` (the same from a lower bound of `M`), `band_lower` (`12,370,000 ≤ n` if
  `2 T_g ≤ M²`), `sqrt_epsilon_mul_le` (`√ε (n⁴ - 1) ≤ 1`), `phaseConstant_eq` and
  `M_lower_of_slots` (`4,557,000 ≤ M` for the slot system of the construction).
* Inside the module every statement is a short corollary of the earlier ones. `numbers_of_M`,
  `numbers_of_length` and `numbers_of_radius` are `numbers_of_scale` with a lower bound of `S`.
  `selected_numbers` is `numbers_of_radius` at the bands of the selected construction.
  `inv_epsilon_ge_of_M` is the last clause of `numbers_of_M`. `selected_rpow_neg_ge` is
  `rpow_neg_ge` with `selected_numbers` at the first band.
* Used later: `NavierStokes.GappedFlow.Flow.motion_scale` applies `selected_rpow_neg_ge` with
  `τ = 1 - t` at the times at which the constructed fluid moves. The field `motion` of
  `NavierStokesR3.QuantitativeProperties` comes from it, and
  `NavierStokesR3.QuantitativeProperties.axisReynolds_ge` uses that field.
  `NavierStokes.Precision.Resolution` uses `carrier_ge` and `selected_numbers` for the spacing of
  a grid in the phase that resolves a band (`large_spacing_le`, `selected_spacing_le`).
  `NavierStokes.LeiRen.SlotDepth.numbers_of_bound` uses `numbers_of_scale`.
* The tag `answers` names the questions of `Questions.NavierStokes`.

## What stays open

These are lower bounds for parameters of this proof of the theorem, all of them consequences of
the two threshold clauses `small` and `carrier` of `LargeBand` and of the polynomials
`frequencyBound` and `phaseConstant` of this library. They do not bound the size of the waves:
the wave amplitude in chart units is `√ε` times the square root of a covariance weight times a
mask, and the library bounds the weight only with constants that are not evaluated. They do not
bound a Reynolds number of the flow: the Reynolds number at the axis is `j (1 - t)^(-h)` with an
amplitude `j` that is not evaluated (`NavierStokesR3.QuantitativeProperties`). They do not say
that a construction of this kind could not work at moderate parameters. The numbers of
`numbers_of_radius` also depend on choices of this library that the paper leaves open (the
`2250` colours and the slot centres of `NavierStokes.SlotRadius`, the constant `M`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 2.1: the angular Reynolds number; Section 6.1: the band scales (6.1); Section 7.1: the
  carrier frequency (7.2).
-/

noncomputable section

namespace NavierStokes.BandScales

open BasePhaseGeometry

/-- The exponent of a large band is positive: `ε S² ≤ 1` with `S ≥ 2` forces `ε < 1`. -/
theorem h_pos {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) : 0 < h := by
  by_contra hcon
  have hS := hn.two_le_scale
  have hε : 1 ≤ ChartScales.epsilon h n :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (ChartScales.Q_pos n) (ChartScales.Q_le_one n)
      (not_lt.1 hcon)
  nlinarith [hn.epsilon]

/-- **The carrier frequency of a large band** is at least the square of the slow scale:
`S² ≤ k` with `S = n²` and `k = ⌈ε^(-1/2)⌉`, at every band with `LargeBand h M u n`.

Why it matters: every lower bound of the slow scale becomes a lower bound of the frequency of
the waves of the band. `NavierStokes.Precision.Resolution` uses it for the spacing of a grid in
the phase that resolves a band.
Proof idea: the clause `carrier` of `LargeBand` says `S² / k ≤ 1`, and `k > 0`. -/
theorem carrier_ge {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) :
    ChartScales.S n ^ 2 ≤ (ChartScales.carrier h n : ℝ) := by
  have hcar : ChartScales.S n ^ 2 / (ChartScales.carrier h n : ℝ) ≤ 1 := hn.carrier
  have hk : 0 < (ChartScales.carrier h n : ℝ) :=
    Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h n)
  rwa [div_le_one hk] at hcar

/-- **The small parameter from a lower bound of the slow scale.** If `1 < s ≤ S` at a band with
`LargeBand h M u n`, then `√ε ≤ 1 / (s² - 1)`.

Why it matters: `√ε` is the factor that the amplitudes of the waves of the band carry in chart
units, beside the square root of a covariance weight, which is not evaluated, and a mask. This
bounds that factor, not the amplitude.
Proof idea: `√ε (n⁴ - 1) ≤ 1` (`FirstBand.sqrt_epsilon_mul_le`) and `s² ≤ S² = n⁴`. -/
theorem sqrt_epsilon_le {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) {s : ℝ} (hs : 1 < s)
    (hS : s ≤ ChartScales.S n) :
    Real.sqrt (ChartScales.epsilon h n) ≤ 1 / (s ^ 2 - 1) := by
  have hs2 : 0 < s ^ 2 - 1 := by nlinarith
  have h0 := Real.sqrt_nonneg (ChartScales.epsilon h n)
  have hS2 : s ^ 2 ≤ (n : ℝ) ^ 4 := by
    have h1 : s ^ 2 ≤ ChartScales.S n ^ 2 := pow_le_pow_left₀ (by linarith) hS 2
    have h2 : ChartScales.S n ^ 2 = (n : ℝ) ^ 4 := by
      unfold ChartScales.S
      ring
    rwa [h2] at h1
  rw [le_div_iff₀ hs2]
  calc Real.sqrt (ChartScales.epsilon h n) * (s ^ 2 - 1)
      ≤ Real.sqrt (ChartScales.epsilon h n) * ((n : ℝ) ^ 4 - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h0
    _ ≤ 1 := FirstBand.sqrt_epsilon_mul_le hn

/-- **The number `1/ε` from a lower bound of the slow scale.** If `1 < s ≤ S` at a band with
`LargeBand h M u n`, then `(s² - 1)² ≤ 1/ε`.

Why it matters: `1/ε = Q^(-h)` is the order of the angular Reynolds number of the paper at the
scale of the band, with constants that the paper does not give. `rpow_neg_ge` turns the bound
into a bound for `τ^(-h)`.
Proof idea: the square of `sqrt_epsilon_le`: `ε (s² - 1)² ≤ 1`. -/
theorem inv_epsilon_ge {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) {s : ℝ} (hs : 1 < s)
    (hS : s ≤ ChartScales.S n) :
    (s ^ 2 - 1) ^ 2 ≤ (ChartScales.epsilon h n)⁻¹ := by
  have hε := ChartScales.epsilon_pos h n
  have hs2 : 0 < s ^ 2 - 1 := by nlinarith
  have h1 := sqrt_epsilon_le hn hs hS
  rw [le_div_iff₀ hs2] at h1
  have h2 : (Real.sqrt (ChartScales.epsilon h n) * (s ^ 2 - 1)) ^ 2 ≤ 1 :=
    pow_le_one₀ (mul_nonneg (Real.sqrt_nonneg _) hs2.le) h1
  rw [mul_pow, Real.sq_sqrt hε.le] at h2
  rw [← one_div, le_div_iff₀ hε, mul_comm]
  exact h2

/-- The three bounds of a band with `LargeBand h M u n` from a lower bound `s > 1` of its slow
scale: `s² ≤ k`, `√ε ≤ 1 / (s² - 1)` and `(s² - 1)² ≤ 1/ε`.

Why it matters: every numerical statement of this module is this one with a number for `s`.
`NavierStokes.LeiRen.SlotDepth.numbers_of_bound` uses it with another lower bound.
Proof idea: `carrier_ge` with `s² ≤ S²`, then `sqrt_epsilon_le` and `inv_epsilon_ge`. -/
theorem numbers_of_scale {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) {s : ℝ} (hs : 1 < s)
    (hS : s ≤ ChartScales.S n) :
    s ^ 2 ≤ (ChartScales.carrier h n : ℝ) ∧
      Real.sqrt (ChartScales.epsilon h n) ≤ 1 / (s ^ 2 - 1) ∧
      (s ^ 2 - 1) ^ 2 ≤ (ChartScales.epsilon h n)⁻¹ :=
  ⟨(pow_le_pow_left₀ (by linarith) hS 2).trans (carrier_ge hn), sqrt_epsilon_le hn hs hS,
    inv_epsilon_ge hn hs hS⟩

/-- For `M ≥ 1` the lower bound `4 √M phaseConstant M` of the slow scale is larger than one. -/
theorem one_lt_scale_bound {M : ℝ} (hM : 1 ≤ M) : 1 < 4 * Real.sqrt M * phaseConstant M := by
  have hsq : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM
  have hpc : 768 ≤ phaseConstant M := by
    rw [FirstBand.phaseConstant_eq]
    have hF : 1 ≤ frequencyBound M := by
      unfold frequencyBound
      nlinarith [sq_nonneg M, pow_nonneg (zero_le_one.trans hM) 4]
    nlinarith [pow_le_pow_left₀ zero_le_one hF 3, pow_le_pow_left₀ zero_le_one hF 4]
  nlinarith

/-- **The scales of a band in terms of the common bound.** For `M ≥ 1` and every band `n` with
`LargeBand h M u n`, with `s = 4 √M phaseConstant M`: `s ≤ S`, `s² ≤ k`, `√ε ≤ 1 / (s² - 1)` and
`(s² - 1)² ≤ 1/ε`.

Why it matters: it expresses the four scales of a band by the one constant `M` of the
construction.
Proof idea: `FirstBand.scale_lower` gives `s ≤ S`, and `s > 1` for `M ≥ 1`
(`one_lt_scale_bound`), so `numbers_of_scale` gives the other three bounds. -/
theorem numbers_of_M {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 1 ≤ M) :
    4 * Real.sqrt M * phaseConstant M ≤ ChartScales.S n ∧
      (4 * Real.sqrt M * phaseConstant M) ^ 2 ≤ (ChartScales.carrier h n : ℝ) ∧
      Real.sqrt (ChartScales.epsilon h n) ≤ 1 / ((4 * Real.sqrt M * phaseConstant M) ^ 2 - 1) ∧
      ((4 * Real.sqrt M * phaseConstant M) ^ 2 - 1) ^ 2 ≤ (ChartScales.epsilon h n)⁻¹ :=
  ⟨FirstBand.scale_lower hn hM,
    numbers_of_scale hn (one_lt_scale_bound hM) (FirstBand.scale_lower hn hM)⟩

/-- **The number `1/ε` in terms of the common bound.** For `M ≥ 1` and every band `n` with
`LargeBand h M u n`, `(16 M (phaseConstant M)² - 1)² ≤ 1/ε`.

Why it matters: the left side is a polynomial in `M` with leading term `2⁴⁰ M⁸²` (arithmetic
with `phaseConstant M = 512 F³ + 256 F⁴` and `F = frequencyBound M` of degree five; not a Lean
statement), so it shows how fast the bound for `1/ε` grows with the common bound.
Proof idea: the last clause of `numbers_of_M`, with
`(4 √M phaseConstant M)² = 16 M (phaseConstant M)²`. -/
theorem inv_epsilon_ge_of_M {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 1 ≤ M) :
    (16 * M * phaseConstant M ^ 2 - 1) ^ 2 ≤ (ChartScales.epsilon h n)⁻¹ := by
  have h1 := (numbers_of_M hn hM).2.2.2
  have he : (4 * Real.sqrt M * phaseConstant M) ^ 2 = 16 * M * phaseConstant M ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hM)]
    ring
  rwa [he] at h1

/-- **The factor `τ^(-h)` below a band scale.** If `1 < s ≤ S` at a band with
`LargeBand h M u n` and `0 < τ ≤ Q_n`, then `(s² - 1)² ≤ τ^(-h)`.

Why it matters: with `τ = 1 - t` it bounds the factor `(1 - t)^(-h)` of the Reynolds number at
the axis at the times with `1 - t ≤ Q_n`. `selected_rpow_neg_ge` is its case for the selected
construction.
Proof idea: `inv_epsilon_ge`, and `τ^(-h) ≥ Q_n^(-h) = 1/ε` because `h > 0` (`h_pos`). -/
theorem rpow_neg_ge {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) {s : ℝ} (hs : 1 < s)
    (hS : s ≤ ChartScales.S n) {τ : ℝ} (hτ : 0 < τ) (hle : τ ≤ ChartScales.Q n) :
    (s ^ 2 - 1) ^ 2 ≤ τ ^ (-h) := by
  refine (inv_epsilon_ge hn hs hS).trans ?_
  change (ChartScales.Q n ^ h)⁻¹ ≤ τ ^ (-h)
  rw [Real.rpow_neg hτ.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hτ h) (Real.rpow_le_rpow hτ.le hle (h_pos hn).le)

/-- **The scales of a pulse band, first bound.** For `M ≥ 1` with `2 T_g ≤ M²` and every band `n`
with `LargeBand h M u n`: `S ≥ 1.53 × 10¹⁴`, `k ≥ 2.3 × 10²⁸`, `√ε ≤ 4.3 × 10⁻²⁹` and
`1/ε ≥ 5.4 × 10⁵⁶`.

Why it matters: these numbers use the hypothesis `2 T_g ≤ M²` only and not the slots of the
construction. They are far below the numbers of `numbers_of_radius`.
Proof idea: `FirstBand.band_lower` gives `n ≥ 12,370,000`, hence `S = n² ≥ 1.53 × 10¹⁴`, and
`numbers_of_scale` gives the other three bounds. -/
theorem numbers_of_length {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 1 ≤ M)
    (hT : 2 * ChartScales.Tg ≤ M ^ 2) :
    (153 * 10 ^ 12 : ℝ) ≤ ChartScales.S n ∧
      (23 * 10 ^ 27 : ℝ) ≤ (ChartScales.carrier h n : ℝ) ∧
      Real.sqrt (ChartScales.epsilon h n) ≤ 43 / 10 ^ 30 ∧
      (54 * 10 ^ 55 : ℝ) ≤ (ChartScales.epsilon h n)⁻¹ := by
  have hband : ((12370000 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (FirstBand.band_lower hn hM hT)
  have hS : (153 * 10 ^ 12 : ℝ) ≤ ChartScales.S n := by
    unfold ChartScales.S
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hband 2)
    norm_num
  obtain ⟨h2, h3, h4⟩ := numbers_of_scale hn (by norm_num) hS
  exact ⟨hS, le_trans (by norm_num) h2, h3.trans (by norm_num), le_trans (by norm_num) h4⟩

set_option exponentiation.threshold 600 in
/-- **The scales of a pulse band, from the slot radius.** For `M ≥ 4,557,000` and every band `n`
with `LargeBand h M u n`: `S ≥ 3.2 × 10¹³⁹`, `k ≥ 10²⁷⁹`, `√ε ≤ 10⁻²⁷⁹` and `1/ε ≥ 10⁵⁵⁸`.

Why it matters: the slots of the construction force `M ≥ 4,557,000`
(`FirstBand.M_lower_of_slots`), so these are the numbers of its pulse bands
(`selected_numbers`).
Proof idea: `FirstBand.scale_lower_of_le` with `M₀ = 4,557,000` and `s₀ = 2134` gives
`S ≥ 3.2 × 10¹³⁹`, and `numbers_of_scale` gives the other three bounds. -/
theorem numbers_of_radius {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 4557000 ≤ M) :
    (32 * 10 ^ 138 : ℝ) ≤ ChartScales.S n ∧
      (10 ^ 279 : ℝ) ≤ (ChartScales.carrier h n : ℝ) ∧
      Real.sqrt (ChartScales.epsilon h n) ≤ 1 / 10 ^ 279 ∧
      (10 ^ 558 : ℝ) ≤ (ChartScales.epsilon h n)⁻¹ := by
  have hS0 := FirstBand.scale_lower_of_le hn (M₀ := 4557000) (s₀ := 2134) (by norm_num)
    (by norm_num) hM
  have hS : (32 * 10 ^ 138 : ℝ) ≤ ChartScales.S n := by
    unfold ChartScales.S
    refine le_trans ?_ hS0
    norm_num [frequencyBound]
  obtain ⟨h2, h3, h4⟩ := numbers_of_scale hn (by norm_num) hS
  exact ⟨hS, le_trans (by norm_num) h2, h3.trans (by norm_num), le_trans (by norm_num) h4⟩

open SelectedCandidateConstruction CorrectionInitialization in
/-- **The scales of the pulse bands of the selected construction.** At every band `n` from the
band threshold of the prepared geometry on: `S ≥ 3.2 × 10¹³⁹`, `k ≥ 10²⁷⁹`, `√ε ≤ 10⁻²⁷⁹` and
`1/ε ≥ 10⁵⁵⁸`, for every budget `B` and requested threshold `N0`.

These are lower bounds that explicit choices of this formalization force: the slot centres and
the colours, the constant `M`, the polynomials `frequencyBound` and `phaseConstant`. They do not
bound the size of the waves, and they do not say that a construction of this kind needs such
scales.

Why it matters: these are the numbers behind the questions on a numerical zoom and on the
precision of a computation. The waves of every pulse band of this construction have a carrier
frequency of at least `10²⁷⁹`, and their amplitudes carry the factor `√ε ≤ 10⁻²⁷⁹`.
`NavierStokes.Precision.Resolution` uses the bound for `k`.
Proof idea: `numbers_of_radius`. Every band from the threshold on has `LargeBand`, and the slots
of the construction give `M ≥ 4,557,000` (`FirstBand.M_lower_of_slots`). -/
@[answers zoom precision : construction]
theorem selected_numbers (B N0 : ℕ) {n : ℕ} (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) :
    (32 * 10 ^ 138 : ℝ) ≤ ChartScales.S n ∧
      (10 ^ 279 : ℝ) ≤ (ChartScales.carrier SelectedPrimary.h n : ℝ) ∧
      Real.sqrt (ChartScales.epsilon SelectedPrimary.h n) ≤ 1 / 10 ^ 279 ∧
      (10 ^ 558 : ℝ) ≤ (ChartScales.epsilon SelectedPrimary.h n)⁻¹ :=
  numbers_of_radius ((SelectedPrimary.choice B N0).prepared.large n hn)
    (FirstBand.M_lower_of_slots SelectedPrimary.outgoing.data.h_pos.le SelectedPrimary.slots
      (SelectedPrimary.choice B N0).prepared)

set_option exponentiation.threshold 600 in
open SelectedCandidateConstruction CorrectionInitialization in
/-- **The factor `τ^(-h)` below the threshold of the selected construction.** For every budget
`B` and requested threshold `N0`, every `τ` with `0 < τ ≤ qbig B N0 = Q_(firstBand B N0)`
satisfies `10⁵⁵⁸ ≤ τ^(-h)`, with `h` the exponent of the construction.

Why it matters: the constructed fields vanish until `1 - t < qbig B N0`, so
`(1 - t)^(-h) ≥ 10⁵⁵⁸` at every time at which the fluid moves
(`NavierStokes.GappedFlow.Flow.motion_scale`).
Proof idea: `rpow_neg_ge` at the first band with `s = 3.2 × 10¹³⁹`, which is at most `S` by
`selected_numbers`; then `(s² - 1)² ≥ 10⁵⁵⁸`. -/
theorem selected_rpow_neg_ge (B N0 : ℕ) {τ : ℝ} (hτ : 0 < τ) (hle : τ ≤ qbig B N0) :
    (10 ^ 558 : ℝ) ≤ τ ^ (-SelectedPrimary.h) := by
  have hN : (SelectedPrimary.choice B N0).prepared.N ≤ firstBand B N0 := le_max_right _ _
  have hS := (selected_numbers B N0 hN).1
  refine le_trans ?_ (rpow_neg_ge ((SelectedPrimary.choice B N0).prepared.large _ hN)
    (by norm_num) hS hτ hle)
  norm_num

end NavierStokes.BandScales
