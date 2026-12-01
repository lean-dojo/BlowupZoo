/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Precision.Aliasing
import NavierStokes.Quantitative.BandScales
import Questions.NavierStokes

/-!
# The resolution wall: the carriers of the pulse bands on a grid in the phase

## Motivation

Question `zoom` (Hou's fifth question): what would a simulation that keeps the symmetry and zooms
into the blowup have to resolve? One part of it: can a mesh resolve the waves of the forced
Navier–Stokes blowup? Of the three walls of the thought experiment `precision` (precision,
exponent, resolution) this module is the resolution wall: how fine must a uniform grid be so that
the carriers of the waves are not mistaken for slower oscillations? The answer given here is for
a grid in the phase variable of the carrier, not for a mesh in physical space.

## The idea

The library writes a harmonic of the waves as `a e^{iκΦ}` (`HarmonicCalculus.mode κ Φ a`): a
coefficient `a` times the carrier `e^{iκΦ}` (`HarmonicCalculus.carrier κ Φ`) of a phase `Φ`.
Sample the carrier where the phase is on a uniform grid, `Φ = j Δ` with `j ∈ ℤ`. By
`NavierStokes.Precision.Aliasing`, a wave number `κ` with `|κ| ≥ K > 0` has on this grid the
samples of a wave number below `K` as soon as `Δ > π / K`, and a grid that resolves `κ` has
`Δ ≤ π / K`.

The carrier frequency of band `n` is `k_n = ⌈ε_n^(-1/2)⌉` (`ChartScales.carrier h n`), with
`ε_n = Q_n^h = 2^(-h n)`. Three lower bounds `K` of `k_n` are known: `1 / √ε_n` at every band,
`S_n²` with `S_n = n²` at every band with `BasePhaseGeometry.LargeBand`, and `10²⁷⁹` at the pulse
bands of the selected construction. Each gives a wall for every wave number `κ` with
`|κ| ≥ k_n`: the carrier frequency itself (`le_abs_self`), its harmonics `m k_n` with `m ≠ 0` an
integer (`Aliasing.le_abs_int_mul`), and every faster oscillation. In the other direction, a
grid in the phase with `Δ > 0` resolves `k_n` exactly when `Δ ≤ π / k_n`, and `k_n ≤ 2 / √ε_n`
for `h ≥ 0`, so a spacing `Δ ≤ π √ε_n / 2` does resolve `k_n`.

## Main results

In the bullets from `band_aliased` on, `κ` is any wave number with `|κ| ≥ k_n`.

* **general lemma** `carrier_eq`, `mode_eq` (every phase function `Φ`, coefficient `a` and point
  `x`): if `κ` and `κ'` have the same samples on the grid of spacing `Δ`
  (`Aliasing.SameSamples Δ κ κ'`) and `Φ x = j Δ` for an integer `j`, the carriers `e^{iκ'Φ}` and
  `e^{iκΦ}` of the library are equal at `x`, and so are the harmonics `a e^{iκ'Φ}` and `a e^{iκΦ}`.
* **family** `band_aliased` (every band `n`, every exponent `h`): if `Δ > π √ε_n`, the wave
  number `κ` has the samples of a `k'` with `|k'| ≤ π / Δ` and `|k'| < 1 / √ε_n`.
* **family** `band_spacing_le` (every band `n`, every exponent `h`): a grid that resolves `κ`
  (`Aliasing.Resolves Δ κ`) has `Δ ≤ π √ε_n`, with `√ε_n = 2^(-h n / 2)`.
* **family** `carrier_resolves_iff` (every band `n`, every exponent `h`): for `Δ > 0`, the grid
  resolves the carrier frequency `k_n` if and only if `Δ ≤ π / k_n`.
* **family** `carrier_resolves` (every band `n`, every exponent `h ≥ 0`): a grid with
  `0 < Δ ≤ π √ε_n / 2` resolves `k_n`. So the largest spacing that resolves `k_n` is `π / k_n`,
  and for `h ≥ 0` it lies in `[π √ε_n / 2, π √ε_n]`.
* **family** `large_aliased`, `large_spacing_le` (every band `n` with
  `BasePhaseGeometry.LargeBand h M u n`): the same with `S_n²` in place of `1 / √ε_n`: a grid
  that resolves `κ` has `Δ ≤ π / S_n² = π / n⁴`.
* **construction** `selected_aliased`, `selected_spacing_le` (the selected construction, every
  budget `B` and requested threshold `N0`, every band from the band threshold of the prepared
  geometry on): the same with `10²⁷⁹` in place of `S_n²`: a grid that resolves a wave number `κ`
  with `|κ| ≥ k_n` has `Δ ≤ π / 10²⁷⁹`.
* **construction** `label_aliased`, `label_spacing_le` (the band of every label of the selected
  construction): the same two statements at the band of a label.

## Relations

* `band_aliased`, `large_aliased` and `selected_aliased` are instances of `Aliasing.wall_of_le`;
  `band_spacing_le`, `large_spacing_le` and `selected_spacing_le` are instances of
  `Aliasing.Resolves.spacing_le`. The three lower bounds of `k_n` that they use are
  `Scaling.carrier_frequency_sqrt_bounds` (rearranged in the private lemma
  `inv_sqrt_le_carrier`), `BandScales.carrier_ge` and `BandScales.selected_numbers`.
* `label_aliased` and `label_spacing_le` are corollaries of `selected_aliased` and
  `selected_spacing_le`: the band of a label is at least the band threshold.
* `carrier_resolves_iff` is `Aliasing.resolves_iff` for the positive wave number `k_n`
  (`Scaling.carrier_frequency_pos`). `carrier_resolves` is proved from it with
  `Scaling.reciprocal_frequency_bounds`. With `band_spacing_le` this bounds the largest spacing
  that resolves `k_n`, which is `π / k_n`, from both sides.
* `carrier_eq` uses `Aliasing.sameSamples_iff`, `Aliasing.periodic_alias` and
  `Aliasing.exp_periodic`, with the definitions `HarmonicCalculus.carrier` and
  `HarmonicCalculus.phaseFactor`; `mode_eq` is a corollary of `carrier_eq`.
* Where frequencies of this form occur in the library (three statements read for this module,
  not used in the proofs): `SelectedCycleParameters.current_frequency` (a stored block with the
  frequency, phase and angular frequency of the tangent block has frequency `k_n` at band `n`),
  `SelectedParticularBackground.carrier_frequency` (for blocks with the carrier of the primary
  block, the background coefficient of the harmonic `j` has frequency `j k_n`), and
  `SelectedCurrentCarrierJets.residualCarrier_character`, which evaluates
  `HarmonicCalculus.carrier` at that frequency and the phase of that coefficient.
* No other module of this folder uses this module.

## What stays open

The grid is uniform in the phase variable `Φ`, the argument of the carrier in the chart of the
band. It is not a grid in physical space, in time or in the chart coordinates. To relate a grid
in the physical variables to the phase one needs the gradient of the phase along the grid, which
is not done here; no statement about a physical mesh width follows from this file.

The theorems compare single wave numbers; `carrier_eq` and `mode_eq` compare single carriers,
and single harmonics with the same coefficient, at the points where the phase is on the grid.
They do not say that the coefficient is nonzero there, they are not about the sum of the
harmonics of a wave, and they are not statements about a numerical method or a simulation.
`Aliasing.Resolves` only says that no slower single wave number has the same samples. It is not
proved here that every harmonic of every wave of the construction has a frequency `κ` with
`|κ| ≥ k_n`; the theorems hold for every such `κ`.

The number `10²⁷⁹` is the lower bound of `BandScales.selected_numbers`; it depends on choices of
this library that the paper leaves open (see `NavierStokes.BandScales`). The closed forms
`ε_n = 2^(-h n)` and `√ε_n = 2^(-h n / 2)` are read from the definitions `ChartScales.epsilon`
and `SlotColoring.dyadicQ`; they are not theorems of this file.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.1: the carrier frequency (7.2) and the harmonics.
* C. E. Shannon, *Communication in the presence of noise*, Proc. IRE 37 (1949), 10–21. The
  sampling theorem.
-/

namespace NavierStokes.Precision.Resolution

open Real BasePhaseGeometry CorrectionInitialization Aliasing

variable {Δ κ : ℝ}

/-! ### The carriers of the library on a grid in the phase -/

section Carrier

variable {E : Type*} {κ' : ℝ}

/-- **The carriers of the library on a grid in the phase.** If the wave numbers `κ` and `κ'` have
the same samples on the grid of spacing `Δ`, then for every phase function `Φ` and every point
`x` at which the phase is on the grid, `Φ x = j Δ` with `j ∈ ℤ`, the carriers `e^{iκ'Φ}` and
`e^{iκΦ}` are equal at `x`.

Why it matters: it carries the statement about cosines and sines over to the complex carrier
with which the library writes the waves.

Idea of the proof: at `x` the carrier of frequency `κ` is `exp (κ j Δ i)`, and `θ ↦ exp (θ i)`
has period `2π`, so `Aliasing.periodic_alias` applies. -/
@[answers zoom : lemma]
theorem carrier_eq (h : SameSamples Δ κ κ') (Φ : E → ℝ) {x : E} {j : ℤ} (hx : Φ x = j * Δ) :
    HarmonicCalculus.carrier κ' Φ x = HarmonicCalculus.carrier κ Φ x := by
  -- at `x` the carrier of frequency `c` is `exp (c j Δ i)`
  have e (c : ℝ) : HarmonicCalculus.carrier c Φ x =
      Complex.exp ((c * (j * Δ) + 0 : ℝ) * Complex.I) := by
    rw [HarmonicCalculus.carrier, HarmonicCalculus.phaseFactor, hx]
    congr 1
    push_cast
    ring
  -- the two wave numbers differ by a multiple of `2π/Δ`, and `θ ↦ exp (θ i)` has period `2π`
  obtain ⟨m, hm⟩ := sameSamples_iff.1 h
  rw [e, e]
  exact periodic_alias exp_periodic hm 0 j

/-- **The harmonics of the library on a grid in the phase.** If the wave numbers `κ` and `κ'`
have the same samples on the grid of spacing `Δ`, then for every phase function `Φ`, every
coefficient `a` and every point `x` with `Φ x = j Δ`, `j ∈ ℤ`, the harmonics `a e^{iκ'Φ}` and
`a e^{iκΦ}` are equal at `x`.

Why it matters: the waves of the library are sums of such harmonics, so on the grid a harmonic
of frequency `κ'` cannot be told from the harmonic of frequency `κ` with the same coefficient.
Idea of the proof: a corollary of `carrier_eq`: a harmonic is the coefficient times the
carrier. -/
theorem mode_eq (h : SameSamples Δ κ κ') (Φ : E → ℝ) (a : E → ℂ) {x : E} {j : ℤ}
    (hx : Φ x = j * Δ) : HarmonicCalculus.mode κ' Φ a x = HarmonicCalculus.mode κ Φ a x := by
  simp only [HarmonicCalculus.mode, carrier_eq h Φ hx]

end Carrier

/-! ### Every band -/

/-- The carrier frequency of band `n` is at least `1 / √ε_n`, for every exponent `h`: a
rearrangement of `Scaling.carrier_frequency_sqrt_bounds`. -/
private theorem inv_sqrt_le_carrier (h : ℝ) (n : ℕ) :
    1 / Real.sqrt (ChartScales.epsilon h n) ≤ (ChartScales.carrier h n : ℝ) :=
  (div_le_iff₀ (Real.sqrt_pos.2 (ChartScales.epsilon_pos h n))).2
    (Scaling.carrier_frequency_sqrt_bounds (ChartScales.epsilon_pos h n)).1

/-- **The carrier of a band on a grid in the phase.** Let `n` be a band, `h` an exponent, with
small parameter `ε_n = Q_n^h = 2^(-h n)` and carrier frequency `k_n = ⌈ε_n^(-1/2)⌉`, and let
`|κ| ≥ k_n` (the carrier frequency, one of its harmonics `m k_n` with `m ≠ 0`, or a faster
oscillation). For every spacing `Δ > π √ε_n` of a uniform grid in the phase variable there is a
wave number `k'` with `|k'| ≤ π / Δ` and `|k'| < 1 / √ε_n`, hence `|k'| < |κ|`, that has the
samples of `κ` on the grid.

Why it matters: this is the wall at every band, with no hypothesis on the band. A grid in the
phase that is coarser than `π √ε_n` shows the carrier of band `n` as a slower oscillation.

Idea of the proof: `1 / √ε_n ≤ k_n ≤ |κ|` (`Scaling.carrier_frequency_sqrt_bounds`), so
`Aliasing.wall_of_le` applies with `K = 1 / √ε_n`. -/
theorem band_aliased (h : ℝ) (n : ℕ) (hκ : (ChartScales.carrier h n : ℝ) ≤ |κ|)
    (hΔ : π * Real.sqrt (ChartScales.epsilon h n) < Δ) :
    ∃ k' : ℝ, |k'| ≤ π / Δ ∧ |k'| < 1 / Real.sqrt (ChartScales.epsilon h n) ∧
      SameSamples Δ κ k' :=
  wall_of_le (one_div_pos.2 (Real.sqrt_pos.2 (ChartScales.epsilon_pos h n)))
    ((inv_sqrt_le_carrier h n).trans hκ) (by rwa [one_div, div_inv_eq_mul])

/-- **The spacing that resolves the carrier of a band.** Let `n` be a band, `h` an exponent and
`|κ| ≥ k_n`. A uniform grid in the phase variable that resolves the wave number `κ` has spacing
`Δ ≤ π √ε_n`, with `√ε_n = 2^(-h n / 2)`.

Why it matters: the spacing in the phase that the carrier needs shrinks with the band like
`√ε_n`.

Idea of the proof: `Aliasing.Resolves.spacing_le` with `K = 1 / √ε_n`. -/
@[answers zoom : family]
theorem band_spacing_le (h : ℝ) (n : ℕ) (hκ : (ChartScales.carrier h n : ℝ) ≤ |κ|)
    (hr : Resolves Δ κ) : Δ ≤ π * Real.sqrt (ChartScales.epsilon h n) := by
  have h1 := hr.spacing_le (one_div_pos.2 (Real.sqrt_pos.2 (ChartScales.epsilon_pos h n)))
    ((inv_sqrt_le_carrier h n).trans hκ)
  rwa [one_div, div_inv_eq_mul] at h1

/-- **The exact spacing that resolves the carrier frequency of a band.** For every exponent `h`,
every band `n` and every spacing `Δ > 0`: the uniform grid of spacing `Δ` in the phase variable
resolves the carrier frequency `k_n` if and only if `Δ ≤ π / k_n`.

Why it matters: the largest spacing in the phase that resolves the carrier of band `n` is
exactly `π / k_n`.

Idea of the proof: `Aliasing.resolves_iff` for the positive wave number `k_n`
(`Scaling.carrier_frequency_pos`); `k_n ≤ π / Δ` and `Δ ≤ π / k_n` both say `k_n Δ ≤ π`. -/
@[answers zoom : family]
theorem carrier_resolves_iff (h : ℝ) (n : ℕ) (hΔ : 0 < Δ) :
    Resolves Δ (ChartScales.carrier h n : ℝ) ↔ Δ ≤ π / (ChartScales.carrier h n : ℝ) := by
  have hk : 0 < (ChartScales.carrier h n : ℝ) :=
    Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h n)
  rw [resolves_iff hΔ, abs_of_pos hk, le_div_iff₀ hΔ, le_div_iff₀ hk, mul_comm]

/-- **A spacing that resolves the carrier frequency of a band.** For `h ≥ 0`, every band `n` and
every spacing `0 < Δ ≤ π √ε_n / 2`, the uniform grid of spacing `Δ` in the phase variable
resolves the carrier frequency `k_n`: no slower wave number has its samples.

Why it matters: by `carrier_resolves_iff` the largest spacing that resolves `k_n` is exactly
`π / k_n`. This theorem and `band_spacing_le` place it between `π √ε_n / 2` and `π √ε_n`, so the
bound of `band_spacing_le` is sharp up to the factor two.

Idea of the proof: `k_n ≤ 2 / √ε_n` for `ε_n ≤ 1` (`Scaling.reciprocal_frequency_bounds`), so
`π √ε_n / 2 ≤ π / k_n`, and `carrier_resolves_iff` applies. -/
theorem carrier_resolves {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (hΔ : 0 < Δ)
    (hle : Δ ≤ π * Real.sqrt (ChartScales.epsilon h n) / 2) :
    Resolves Δ (ChartScales.carrier h n : ℝ) := by
  -- `√ε_n / 2 ≤ 1 / k_n`, that is `k_n ≤ 2 / √ε_n`
  have h1 := (Scaling.reciprocal_frequency_bounds (ChartScales.epsilon_pos h n)
    (ChartScales.epsilon_le_one h hh n)).1
  -- so `Δ ≤ π √ε_n / 2 ≤ π / k_n`, the criterion of `carrier_resolves_iff`
  refine (carrier_resolves_iff h n hΔ).2 (hle.trans ?_)
  calc π * Real.sqrt (ChartScales.epsilon h n) / 2
      = π * (Real.sqrt (ChartScales.epsilon h n) / 2) := by ring
    _ ≤ π * (1 / (ChartScales.carrier h n : ℝ)) := mul_le_mul_of_nonneg_left h1 pi_pos.le
    _ = π / (ChartScales.carrier h n : ℝ) := mul_one_div _ _

/-! ### The pulse bands -/

/-- **The carrier of a pulse band on a grid in the phase.** Let `n` be a band with
`LargeBand h M u n`, with slow scale `S_n = n²` and carrier frequency `k_n = ⌈ε_n^(-1/2)⌉`, and
let `|κ| ≥ k_n`. For every spacing `Δ > π / S_n²` of a uniform grid in the phase variable there
is a wave number `k'` with `|k'| ≤ π / Δ` and `|k'| < S_n²`, hence `|k'| < |κ|`, that has the
samples of `κ` on the grid.

Why it matters: at the bands that carry pulses the wall is given by the band index alone.

Idea of the proof: `S_n² ≤ k_n` (`BandScales.carrier_ge`), so `Aliasing.wall_of_le` applies with
`K = S_n²`. -/
theorem large_aliased {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n)
    (hκ : (ChartScales.carrier h n : ℝ) ≤ |κ|) (hΔ : π / ChartScales.S n ^ 2 < Δ) :
    ∃ k' : ℝ, |k'| ≤ π / Δ ∧ |k'| < ChartScales.S n ^ 2 ∧ SameSamples Δ κ k' :=
  wall_of_le (pow_pos (zero_lt_two.trans_le hn.two_le_scale) 2)
    ((BandScales.carrier_ge hn).trans hκ) hΔ

/-- **The spacing that resolves the carrier of a pulse band.** Let `n` be a band with
`LargeBand h M u n` and let `|κ| ≥ k_n`. A uniform grid in the phase variable that resolves the
wave number `κ` has spacing `Δ ≤ π / S_n²`, with `S_n = n²`.

Why it matters: the spacing in the phase is at most `π / n⁴` at a pulse band `n`.

Idea of the proof: `Aliasing.Resolves.spacing_le` with `K = S_n²` and `BandScales.carrier_ge`. -/
@[answers zoom : family]
theorem large_spacing_le {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n)
    (hκ : (ChartScales.carrier h n : ℝ) ≤ |κ|) (hr : Resolves Δ κ) :
    Δ ≤ π / ChartScales.S n ^ 2 :=
  hr.spacing_le (pow_pos (zero_lt_two.trans_le hn.two_le_scale) 2)
    ((BandScales.carrier_ge hn).trans hκ)

/-- **The carriers of the selected construction on a grid in the phase.** For every budget `B`
and requested threshold `N0`, at every band `n` from the band threshold of the prepared geometry
on, for every `κ` with `|κ| ≥ k_n` and every spacing `Δ > π / 10²⁷⁹` of a uniform grid in the
phase variable: there is a wave number `k'` with `|k'| ≤ π / Δ` and `|k'| < 10²⁷⁹`, hence
`|k'| < |κ|`, that has the samples of `κ` on the grid.

Why it matters: this is the resolution wall of the construction as a number. On a grid in the
phase with spacing above `π / 10²⁷⁹` no carrier of a pulse band can be told from a slower
oscillation.

Idea of the proof: `10²⁷⁹ ≤ k_n` (`BandScales.selected_numbers`), so `Aliasing.wall_of_le`
applies with `K = 10²⁷⁹`. -/
theorem selected_aliased (B N0 : ℕ) {n : ℕ}
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n)
    (hκ : (ChartScales.carrier SelectedPrimary.h n : ℝ) ≤ |κ|) (hΔ : π / 10 ^ 279 < Δ) :
    ∃ k' : ℝ, |k'| ≤ π / Δ ∧ |k'| < 10 ^ 279 ∧ SameSamples Δ κ k' :=
  wall_of_le (by positivity) ((BandScales.selected_numbers B N0 hn).2.1.trans hκ) hΔ

/-- **The spacing that resolves a carrier of the selected construction.** For every budget `B`
and requested threshold `N0`, at every band `n` from the band threshold of the prepared geometry
on and for every `κ` with `|κ| ≥ k_n`: a uniform grid in the phase variable that resolves the
wave number `κ` has spacing `Δ ≤ π / 10²⁷⁹`.

Why it matters: a mesh in the phase that resolves a carrier of a pulse band has at least
`10²⁷⁹ / π` grid points per unit of phase.

Idea of the proof: `Aliasing.Resolves.spacing_le` with `K = 10²⁷⁹` and
`BandScales.selected_numbers`. -/
@[answers zoom : construction]
theorem selected_spacing_le (B N0 : ℕ) {n : ℕ}
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n)
    (hκ : (ChartScales.carrier SelectedPrimary.h n : ℝ) ≤ |κ|) (hr : Resolves Δ κ) :
    Δ ≤ π / 10 ^ 279 :=
  hr.spacing_le (by positivity) ((BandScales.selected_numbers B N0 hn).2.1.trans hκ)

/-- **The carrier of the band of a label.** For every label `L` of the selected construction,
with band `n`, every `κ` with `|κ| ≥ k_n` and every spacing `Δ > π / 10²⁷⁹` of a uniform grid in
the phase variable: there is a wave number `k'` with `|k'| ≤ π / Δ` and `|k'| < 10²⁷⁹` that has
the samples of `κ` on the grid.

Why it matters: the pulses are indexed by the labels, so this is the wall at the band of every
pulse. Idea of the proof: a corollary of `selected_aliased`: the band of a label is at least the
band threshold. -/
theorem label_aliased {B N0 : ℕ} (L : SelectedPrimary.Label B N0)
    (hκ : (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand L) : ℝ) ≤ |κ|)
    (hΔ : π / 10 ^ 279 < Δ) :
    ∃ k' : ℝ, |k'| ≤ π / Δ ∧ |k'| < 10 ^ 279 ∧ SameSamples Δ κ k' :=
  selected_aliased B N0 (n := BaseChartJets.cellBand L) L.property hκ hΔ

/-- **The spacing that resolves the carrier of the band of a label.** For every label `L` of the
selected construction, with band `n`, and every `κ` with `|κ| ≥ k_n`: a uniform grid in the
phase variable that resolves the wave number `κ` has spacing `Δ ≤ π / 10²⁷⁹`.

Why it matters: it is the bound for the spacing at the band of every pulse. Idea of the proof: a
corollary of `selected_spacing_le`: the band of a label is at least the band threshold. -/
theorem label_spacing_le {B N0 : ℕ} (L : SelectedPrimary.Label B N0)
    (hκ : (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand L) : ℝ) ≤ |κ|)
    (hr : Resolves Δ κ) : Δ ≤ π / 10 ^ 279 :=
  selected_spacing_le B N0 (n := BaseChartJets.cellBand L) L.property hκ hr

end NavierStokes.Precision.Resolution
