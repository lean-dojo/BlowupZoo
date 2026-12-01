/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.FirstBand
import NavierStokes.Robustness.SeedLowerBound
import Questions.NavierStokes

/-!
# The length of a pulse slot in units of the growth time

## Motivation

Questions `perturbation` (Hou's first question) and `zoom` (Hou's fifth question): how
sensitive is one wave of the construction to an early error, and what range of sizes would a
computation of one wave meet? One dimensionless number enters both: the length of the slot of
the wave in units of the growth time of its unstable mode. This module asks how large that
number is for the constructed flow, and how small the reference envelope of a wave is away
from the middle of its slot. The thought experiments of the site are `perturb` and `zoom`.

## The idea

The slot of a wave is at least a fixed multiple of the square of its band number, and its
growth rate is at least `1 / M`, where `M` is the common bound of the construction. Every band
of the construction satisfies an explicit inequality that makes the square of the band number
at least `√M` times a polynomial of degree `20` in `M`. The slot radius is small, which makes
`M ≥ 4,557,000`. Multiplying these bounds gives the product of the growth rate and the slot
length at least `1024 √M M¹⁸ ≥ 10¹²⁶`. The reference envelope is at most a Gaussian in the
relative distance from the middle of the slot whose exponent is proportional to this product.

In the paper: a pulse of Section 7 lives on a slot `[0, L_s]` of the pulse time. Its reference
envelope `P` of (7.12) has the logarithmic derivative `λ(v) - d_ref(v)`, where
`λ(v) = λ₀ / √(1 + s(v)²)` (equations (7.2), (7.10), (7.12)); Lemma 7.4 compares the pulse with
`P`. The dimensionless number `λ₀ L_s` is the length of the slot in units of `1 / λ₀`. Here
`λ₀` is the growth rate of the undamped mode at `s = 0`; on the slot the net rate `λ - d_ref` is
smaller and vanishes at the midpoint, so `λ₀ L_s` does not count e-foldings of the pulse. The
logarithm of the reference envelope is `λ₀ L_s` times a function of `v / L_s` and of the
schedule magnitude `u` alone; this is `NavierStokes.ReducedPulse.referenceP_eq_exp`, and it is
not proved or used in this module. This module bounds `λ₀ L_s` from below for every pulse whose
band satisfies the explicit conditions `BasePhaseGeometry.LargeBand`, and so for every pulse of
the selected construction of Theorem 1.1.

## Main results

* **family** `NavierStokes.SlotScale.scale_ge`: for `M ≥ 1` and every band `n` with
  `LargeBand h M u n`, `1024 √M M²⁰ ≤ S n = n²`.
* **family** `NavierStokes.SlotScale.lam_mul_slotLength_ge`: if also `h ≥ 0`, `r₀ > 0`,
  `1 / (2 r₀) ≤ M` and `1 / M ≤ λ₀`, then `1024 √M M¹⁸ ≤ λ₀ · slotLength r₀ h n`.
* **general lemma** `NavierStokes.SlotScale.ten_pow_le`: for every real `M ≥ 4,557,000`,
  `10¹²⁶ ≤ 1024 √M M¹⁸`.
* **construction** `NavierStokes.SlotScale.selected_lam_mul_length_ge`: for every label and
  column of the selected construction (every budget `B` and threshold `N₀`), `10¹²⁶ ≤ λ₀ L_s`.
* **construction** `NavierStokes.SlotScale.selected_envelope_le`: for every label and column of
  the selected construction and every slot time `v ∈ [0, L_s]` with `a L_s ≤ |v - L_s / 2|`,
  `a ≥ 0`, the reference envelope satisfies
  `P v ≤ exp (-(u² / ((1 + u²) √(1 + u²))) · a² · 10¹²⁶ / 2)`, with `u` the schedule magnitude of
  the prepared geometry. The envelope equals one at the midpoint, so its value at the midpoint
  is at least the reciprocal of this number times its value at `v`.

The time cutoff (6.16) of a wave vanishes for `|v - L_s / 2| ≥ L_s / 3` and equals one for
`|v - L_s / 2| ≤ L_s / 5`: it rises on `L_s / 6 < v < 3 L_s / 10`. On this window
`selected_envelope_le` applies with `a = 1/5`, and for `v ≤ L_s / 6` with `a = 1/3`.

## Relations

* Uses `NavierStokes.FirstBand.scale_lower` (the slow scale of a large band) and
  `NavierStokes.FirstBand.M_lower_of_slots` (`M ≥ 4,557,000`, from
  `NavierStokes.SlotRadius.radius_lt`), `NavierStokes.SeedLowerBound.selected_lam_mem` (the
  eigenvalues lie in `[1/M, M]`) and `NavierStokes.PulseSeed.referenceP_le` (the Gaussian upper
  bound of the envelope).
* Inside the module: `lam_mul_slotLength_ge` follows from `scale_ge`.
  `selected_lam_mul_length_ge` follows from `lam_mul_slotLength_ge` and `ten_pow_le`.
  `selected_envelope_le` follows from `selected_lam_mul_length_ge` and
  `NavierStokes.PulseSeed.referenceP_le`.
* Used later: `NavierStokes.Precision.Depth.pow_le_band` is the square of `scale_ge`. The
  growth of a solution of the pulse equation itself, with rates in the band number, is in
  `NavierStokes.Amplification.selected_amplification` and
  `NavierStokes.Amplification.selected_norm_le`; these do not use this module.

## What stays open

* The number `10¹²⁶` is a lower bound that the explicit conditions of this proof force: the
  constant `M` is at least `4,557,000` because `1 / (2 r₀) ≤ M` and the slot radius `r₀` of the
  library's slot system is small (`NavierStokes.SlotRadius.radius_lt`), and `LargeBand` gives
  `n² ≥ 4 √M · phaseConstant M` (`NavierStokes.FirstBand.scale_lower`), where `phaseConstant M`
  is a polynomial of degree `20` in `M`. It is not a property of every construction of this
  kind.
* The schedule magnitude `u` is not computed: the library knows `0 < u ≤ M` only, so the factor
  `u² / ((1 + u²) √(1 + u²))` in the exponent can be small. The constants `M` and `r₀` exist by
  choice as well; only the bounds `M ≥ 4,557,000` and `10¹²⁶` are numbers.
* The statements on the envelope are about the reference envelope `P` of (7.12), a formula. At
  bands with a cone condition the radial component of the pulse lies between
  `exp (-(E + 2 C) K) / 2` and `3 exp ((E + 2 C) K) / 2` times `P` (Lemma 7.4,
  `NavierStokes.PrimaryODE.primary_bounds`), with `C = modalConstant M u`,
  `E = dampingConstant M` and `K = 2 r₀ T_g`; these factors are not close to one. No numerical
  amplification factor of a pulse is claimed.
* At the start of the slot the time cutoff of the wave vanishes, so `P 0` is the factor of the
  initial datum of the solution without the cutoff and not a value that the wave takes.
* Nothing here is about the flow or about a perturbed flow.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Equations (6.1), (6.11): the scale `S∗ = ℓ²` and the slot length `L_s ≍ S∗`; (6.16): the time
  cutoff; (7.2), (7.10), (7.12), (7.16): the growth rate, the envelope and its Gaussian bounds;
  Lemma 7.4: the pulse and its envelope.
-/

noncomputable section

namespace NavierStokes.SlotScale

open BasePhaseGeometry

/-- The frequency bound dominates the fifth power: `M⁵ ≤ frequencyBound M` for `M ≥ 0`. -/
theorem pow_five_le_frequencyBound {M : ℝ} (hM : 0 ≤ M) : M ^ 5 ≤ frequencyBound M := by
  have h2 := pow_nonneg hM 2
  have h4 := pow_nonneg hM 4
  have h5 : M * (M + M ^ 4) = M ^ 2 + M ^ 5 := by ring
  unfold frequencyBound
  rw [h5]
  linarith

/-- **The slow scale of a large band, as a power of `M`.** For `M ≥ 1` and every band `n` with
`LargeBand h M u n`, `1024 √M M²⁰ ≤ S n = n²`.

Why it matters: it turns the last clause of `LargeBand` into a power of `M`.
Proof idea: `phaseConstant M ≥ 256 M²⁰`, because `frequencyBound M ≥ M⁵`; then
`NavierStokes.FirstBand.scale_lower`. -/
theorem scale_ge {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 1 ≤ M) :
    1024 * Real.sqrt M * M ^ 20 ≤ ChartScales.S n := by
  have h0 : 0 ≤ M := zero_le_one.trans hM
  have hF := pow_five_le_frequencyBound h0
  have hF0 : 0 ≤ frequencyBound M := (pow_nonneg h0 5).trans hF
  have hF4 : M ^ 20 ≤ frequencyBound M ^ 4 := by
    calc M ^ 20 = (M ^ 5) ^ 4 := by ring
      _ ≤ frequencyBound M ^ 4 := pow_le_pow_left₀ (pow_nonneg h0 5) hF 4
  have hpc : 256 * M ^ 20 ≤ phaseConstant M := by
    rw [FirstBand.phaseConstant_eq]
    nlinarith [pow_nonneg hF0 3]
  calc 1024 * Real.sqrt M * M ^ 20 = 4 * Real.sqrt M * (256 * M ^ 20) := by ring
    _ ≤ 4 * Real.sqrt M * phaseConstant M :=
        mul_le_mul_of_nonneg_left hpc (mul_nonneg (by norm_num) (Real.sqrt_nonneg M))
    _ ≤ ChartScales.S n := FirstBand.scale_lower hn hM

/-- **The slot length in units of the growth time.** For `M ≥ 1`, `h ≥ 0`, a slot radius
`r₀ > 0` with `1 / (2 r₀) ≤ M`, an eigenvalue `λ₀ ≥ 1 / M` and every band `n` with
`LargeBand h M u n`: `1024 √M M¹⁸ ≤ λ₀ · slotLength r₀ h n`.

Why it matters: the product is the length of the slot in units of the growth time `1 / λ₀`.
Proof idea: the slot length is at least `2 r₀ n² ≥ n² / M`, the eigenvalue is at least `1 / M`,
and `scale_ge` bounds `n²`. -/
theorem lam_mul_slotLength_ge {h M u r0 lam : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 1 ≤ M)
    (hh : 0 ≤ h) (hr : 0 < r0) (hL : 1 / (2 * r0) ≤ M) (hlam : 1 / M ≤ lam) :
    1024 * Real.sqrt M * M ^ 18 ≤ lam * ChartScales.slotLength r0 h n := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hS := scale_ge hn hM
  have hS0 : 0 ≤ ChartScales.S n := by linarith [hn.two_le_scale]
  have hlen := (ChartScales.slotLength_bounds r0 h hr.le hh hn.four_le).1
  have hr' : 1 / M ≤ 2 * r0 := by
    have h1 : 1 ≤ M * (2 * r0) := (div_le_iff₀ (by positivity)).1 hL
    rw [div_le_iff₀ hM0]
    linarith
  have hb : 1 / M * ChartScales.S n ≤ ChartScales.slotLength r0 h n :=
    (mul_le_mul_of_nonneg_right hr' hS0).trans hlen
  have h1 : 1 / M * (1 / M * ChartScales.S n) ≤ lam * ChartScales.slotLength r0 h n :=
    mul_le_mul hlam hb (by positivity) ((by positivity : (0 : ℝ) ≤ 1 / M).trans hlam)
  have h2 : 1024 * Real.sqrt M * M ^ 18 = 1 / M * (1 / M * (1024 * Real.sqrt M * M ^ 20)) := by
    field_simp
  rw [h2]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by positivity))
    (by positivity)).trans h1

/-- For `M ≥ 4,557,000`, `10¹²⁶ ≤ 1024 √M M¹⁸`.

Why it matters: it gives the number `10¹²⁶` for the constant `M` of the construction.
Proof idea: `√M ≥ 2134` and `M¹⁸ ≥ 4,557,000¹⁸`; the rest is arithmetic on rational numbers. -/
theorem ten_pow_le {M : ℝ} (hM : 4557000 ≤ M) : (10 : ℝ) ^ 126 ≤ 1024 * Real.sqrt M * M ^ 18 := by
  have hs : (2134 : ℝ) ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    have h2 : (2134 : ℝ) ^ 2 = 4553956 := by norm_num
    rw [h2]
    linarith
  have hp : (4557000 : ℝ) ^ 18 ≤ M ^ 18 := pow_le_pow_left₀ (by norm_num) hM 18
  have hnum : (10 : ℝ) ^ 126 ≤ 1024 * (2134 * 4557000 ^ 18) := by norm_num
  have h1 : 2134 * (4557000 : ℝ) ^ 18 ≤ Real.sqrt M * M ^ 18 :=
    mul_le_mul hs hp (by positivity) (Real.sqrt_nonneg M)
  calc (10 : ℝ) ^ 126 ≤ 1024 * (2134 * 4557000 ^ 18) := hnum
    _ ≤ 1024 * (Real.sqrt M * M ^ 18) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 1024 * Real.sqrt M * M ^ 18 := by ring

section Selected

open CorrectionInitialization

/-- **The slots of the selected construction are at least `10¹²⁶` growth times long.** For every
budget `B`, threshold `N₀`, column `j` and label `L` of the selected construction, the product of
the eigenvalue `λ₀` of the label and its slot length `L_s` is at least `10¹²⁶`.

Why it matters: the slot of every pulse of the constructed flow is at least `10¹²⁶` growth times
of its undamped mode long. The number does not count e-foldings of the pulse: on the slot the
net rate is smaller and vanishes at the midpoint.
Proof idea: the constant `M` of the prepared geometry is at least `4,557,000`
(`NavierStokes.FirstBand.M_lower_of_slots`); then `ten_pow_le` and `lam_mul_slotLength_ge`. -/
@[answers perturbation zoom : construction]
theorem selected_lam_mul_length_ge (B N0 : ℕ) (j : Fin 2) (L : SelectedPrimary.Label B N0) :
    (10 : ℝ) ^ 126 ≤
      (SelectedPrimary.phases B N0 j).lam L * (SelectedPrimary.phases B N0 j).L L := by
  have hh : 0 ≤ SelectedPrimary.h := SelectedPrimary.outgoing.data.h_pos.le
  have hM : (4557000 : ℝ) ≤ (SelectedPrimary.choice B N0).prepared.M :=
    FirstBand.M_lower_of_slots hh SelectedPrimary.slots (SelectedPrimary.choice B N0).prepared
  have hlen : (SelectedPrimary.phases B N0 j).L L =
      ChartScales.slotLength SelectedPrimary.slots.radius SelectedPrimary.h
        (BaseChartJets.cellBand L) := rfl
  rw [hlen]
  exact (ten_pow_le hM).trans
    (lam_mul_slotLength_ge ((SelectedPrimary.choice B N0).prepared.large _ L.property)
      (SelectedPrimary.choice B N0).prepared.one_le_M hh SelectedPrimary.slots.radius_pos
      (SelectedPrimary.choice B N0).prepared.length_bound
      (SeedLowerBound.selected_lam_mem B N0 j L).1)

/-- **The envelope of a pulse of the selected construction away from the midpoint of its
slot.** For every budget `B`, threshold `N₀`, column `j` and label `L`, with slot length `L_s`,
and every slot time `v ∈ [0, L_s]` with `a L_s ≤ |v - L_s / 2|`, where `a ≥ 0`: the reference
envelope `P` of the pulse, which equals one at the midpoint of the slot, satisfies
`P v ≤ exp (-(u² / ((1 + u²) √(1 + u²))) · a² · 10¹²⁶ / 2)`, where `u` is the schedule magnitude
of the prepared geometry. The schedule magnitude is not computed; see the module docstring. On
the window `L_s / 6 < v < 3 L_s / 10` in which the time cutoff of the wave rises, the
hypothesis holds with `a = 1/5`.

Why it matters: it bounds how small the reference envelope is where the time cutoff of the wave
switches, relative to its value one at the midpoint.
Proof idea: the Gaussian upper bound `NavierStokes.PulseSeed.referenceP_le` of the envelope has
an exponent proportional to `λ₀ L_s`, and `selected_lam_mul_length_ge` bounds that product. -/
theorem selected_envelope_le (B N0 : ℕ) (j : Fin 2) (L : SelectedPrimary.Label B N0) {a v : ℝ}
    (ha : 0 ≤ a) (hv : v ∈ Set.Icc 0 ((SelectedPrimary.phases B N0 j).L L))
    (hav : a * (SelectedPrimary.phases B N0 j).L L ≤
      |v - (SelectedPrimary.phases B N0 j).L L / 2|) :
    PrimaryPulseBounds.referenceP ((SelectedPrimary.phases B N0 j).lam L)
        ((SelectedPrimary.phases B N0 j).u L) ((SelectedPrimary.phases B N0 j).L L) v ≤
      Real.exp (-((SelectedPrimary.choice B N0).prepared.u ^ 2 /
        ((1 + (SelectedPrimary.choice B N0).prepared.u ^ 2) *
          Real.sqrt (1 + (SelectedPrimary.choice B N0).prepared.u ^ 2))) * a ^ 2 *
            10 ^ 126 / 2) := by
  set u := (SelectedPrimary.choice B N0).prepared.u with hu
  set lam := (SelectedPrimary.phases B N0 j).lam L with hlamdef
  set ell := (SelectedPrimary.phases B N0 j).L L with helldef
  have hM0 : 0 < (SelectedPrimary.choice B N0).prepared.M :=
    zero_lt_one.trans_le (SelectedPrimary.choice B N0).prepared.one_le_M
  have hlam : 0 < lam := (one_div_pos.2 hM0).trans_le (SeedLowerBound.selected_lam_mem B N0 j L).1
  have hell : 0 < ell :=
    PrimaryCovarianceBounds.slotLength_pos SelectedPrimary.slots.radius_pos _ _
  have hprod : (10 : ℝ) ^ 126 ≤ lam * ell := selected_lam_mul_length_ge B N0 j L
  have hP := PulseSeed.referenceP_le (u := u) hlam hell ha hv hav
  have hk : 0 ≤ u ^ 2 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) := by positivity
  have hslope : u * GaussianEnvelope.referenceMinSlope lam u =
      lam * (u ^ 2 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) := by
    unfold GaussianEnvelope.referenceMinSlope
    ring
  refine hP.trans (Real.exp_le_exp.2 ?_)
  rw [hslope]
  have h1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg hk (sq_nonneg a))
  nlinarith

end Selected

end NavierStokes.SlotScale
