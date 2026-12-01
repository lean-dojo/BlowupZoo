/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Precision.Law
import NavierStokes.Robustness.StageOscillation
import Questions.NavierStokes

/-!
# The waves of every stage against the swirl of the base flow

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? That depends on how small the waves
are next to the base flow. The module `WaveSize` answers for the stage-zero seed oscillation. The
construction
corrects the waves in every cycle of the correction iteration, so the question returns for the
state after `j` cycles. When `N0` is at or above the geometric threshold, this file proves the
same pointwise inequality for the oscillation of each finite stage and bounds that stage's mean
velocity corrections.

## The idea

A cycle state stores a harmonic block for each label: Fourier coefficients in the fast phase, on
the carrier wave of the primary piece of the label. The oscillation of the state is the sum of
the block fields over the active labels. The analytic invariant of the correction cycle
(`SelectedCycleResidualBounds.Invariant`) holds at every stage when `N0` is at or above the
geometric threshold (`StageOscillation.stage_invariant`), and it keeps what stage zero had: the
velocity coefficients are a uniform wave class of order `1/2` with the envelope of the label, the
blocks have their harmonics in a finite band, and the coefficients vanish off the carrier of the
label.

Four facts are combined, as in the module `WaveSize`. First, the weight `√ζ P ≤ ζ^(1/2)` of the
wave class absorbs the inverse powers of the edge distance, so each coefficient is at most
`C ε_n^(1/2) (max 1 S_n)^k` on the strip, and a block field is at most the sum of the moduli of
its finitely many coefficients. Second, above the geometric threshold the carriers of distinct
labels are disjoint on the strip, so at a strip point at most one block is not zero and the sum
has the bound of one block. Third, at a strip point of the carrier of a label the slow point lies
in the cell of the label, and there `1 / (32 M³) ≤ |base.angular n p|`. Fourth, where no block is
active the
oscillation is zero; dividing gives `K = 32 M³ A`.

The mean corrections lie in the cumulative mean classes of the invariant, of order `19/10` for
the radial component and `9/10` for the other two, with the weight `ζ`, which absorbs the edge in
the same way. The mean bounds do not assume support on the carriers of the labels, so a
comparison throughout the strip uses a floor of the base swirl throughout the strip. In a band
`n ≥ N + 1` the
squares of the masks of the labels sum to one at every strip point, so some label has a nonzero
mask there and the slow point lies in its cell.

## Main results

Everything is for the selected construction with every budget `B` and every threshold `N0`. The
statements marked "family" hold for every cycle state `x` with
`SelectedCycleResidualBounds.Invariant σ x`. Those marked "construction" are about the base flow
of the construction and about its state after `j` correction cycles, for every `j`. The
statements marked (threshold) assume `SelectedCarrierGeometry.geometricThreshold ≤ N0`. Band and
point restrictions are stated in each result. The constants `A`, `K` and `d` are existential and
depend on the cycle state; different statements may have different constants. All component
bounds below are bounds on absolute values. `ε_n = Q_n^h`, `S_n = n²`, `M` and `N` are the
constant and the band threshold of the prepared geometry, and the strip is
`SelectedPrimaryBounds.strip`.

* **family** `block_eq_zero`, `mem_labelCarrier`: on the cycle domain, off the carrier of a label,
  its stored block has zero oscillation; so a strip point where it is not zero lies in the carrier.
* **family** `exists_block_bound`: there are `A ≥ 0` and `d` such that the oscillation of the
  stored block of every label is at most `A ε_n^(1/2) (max 1 S_n)^d` in every component, at every
  strip point of the chart of every band `n` and every angle.
* **family** `abs_oscillation_le` (threshold): there are `A ≥ 0` and `d` giving the same form of
  bound for the oscillation of the state (the proof reuses the witnesses of
  `exists_block_bound`).
* **construction** `abs_base_angular_ge_of_cell`, `abs_base_angular_ge_of_carrier` (threshold):
  `1 / (32 M³) ≤ |base.angular n p|` at a strip point `p` of the chart of band `n` whose slow
  point in the chart of the band of a label lies in the cell of that label; in particular on the
  carrier of a label.
* **family** `abs_base_angular_ge_of_block`, `abs_base_angular_ge_of_oscillation` (threshold):
  the same floor where the stored block of a label is not zero, and where the oscillation of the
  state is not zero.
* **construction** `abs_base_angular_ge` (threshold): the same floor at every strip point of the
  chart of every band `n ≥ N + 1`.
* **family** `exists_isWaveBound` (threshold): there are `K` and `d` with
  `WaveSize.IsWaveBound B x.state.oscillation K d`; one may take `K = 32 M³ A`.
* **construction** `exists_isWaveBound_stage` (threshold; the waves of every stage against the
  base flow): for every `j` there are `K` and `d` with
  `WaveSize.IsWaveBound B (SelectedCyclePreservation.state B N0 j).state.oscillation K d`.
* **construction** `state_zero_oscillation`: the oscillation of the state of stage zero is the
  seed oscillation of the module `WaveSize`.
* **family** `exists_mean_bound`: there are `A ≥ 0` and `d` such that on the strip the radial
  mean correction is at most `A ε_n^(19/10) (max 1 S_n)^d` and the azimuthal and the axial mean
  corrections are at most `A ε_n^(9/10) (max 1 S_n)^d`.
* **family** `exists_perturbation_bound` (threshold): each component of the perturbation of the
  base flow, the mean correction plus the oscillation (`LiftedMeanResidual.perturbation`), is at
  most `A ε_n^(1/2) (max 1 S_n)^d` on the strip.
* **family** `exists_perturbation_le_base` (threshold): there are `K ≥ 0` and `d` such that at
  every strip point `p` with `1 / (32 M³) ≤ |base.angular n p|`, for every angle and every
  component, the perturbation is at most
  `WaveSize.waveRatio h K d n = K ε_n^(1/2) (max 1 S_n)^d` times `|base.angular n p|`.
* **construction** `exists_perturbation_le_base_stage` (threshold): for the state after `j`
  cycles, the same inequality at every strip point of the chart of every band `n ≥ N + 1`.
* **construction** `exists_absorbed_perturbation_stage` (threshold; what a format stores of the
  velocity of stage `j`): for every `j` there are `K ≥ 0` and `d` such that in every radix, every
  format with at most `p ≥ 0` digits and for every round-to-nearest rule, in every band
  `n ≥ N + 1` with `K ε_n^(1/2) (max 1 S_n)^d < β^(-p) / 2`, at every strip point, every angle
  and every real factor `c`: `Absorbed` holds for `c · base.angular` and `c` times the azimuthal
  component of the perturbation. Their sum is `c` times the azimuthal component of the velocity
  of the state.

## Relations

* Uses the invariant of every stage (`StageOscillation.stage_invariant`), the edge absorption
  `PhysicalClassBounds.UniformClass.edge_absorbed` with `InitialPhysicalData.strip_flat_geometry`,
  `ResidualOscillation.norm_field_le` (a harmonic field against its coefficients),
  `ResidualOscillation.notMem_labelCarrier` (one carrier at a strip point),
  `SelectedCarrierGeometry.labelCarrier_in_cell`, `WaveSize.abs_base_angular_ge_of_window` (the
  floor) and `ResidualOscillation.exists_label_mask` (a label with a nonzero mask).

* `exists_block_bound` is for the stored blocks what
  `ResidualOscillation.exists_source_majorant` is for the residual blocks, with the edge weight
  absorbed. `abs_oscillation_le` and `exists_isWaveBound` are `WaveSize.abs_seed_oscillation_le`
  and `WaveSize.exists_isWaveBound` with a cycle state in place of the seed. Those two need no
  threshold hypothesis, so they are not consequences of this file.

* `abs_base_angular_ge_of_cell` is `WaveSize.abs_base_angular_ge_of_window` without the hypothesis
  on the physical scale, which holds above the geometric threshold.

* `exists_isWaveBound_stage` supplies the hypothesis `WaveSize.IsWaveBound` of the theorems of
  the module `Law` for the waves of every stage: `IsWaveBound.absorbed_swirl`,
  `IsWaveBound.lt_half_ulp`, the named formats and `lastReach_le`.

* The velocity of a state in the chart of a band is the base flow plus the perturbation
  (`LiftedMeanResidual.totalVelocity_eq`). The inequality of `exists_perturbation_le_base` is the
  hypothesis `|w| ≤ R |b|` of `absorbed_of_ratio` (module `Absorbed`), with `R` the envelope, `b`
  the base swirl and `w` a component of the perturbation.

* This file uses `wave_coeff_zero_off` and `oscillation_eq_zero_of_coefficients` from
  `NavierStokes.Actual.Cycle.ResidualBounds`, `abs_sum_le_of_single` from
  `NavierStokes.Precision.WaveSize` and `logCoordinate_in_broad_band` from
  `NavierStokes.Actual.Carrier.Geometry`.

* `exists_absorbed_perturbation_stage` is `absorbed_of_ratio` (module `Absorbed`) with the
  inequality of `exists_perturbation_le_base_stage`. It is the form of
  `IsWaveBound.absorbed_swirl` (module `Law`) for the whole perturbation, in the bands `n ≥ N + 1`.

## What stays open

`A`, `K` and `d` come from existence statements (the constants of the wave classes and of the
mean classes of the invariant, after the edge weight is absorbed) and are not computed. For the
stages they depend on `j`: no bound uniform in the stage is proved, and nothing is proved for the
limit of the stages. No wave bound is proved here for the cutoff-summed field used in
Theorem 1.1. The power of `S_n` is not determined, so no number of digits follows.

For the perturbation (mean corrections plus oscillation) the comparison with the base flow is
proved where the base swirl has its floor: in the bands `n ≥ N + 1`, and in every band at the
strip points whose slow point lies in the cell of a label. At the other strip points of a band
`n ≤ N` no floor is proved. So no all-band `WaveSize.IsWaveBound` is established here for the
whole perturbation, and the results of the module `Law` that require that hypothesis cannot be
applied directly to it; the absolute bound `exists_perturbation_bound` holds in every band. The
rounding consequence for the perturbation is stated directly, for the bands `n ≥ N + 1`, in
`exists_absorbed_perturbation_stage`. The mean pressure and the oscillatory pressure are not
treated.

The comparison is with the azimuthal component of the base flow only, in the normalized variables
of the band charts; this file makes no statement at space-time points. This file proves no lower
bound for the waves or for the mean corrections. The module `Lower` proves one for the radial
component of the stage-zero seed oscillation, which is the oscillation of stage zero
(`state_zero_oscillation`), at one strip point and one angle of each large band
(`Lower.exists_oscillation_ge`); none is proved for a stage `j ≥ 1` or for the mean corrections.
The oscillation bounds for the stages and the
floors of this file assume `N0` at or above the geometric threshold
(`SelectedCarrierGeometry.startingThreshold` gives such thresholds); the block bound, the mean
bound and the identity for the stage-zero oscillation do not need it.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definitions 6.4 and 6.5: the mean and wave classes; Proposition 9.3 and (9.8): the invariant
  of the correction cycle; Lemma 6.1: the slots.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.Precision.StageSize

open CorrectionState CorrectionStep CorrectionInitialization
open SelectedCycleResidualBounds (Invariant modes mem_modes)
open SelectedInitialization (labelCarrier)
open SelectedPrimaryBounds (strip)
open WaveSize (IsWaveBound waveRatio)

open NavierStokes.SelectedCycleResidualBounds.Invariant (wave_coeff_zero_off)
open NavierStokes.SelectedCycleResidualBounds (oscillation_eq_zero_of_coefficients)

open NavierStokes.Precision.WaveSize (abs_sum_le_of_single)

open NavierStokes.SelectedCarrierGeometry (logCoordinate_in_broad_band)

/-! ### Real inequalities -/

/-- `A e s^d ≤ A' e s^d'` for `0 ≤ A ≤ A'`, `e ≥ 0`, `s ≥ 1` and `d ≤ d'`. -/
private theorem bound_mono {A A' e s : ℝ} {d d' : ℕ} (hA : 0 ≤ A) (hAA : A ≤ A') (he : 0 ≤ e)
    (hs : 1 ≤ s) (hd : d ≤ d') : A * e * s ^ d ≤ A' * e * s ^ d' :=
  mul_le_mul (mul_le_mul_of_nonneg_right hAA he) (pow_le_pow_right₀ hs hd)
    (pow_nonneg (zero_le_one.trans hs) _) (mul_nonneg (hA.trans hAA) he)

/-- If `|m| ≤ A' e' s^d'` and `|w| ≤ A e s^d` with `0 ≤ e' ≤ e` and `s ≥ 1`, then
`|m + w| ≤ (A' + A) e s^(d' + d)`. -/
private theorem abs_add_le_bound {m w A A' e e' s : ℝ} {d d' : ℕ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (he' : 0 ≤ e') (hee : e' ≤ e) (hs : 1 ≤ s) (hm : |m| ≤ A' * e' * s ^ d')
    (hw : |w| ≤ A * e * s ^ d) : |m + w| ≤ (A' + A) * e * s ^ (d' + d) := by
  have he : 0 ≤ e := he'.trans hee
  have h1 : A' * e' * s ^ d' ≤ A' * e * s ^ (d' + d) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hee hA') (pow_le_pow_right₀ hs (Nat.le_add_right _ _))
      (pow_nonneg (zero_le_one.trans hs) _) (mul_nonneg hA' he)
  have h2 : A * e * s ^ d ≤ A * e * s ^ (d' + d) :=
    bound_mono hA le_rfl he hs (Nat.le_add_left _ _)
  calc
    |m + w| ≤ |m| + |w| := abs_add_le m w
    _ ≤ A' * e * s ^ (d' + d) + A * e * s ^ (d' + d) := add_le_add (hm.trans h1) (hw.trans h2)
    _ = _ := by ring

/-- If `|a| ≤ R`, `c > 0` and `1 / c ≤ |b|` whenever `a ≠ 0`, then `|a| ≤ c R |b|`. -/
private theorem abs_le_mul_of_floor {a b R c : ℝ} (hc : 0 < c) (ha : |a| ≤ R)
    (hb : a ≠ 0 → 1 / c ≤ |b|) : |a| ≤ c * R * |b| := by
  have hR : 0 ≤ R := (abs_nonneg a).trans ha
  by_cases h0 : a = 0
  · rw [h0, abs_zero]
    exact mul_nonneg (mul_nonneg hc.le hR) (abs_nonneg b)
  · have h1 : 1 ≤ c * |b| := by
      have h2 := (div_le_iff₀ hc).1 (hb h0)
      linarith
    calc
      |a| ≤ R := ha
      _ ≤ R * (c * |b|) := le_mul_of_one_le_right hR h1
      _ = _ := by ring

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}

/-! ### The stored blocks -/

/-- For a cycle state with the invariant: off the carrier of a label, on the cycle domain, the
stored block of the label has zero oscillation, at every angle.

Why it matters: the waves of a later stage live on the carriers of their labels, as the primary
pieces do. Proof idea: the invariant makes the velocity coefficients of the block vanish off the
carrier, and a harmonic field with zero coefficients is zero. -/
theorem block_eq_zero (H : Invariant σ x) (l : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.domain) (hc : p ∉ labelCarrier l n) (θ : ℝ) :
    (x.coefficients.blocks l).oscillation n (p, θ) = 0 :=
  oscillation_eq_zero_of_coefficients _ n (p, θ) (wave_coeff_zero_off H l n p hp hc)

/-- For a cycle state with the invariant: a strip point of the chart of band `n` at which the
stored block of a label has nonzero oscillation, at some angle, lies in the carrier of the
label.

Why it matters: on the carrier of a label the base swirl has its floor, so an active block can
be divided by the swirl. Proof idea: the contrapositive of `block_eq_zero`; the strip lies in the
cycle domain. -/
theorem mem_labelCarrier (H : Invariant σ x) (l : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ strip.domain) (θ : ℝ)
    (hv : (x.coefficients.blocks l).oscillation n (p, θ) ≠ 0) : p ∈ labelCarrier l n :=
  by_contra fun hc ↦
    hv (block_eq_zero H l n (SelectedInitialization.geometry.strip_subset hp) hc θ)

/-- **The stored blocks.** For a cycle state with the invariant at accuracy `σ` there are `A ≥ 0`
and `d` such that, for every label `l`, every band `n`, every point `p` of the strip of the
chart, every angle `θ` and every component `i`, the oscillation of the stored block of `l`
satisfies `|oscillation n (p, θ) i| ≤ A ε_n^(1/2) (max 1 S_n)^d`. `A` and `d` are not computed.

Why it matters: this bounds one wave of a later stage, with one constant and one degree for all
labels and all bands. Proof idea: the velocity coefficients are a uniform wave class of
order `1/2` (`wave` of the invariant) whose weight is at most `ζ^(1/2)`, so
`UniformClass.edge_absorbed` bounds each coefficient on the strip; the block field is at most the
sum of the moduli of its coefficients over the harmonics of the residual band
(`ResidualOscillation.norm_field_le`); the constants and the degrees are summed over the three
components and these harmonics. -/
@[answers precision : family]
theorem exists_block_bound (H : Invariant σ x) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ (l : Index B N0) (n : ℕ) (p : Point), p ∈ strip.domain →
      ∀ (θ : ℝ) (i : Fin 3),
      |(x.coefficients.blocks l).oscillation n (p, θ) i| ≤
        A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d := by
  classical
  obtain ⟨cL, cR, L, ρ, hflat⟩ := InitialPhysicalData.strip_flat_geometry
  -- One constant and one degree for each component and each harmonic.
  have hb : ∀ (i : Fin 3) (j : ℤ), ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (l : Index B N0) (n : ℕ)
      (p : Point), p ∈ strip.domain →
      ‖(x.coefficients.blocks l).velocity n i j p‖ ≤
        C * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ k := by
    intro i j
    obtain ⟨C, hC, k, hk⟩ := PhysicalClassBounds.UniformClass.edge_absorbed
      (s := SelectedInitialization.geometry.strip) hflat (by norm_num : (0 : ℝ) < 1 / 2)
      (H.wave i j) (fun l n p _ ↦ by
        rw [← Real.sqrt_eq_rpow]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
          (SelectedInitialization.envelope_le_one l n p)) 0
    refine ⟨C, hC, k, fun l n p hp ↦ ?_⟩
    have h := hk l n p hp 0 le_rfl
    rwa [norm_iteratedFDeriv_zero] at h
  choose C hC k hk using hb
  set M := x.coefficients.residualBand
  refine ⟨∑ i : Fin 3, ∑ j ∈ modes M, C i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j,
    ∑ i : Fin 3, ∑ j ∈ modes M, k i j, fun l n p hp θ i ↦ ?_⟩
  have hε : 0 ≤ ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (ChartScales.epsilon_pos _ n).le _
  have hS := BaseContextAssembly.one_le_slowScale n
  have hsupp : ((x.coefficients.blocks l).velocity n i).support ⊆ modes M := fun j hj ↦
    mem_modes ((H.bands.velocityPressure l).1 n i j hj)
  -- Each harmonic is below the common bound with its own constant.
  have hterm : ∀ j ∈ modes M, ‖(x.coefficients.blocks l).velocity n i j p‖ ≤
      C i j * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
        BaseContextAssembly.slowScale n ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) := by
    intro j hj
    have hkle : k i j ≤ ∑ i : Fin 3, ∑ j ∈ modes M, k i j :=
      (Finset.single_le_sum (f := fun j ↦ k i j) (fun _ _ ↦ Nat.zero_le _) hj).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j ∈ modes M, k i j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
    exact (hk i j l n p hp).trans (bound_mono (hC i j) le_rfl hε hS hkle)
  have hCi : ∑ j ∈ modes M, C i j ≤ ∑ i : Fin 3, ∑ j ∈ modes M, C i j :=
    Finset.single_le_sum (f := fun i ↦ ∑ j ∈ modes M, C i j)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j) (Finset.mem_univ i)
  calc
    |(x.coefficients.blocks l).oscillation n (p, θ) i| ≤
        ‖HarmonicFields.field ((x.coefficients.blocks l).velocity n i)
          ((x.coefficients.blocks l).frequency n) ((x.coefficients.blocks l).phase n)
          ((x.coefficients.blocks l).angularFrequency n) (p, θ)‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ∑ j ∈ modes M, ‖(x.coefficients.blocks l).velocity n i j p‖ :=
      ResidualOscillation.norm_field_le _ _ _ _ hsupp p θ
    _ ≤ ∑ j ∈ modes M, C i j * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
        BaseContextAssembly.slowScale n ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) :=
      Finset.sum_le_sum hterm
    _ = (∑ j ∈ modes M, C i j) * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
        BaseContextAssembly.slowScale n ^ (∑ i : Fin 3, ∑ j ∈ modes M, k i j) := by
      simp only [Finset.sum_mul]
    _ ≤ _ := bound_mono (Finset.sum_nonneg fun j _ ↦ hC i j) hCi hε hS le_rfl

/-! ### The oscillation of the state -/

/-- **The oscillation of a cycle state.** For a cycle state with the invariant, with `N0` at or
above the geometric threshold, there are `A ≥ 0` and `d` (those of `exists_block_bound`) such
that for every band `n`, every point `p` of the strip of the chart, every angle `θ` and every
component `i`, `|x.state.oscillation n (p, θ) i| ≤ A ε_n^(1/2) (max 1 S_n)^d`.

Why it matters: the wave part of a later stage has the bound of one stored block; no factor for
the number of labels enters. Proof idea: the oscillation is the sum of the stored blocks over the
active labels (`CycleRepresentation.velocity`); a block that is not zero at a strip point puts
the point in the carrier of its label (`mem_labelCarrier`), and the carriers of distinct labels
are disjoint on the strip (`ResidualOscillation.notMem_labelCarrier`). -/
theorem abs_oscillation_le (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ (n : ℕ) (p : Point), p ∈ strip.domain → ∀ (θ : ℝ) (i : Fin 3),
      |x.state.oscillation n (p, θ) i| ≤
        A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d := by
  obtain ⟨A, hA, d, hb⟩ := exists_block_bound H
  refine ⟨A, hA, d, fun n p hp θ i ↦ ?_⟩
  rw [H.representation.velocity n (p, θ) i]
  refine abs_sum_le_of_single _ _ (WaveSize.waveRatio_nonneg (h := SelectedPrimary.h) hA d n)
    (fun a _ b _ hab ha ↦ ?_) (fun a _ ↦ hb a n p hp θ i)
  rw [block_eq_zero H b n (SelectedInitialization.geometry.strip_subset hp)
    (ResidualOscillation.notMem_labelCarrier hN hab hp
      (mem_labelCarrier H a n hp θ fun h0 ↦ ha (by rw [h0]; rfl))) θ]
  rfl

/-- The oscillation of the state of stage zero is the seed oscillation of the module `WaveSize`:
the mean updates of the initialization do not change the oscillation
(`SelectedInitialization.initialState_oscillation`). So at `j = 0` the oscillation statements of
this file are about the field of `WaveSize.abs_seed_oscillation_le_base`. This does not identify
the whole perturbation of stage zero with the seed oscillation.

Why it matters: it joins the statements for stage `j` at `j = 0` to the statements of the modules
`WaveSize`, `Law` and `Lower` for the seed oscillation. Proof idea: this is
`SelectedInitialization.initialState_oscillation`. -/
@[answers precision : construction]
theorem state_zero_oscillation (B N0 : ℕ) :
    (SelectedCyclePreservation.state B N0 0).state.oscillation =
      (SelectedInitialCoherence.seed B N0).oscillation :=
  SelectedInitialization.initialState_oscillation B N0

/-! ### The base flow where the waves are active -/

/-- **The swirl of the base flow at a point of the cell of a label.** Let `N0` be at or above the
geometric threshold, `p` a strip point of the chart of band `n` and `L` a label of band `m`. If
the slow point of `p` in the chart of band `m` lies in the cell of `L` (its carrier in the
prepared geometry), then `1 / (32 M³) ≤ |base.angular n p|`, with `M` the constant of the
prepared geometry.

Why it matters: above the geometric threshold the floor needs the cell only; the carriers of the
labels and the points where their masks are not zero lie in cells. Proof idea: on the cell the
similarity coordinate lies in `(1/4, 4)`
(`SelectedCarrierGeometry.positive_chart_bounds_of_mem_carrier`), so the physical scale of `p` is
within the factor `4` of `Q_m`; this is the hypothesis on the scale of
`WaveSize.abs_base_angular_ge_of_window`. -/
theorem abs_base_angular_ge_of_cell (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (L : SelectedPrimary.Label B N0) (n : ℕ) {p : Point} (hp : p ∈ strip.domain)
    (hcar : SelectedPrimaryCovariance.nativePoint n p L ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier L) :
    1 / (32 * (SelectedPrimary.choice B N0).prepared.M ^ 3) ≤
      |(SelectedPrimary.commonContext B).base.angular n p| := by
  have hq := (SelectedCarrierGeometry.positive_chart_bounds_of_mem_carrier hN L hcar).2.2.2.2.1
  have he := SelectedPrimaryCovariance.nativePoint_scale n
    (SelectedInitialization.strip_time p hp) L
  change ChartScales.Q (BaseChartJets.cellBand L) *
    SimilarityHomogeneity.chartQ SelectedPrimary.h
      (SelectedPrimaryCovariance.nativePoint n p L) = SelectedPrimary.physicalScale n p at he
  have hQ := ChartScales.Q_pos (BaseChartJets.cellBand L)
  have hlo : ChartScales.Q (BaseChartJets.cellBand L) / 4 <
      SelectedPrimary.physicalScale n p := by
    rw [← he]
    nlinarith [hq.1]
  have hhi : SelectedPrimary.physicalScale n p <
      4 * ChartScales.Q (BaseChartJets.cellBand L) := by
    rw [← he]
    nlinarith [hq.2]
  exact WaveSize.abs_base_angular_ge_of_window L n hp hcar
    (logCoordinate_in_broad_band hlo hhi).2.le

/-- **The swirl of the base flow on the carrier of a label.** For `N0` at or above the geometric
threshold, at a strip point `p` of the chart of band `n` in the carrier of a label,
`1 / (32 M³) ≤ |base.angular n p|`, with `M` the constant of the prepared geometry.

Why it matters: the carriers of the labels are where the waves of every stage live. Proof idea:
the slow point of a carrier point lies in the cell of the label
(`SelectedCarrierGeometry.labelCarrier_in_cell`), so `abs_base_angular_ge_of_cell` applies. -/
theorem abs_base_angular_ge_of_carrier (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (n : ℕ) {p : Point} (hp : p ∈ strip.domain) (hc : p ∈ labelCarrier l n) :
    1 / (32 * (SelectedPrimary.choice B N0).prepared.M ^ 3) ≤
      |(SelectedPrimary.commonContext B).base.angular n p| :=
  abs_base_angular_ge_of_cell hN l.1 n hp
    (SelectedCarrierGeometry.labelCarrier_in_cell (l.2, l.1) n
      (SelectedInitialization.strip_time p hp) hc)

/-- **The swirl of the base flow where a stored block is active.** For a cycle state with the
invariant and `N0` at or above the geometric threshold: if the stored block of a label has
nonzero oscillation at a strip point `p` of the chart of band `n`, at some angle, then
`1 / (32 M³) ≤ |base.angular n p|`.

Why it matters: it is the floor at the points where one wave of a later stage is active. Proof
idea: such a point lies in the carrier of the label (`mem_labelCarrier`), and
`abs_base_angular_ge_of_carrier` applies. -/
theorem abs_base_angular_ge_of_block (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (l : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ strip.domain) (θ : ℝ)
    (hv : (x.coefficients.blocks l).oscillation n (p, θ) ≠ 0) :
    1 / (32 * (SelectedPrimary.choice B N0).prepared.M ^ 3) ≤
      |(SelectedPrimary.commonContext B).base.angular n p| :=
  abs_base_angular_ge_of_carrier hN l n hp (mem_labelCarrier H l n hp θ hv)

/-- **The swirl of the base flow where the oscillation of the state is active.** For a cycle
state with the invariant and `N0` at or above the geometric threshold: if the oscillation of the
state is not zero at a strip point `p` of the chart of band `n`, at some angle, then
`1 / (32 M³) ≤ |base.angular n p|`.

Why it matters: it lets the oscillation of the state be divided by the base swirl wherever it is
not zero (`exists_isWaveBound`). Proof idea: the oscillation is the sum of the stored blocks, so
some stored block is not zero there, and `abs_base_angular_ge_of_block` applies. -/
theorem abs_base_angular_ge_of_oscillation (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (n : ℕ) {p : Point}
    (hp : p ∈ strip.domain) (θ : ℝ) (hv : x.state.oscillation n (p, θ) ≠ 0) :
    1 / (32 * (SelectedPrimary.choice B N0).prepared.M ^ 3) ≤
      |(SelectedPrimary.commonContext B).base.angular n p| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hsum : x.state.oscillation n (p, θ) i ≠ 0 := hi
  rw [H.representation.velocity n (p, θ) i] at hsum
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact abs_base_angular_ge_of_block H hN l n hp θ fun h0 ↦ hl (by rw [h0]; rfl)

/-- **The swirl of the base flow on the strip of a band above the threshold.** For `N0` at or
above the geometric threshold, in every band `n ≥ N + 1`, with `N` the band threshold of the
prepared geometry, at every strip point `p` of the chart of band `n`:
`1 / (32 M³) ≤ |base.angular n p|`.

Why it matters: in these bands the base swirl has its floor on the whole strip, so a field that
is not supported on the carriers of the labels, such as a mean correction, can be compared with
it. Proof idea: some label has a nonzero mask at the slow point of `p`
(`ResidualOscillation.exists_label_mask`: the squares of the masks sum to one), so that point
lies in the cell of the label, and `abs_base_angular_ge_of_cell` applies. -/
@[answers precision : construction]
theorem abs_base_angular_ge (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {n : ℕ}
    (hn : (SelectedPrimary.choice B N0).prepared.N + 1 ≤ n) {p : Point}
    (hp : p ∈ strip.domain) :
    1 / (32 * (SelectedPrimary.choice B N0).prepared.M ^ 3) ≤
      |(SelectedPrimary.commonContext B).base.angular n p| := by
  obtain ⟨L, -, hL⟩ := ResidualOscillation.exists_label_mask hn hp
  have hm : SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n p L) ≠ 0 :=
    abs_pos.1 ((Real.sqrt_pos.2 (by norm_num)).trans_le hL)
  exact abs_base_angular_ge_of_cell hN L n hp
    (SelectedGaussianCoverage.slowMaskCore_inside SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared L
      (SelectedPrimary.spatialMask_native_support L _ hm)
      (SelectedPrimaryCovariance.nativePoint_time n (SelectedInitialization.strip_time p hp) L))

/-! ### The waves against the base flow -/

/-- **A wave bound for the oscillation of a cycle state.** For a cycle state `x` with the
invariant, with `N0` at or above the geometric threshold, there are `K` and `d` with
`WaveSize.IsWaveBound B x.state.oscillation K d`: `K ≥ 0`, and at every strip point `p` of the
chart of every band `n`, for every angle and every component, the oscillation of the state is at
most `K ε_n^(1/2) (max 1 S_n)^d |base.angular n p|`. One may take `K = 32 M³ A` with the
constants `A`, `d` of `abs_oscillation_le`; they are not computed.

Why it matters: `WaveSize.IsWaveBound` is the hypothesis of the theorems of the module `Law`.
Proof idea: `abs_oscillation_le` divided by `abs_base_angular_ge_of_oscillation`; where the
oscillation is zero the left side is zero. -/
theorem exists_isWaveBound (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ (K : ℝ) (d : ℕ), IsWaveBound B x.state.oscillation K d := by
  obtain ⟨A, hA, d, hb⟩ := abs_oscillation_le H hN
  have hM0 : 0 < (SelectedPrimary.choice B N0).prepared.M :=
    zero_lt_one.trans_le (SelectedPrimary.choice B N0).prepared.one_le_M
  have hc : 0 < 32 * (SelectedPrimary.choice B N0).prepared.M ^ 3 := by positivity
  refine ⟨32 * (SelectedPrimary.choice B N0).prepared.M ^ 3 * A, d, by positivity,
    fun n p hp θ i ↦ ?_⟩
  refine (abs_le_mul_of_floor hc (hb n p hp θ i) fun hv ↦
    abs_base_angular_ge_of_oscillation H hN n hp θ fun h0 ↦ hv (by rw [h0]; rfl)).trans
    (le_of_eq ?_)
  unfold waveRatio
  ring

/-- **The waves of every stage against the base flow.** Let `N0` be at or above the geometric
threshold. For every stage `j` there are `K` and `d` with
`WaveSize.IsWaveBound B (SelectedCyclePreservation.state B N0 j).state.oscillation K d`: the
oscillation of the state after `j` correction cycles, that is, the primary waves and the wave
corrections of the first `j` cycles, is at most `K ε_n^(1/2) (max 1 S_n)^d` times the absolute
azimuthal component of the base flow, at every strip point of the chart of every band `n`, for
every angle and every component. `K` and `d` come from existence statements, are not computed
and depend on the stage `j` (and on `B` and `N0`); no bound uniform in `j` is stated.

Why it matters: the rounding statements and the precision law of the module `Law` hold for the
waves of every stage of the iteration, not only for the seed. Proof idea: `exists_isWaveBound`
with the invariant of stage `j` (`StageOscillation.stage_invariant`). -/
@[answers precision : construction]
theorem exists_isWaveBound_stage (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (j : ℕ) :
    ∃ (K : ℝ) (d : ℕ),
      IsWaveBound B (SelectedCyclePreservation.state B N0 j).state.oscillation K d :=
  exists_isWaveBound (StageOscillation.stage_invariant hN j) hN

/-! ### The mean corrections and the perturbation of the base flow -/

/-- A mean class of order `α` on the strip is bounded by `A ε_n^α (max 1 S_n)^d` at every strip
point, with one `A ≥ 0` and one `d` for all bands: the edge weight `ζ` absorbs the inverse powers
of the edge distance. -/
private theorem exists_meanClass_bound {α : ℝ} {f : ℕ → Point → ℝ}
    (hf : WeightedClasses.MeanClass SelectedInitialization.geometry.strip α f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ (n : ℕ) (p : Point), p ∈ strip.domain →
      |f n p| ≤ A * ChartScales.epsilon SelectedPrimary.h n ^ α *
        BaseContextAssembly.slowScale n ^ d := by
  obtain ⟨cL, cR, L, ρ, hflat⟩ := InitialPhysicalData.strip_flat_geometry
  obtain ⟨A, hA, d, hb⟩ := PhysicalClassBounds.UniformClass.edge_absorbed
    (s := SelectedInitialization.geometry.strip) hflat one_pos
    (UniformPrimaryWeights.class_of_single (ι := Unit) hf)
    (fun _ _ _ _ ↦ by rw [Real.rpow_one]) 0
  refine ⟨A, hA, d, fun n p hp ↦ ?_⟩
  have h := hb () n p hp 0 le_rfl
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h

/-- **The mean corrections of a cycle state.** For a cycle state with the invariant there are
`A ≥ 0` and `d` such that for every band `n` and every point `p` of the strip of the chart, the
radial mean correction is at most `A ε_n^(19/10) (max 1 S_n)^d` and the azimuthal and the axial
mean corrections are at most `A ε_n^(9/10) (max 1 S_n)^d`. `A` and `d` are not computed.

Why it matters: the upper bound for the mean corrections carries a higher power of `ε_n` than
the one for the waves, `9/10` against `1/2`. Proof idea: the cumulative mean classes of the
invariant (`cumulative`) have the weight `ζ`, so `UniformClass.edge_absorbed` bounds each
component on the strip; the three constants and the three degrees are added. -/
@[answers precision : family]
theorem exists_mean_bound (H : Invariant σ x) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ (n : ℕ) (p : Point), p ∈ strip.domain →
      |x.state.mean.radial n p| ≤
          A * ChartScales.epsilon SelectedPrimary.h n ^ (19 / 10 : ℝ) *
            BaseContextAssembly.slowScale n ^ d ∧
        |x.state.mean.angular n p| ≤
          A * ChartScales.epsilon SelectedPrimary.h n ^ (9 / 10 : ℝ) *
            BaseContextAssembly.slowScale n ^ d ∧
        |x.state.mean.axial n p| ≤
          A * ChartScales.epsilon SelectedPrimary.h n ^ (9 / 10 : ℝ) *
            BaseContextAssembly.slowScale n ^ d := by
  obtain ⟨A₀, hA₀, d₀, h₀⟩ := exists_meanClass_bound H.cumulative.velocity.radial
  obtain ⟨A₁, hA₁, d₁, h₁⟩ := exists_meanClass_bound H.cumulative.velocity.angular
  obtain ⟨A₂, hA₂, d₂, h₂⟩ := exists_meanClass_bound H.cumulative.velocity.axial
  refine ⟨A₀ + A₁ + A₂, by positivity, d₀ + d₁ + d₂, fun n p hp ↦ ?_⟩
  have hε := ChartScales.epsilon_pos SelectedPrimary.h n
  have hS := BaseContextAssembly.one_le_slowScale n
  exact ⟨(h₀ n p hp).trans
      (bound_mono hA₀ (by linarith) (Real.rpow_nonneg hε.le _) hS (by omega)),
    (h₁ n p hp).trans (bound_mono hA₁ (by linarith) (Real.rpow_nonneg hε.le _) hS (by omega)),
    (h₂ n p hp).trans (bound_mono hA₂ (by linarith) (Real.rpow_nonneg hε.le _) hS (by omega))⟩

/-- **The perturbation of the base flow in a cycle state.** For a cycle state with the invariant,
with `N0` at or above the geometric threshold, there are `A ≥ 0` and `d` such that for every band
`n`, every point `p` of the strip of the chart, every angle `θ` and every component `i`, the
perturbation of the base flow, the mean correction plus the oscillation
(`LiftedMeanResidual.perturbation`), is at most `A ε_n^(1/2) (max 1 S_n)^d`. One may take the
sums of the constants and of the degrees of `exists_mean_bound` and `abs_oscillation_le`.

Why it matters: the velocity of the state in the chart is the base flow plus this field
(`LiftedMeanResidual.totalVelocity_eq`), so this bounds the mean velocity correction plus the
oscillation stored in this cycle state. Proof idea: the triangle inequality, with
`ε_n^(9/10) ≤ ε_n^(1/2)` and `ε_n^(19/10) ≤ ε_n^(1/2)` because `ε_n ≤ 1`. -/
theorem exists_perturbation_bound (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ (n : ℕ) (p : Point), p ∈ strip.domain → ∀ (θ : ℝ) (i : Fin 3),
      |LiftedMeanResidual.perturbation x.state n (p, θ) i| ≤
        A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d := by
  obtain ⟨A, hA, d, hw⟩ := abs_oscillation_le H hN
  obtain ⟨A', hA', d', hm⟩ := exists_mean_bound H
  refine ⟨A' + A, add_nonneg hA' hA, d' + d, fun n p hp θ i ↦ ?_⟩
  have hε := ChartScales.epsilon_pos SelectedPrimary.h n
  have hε1 := ChartScales.epsilon_le_one SelectedPrimary.h
    SelectedPrimary.outgoing.data.h_pos.le n
  have hS := BaseContextAssembly.one_le_slowScale n
  have h := hm n p hp
  fin_cases i
  · change |x.state.mean.radial n p + x.state.oscillation n (p, θ) 0| ≤ _
    exact abs_add_le_bound hA hA' (Real.rpow_nonneg hε.le _)
      (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)) hS h.1 (hw n p hp θ 0)
  · change |x.state.mean.angular n p + x.state.oscillation n (p, θ) 1| ≤ _
    exact abs_add_le_bound hA hA' (Real.rpow_nonneg hε.le _)
      (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)) hS h.2.1 (hw n p hp θ 1)
  · change |x.state.mean.axial n p + x.state.oscillation n (p, θ) 2| ≤ _
    exact abs_add_le_bound hA hA' (Real.rpow_nonneg hε.le _)
      (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)) hS h.2.2 (hw n p hp θ 2)

/-- **The perturbation against the base flow, where the base swirl has its floor.** For a cycle
state with the invariant, with `N0` at or above the geometric threshold, there are `K ≥ 0` and
`d` such that at every strip point `p` of the chart of every band `n` with
`1 / (32 M³) ≤ |base.angular n p|`, for every angle `θ` and every component `i`, the perturbation
of the base flow (mean correction plus oscillation) is at most
`WaveSize.waveRatio h K d n = K ε_n^(1/2) (max 1 S_n)^d` times `|base.angular n p|`. One may take
`K = 32 M³ A` with the constants `A`, `d` of `exists_perturbation_bound`.

Why it matters: this is the inequality of `WaveSize.IsWaveBound` for everything that the
construction adds to the base flow, at the points where the floor is known. The hypothesis on
the base component holds in every band `n ≥ N + 1` (`abs_base_angular_ge`), and in every band on
the carriers of the labels and where the oscillation of the state is not zero
(`abs_base_angular_ge_of_carrier`, `abs_base_angular_ge_of_oscillation`). Proof idea:
`exists_perturbation_bound` divided by the floor. -/
theorem exists_perturbation_le_base (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ (n : ℕ) (p : Point), p ∈ strip.domain →
      1 / (32 * (SelectedPrimary.choice B N0).prepared.M ^ 3) ≤
        |(SelectedPrimary.commonContext B).base.angular n p| →
      ∀ (θ : ℝ) (i : Fin 3),
      |LiftedMeanResidual.perturbation x.state n (p, θ) i| ≤
        waveRatio SelectedPrimary.h K d n *
          |(SelectedPrimary.commonContext B).base.angular n p| := by
  obtain ⟨A, hA, d, hb⟩ := exists_perturbation_bound H hN
  have hM0 : 0 < (SelectedPrimary.choice B N0).prepared.M :=
    zero_lt_one.trans_le (SelectedPrimary.choice B N0).prepared.one_le_M
  have hc : 0 < 32 * (SelectedPrimary.choice B N0).prepared.M ^ 3 := by positivity
  refine ⟨32 * (SelectedPrimary.choice B N0).prepared.M ^ 3 * A, by positivity, d,
    fun n p hp hfloor θ i ↦ ?_⟩
  refine (abs_le_mul_of_floor hc (hb n p hp θ i) fun _ ↦ hfloor).trans (le_of_eq ?_)
  unfold waveRatio
  ring

/-- **The perturbation of every stage against the base flow, above the band threshold.** Let
`N0` be at or above the geometric threshold. For every stage `j` there are `K ≥ 0` and `d` such
that in every band `n ≥ N + 1`, with `N` the band threshold of the prepared geometry, at every
strip point `p` of the chart of band `n`, for every angle and every component, the perturbation
of the base flow in the state after `j` correction cycles (its mean corrections plus its
oscillation) is at most `K ε_n^(1/2) (max 1 S_n)^d` times `|base.angular n p|`. `K` and `d` are
not computed and depend on the stage `j`. This theorem gives no conclusion for `n ≤ N`; the
absolute bound `exists_perturbation_bound` still applies there, and the relative bound applies
wherever the floor of `exists_perturbation_le_base` holds.

Why it matters: in the bands above the threshold, the mean velocity correction plus the
oscillation stored in the state of stage `j` obeys the inequality of the waves against the base
swirl. Proof idea:
`exists_perturbation_le_base` with the invariant of stage `j` and `abs_base_angular_ge`. -/
@[answers precision : construction]
theorem exists_perturbation_le_base_stage
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ n : ℕ, (SelectedPrimary.choice B N0).prepared.N + 1 ≤ n →
      ∀ p : Point, p ∈ strip.domain → ∀ (θ : ℝ) (i : Fin 3),
      |LiftedMeanResidual.perturbation (SelectedCyclePreservation.state B N0 j).state n
          (p, θ) i| ≤
        waveRatio SelectedPrimary.h K d n *
          |(SelectedPrimary.commonContext B).base.angular n p| := by
  obtain ⟨K, hK, d, h⟩ := exists_perturbation_le_base (StageOscillation.stage_invariant hN j) hN
  exact ⟨K, hK, d, fun n hn p hp ↦ h n p hp (abs_base_angular_ge hN hn hp)⟩

/-! ### What a format stores of the velocity of stage `j` -/

section Rounding

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq

/-- **What a format stores of the velocity of stage `j`.** Let `N0` be at or above the geometric
threshold. For every stage `j` there are `K ≥ 0` and `d` such that for every radix `β`, every
format with at most `p ≥ 0` digits, every round-to-nearest rule and every band `n ≥ N + 1` (`N`
the band threshold of the prepared geometry) with `K ε_n^(1/2) (max 1 S_n)^d < β^(-p) / 2`: at
every strip point `q` of the chart of band `n`, for every angle `θ` and every real factor `c`,
`Absorbed` holds for `c · base.angular n q` and `c` times the azimuthal component of the
perturbation of the state after `j` correction cycles (its mean corrections plus its waves). The
sum of the two numbers is `c` times the azimuthal component of the velocity of that state in the
chart (`LiftedMeanResidual.totalVelocity_eq`). So, with `b = c · base.angular n q`, the rounded
azimuthal velocity lies between the downward and the upward rounding of `b`, differs from every
rounding of `b` by a monotone rule by at most `ulp β fexp b` (the unit in the last place of the
unrounded base value), and equals `b` when `b` is a number of the format. `K` and `d` are not
computed and depend on `j`. The statement is about one rounding of the chart component, at a
band where the ratio test holds; it certifies no numerical precision for a given band.

Why it matters: this is the statement "the stored velocity is the stored base velocity up to one
unit in the last place" for the mean velocity correction plus the oscillation of stage `j`, not
only for the waves. Proof idea: `absorbed_of_ratio` with the inequality of
`exists_perturbation_le_base_stage`; the factor `c` multiplies both sides. -/
@[answers precision : construction]
theorem exists_absorbed_perturbation_stage
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ (β : Numerics.Radix) (fexp : ℤ → ℤ) [ValidExp fexp] (p : ℤ),
      0 ≤ p → (∀ e, e - p ≤ fexp e) → ∀ (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ),
      (SelectedPrimary.choice B N0).prepared.N + 1 ≤ n →
      waveRatio SelectedPrimary.h K d n < bpow β (-p) / 2 →
      ∀ q : Point, q ∈ strip.domain → ∀ θ c : ℝ,
        Absorbed β fexp rnd (c * (SelectedPrimary.commonContext B).base.angular n q)
          (c * LiftedMeanResidual.perturbation (SelectedCyclePreservation.state B N0 j).state n
            (q, θ) 1) := by
  obtain ⟨K, hK, d, h⟩ := exists_perturbation_le_base_stage (B := B) hN j
  refine ⟨K, hK, d, fun β fexp _ p hp hfexp rnd _ n hn hR q hq θ c ↦ ?_⟩
  refine absorbed_of_ratio hp hfexp rnd hR ?_
  rw [abs_mul, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h n hn q hq θ 1) (abs_nonneg c)

end Rounding

end NavierStokes.Precision.StageSize
