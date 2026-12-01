/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Actual.Initial.Excluded
import NavierStokes.Robustness.SeedLowerBound
import Questions.NavierStokes

/-!
# A lower bound for the Gaussian cutoff error of stage zero, in native coordinates

## Motivation

Question `force` (Hou's second question; thought experiment `no-force`): how large is the term
that the time cutoff of a wave leaves in the residual of the construction? The stage-zero state
of the correction iteration stores, for every label and column, the error that the time cutoff
`ψ` of (6.16) leaves in the pulse equation: the fast derivative of `ψ` times the uncut pulse
(Section 7.4, (7.40)). This module bounds one component of that stored error from below at a
point. It is the first step of the lower bounds `exp (-C n²)` for the residual of every stage
(`NavierStokes.StageOscillation`) and for the force of a flow (`NavierStokes.StageWindow`).

## The idea

The stored error is the derivative `ψ'` of the cutoff times the pulse, and the pulse is an
amplitude times a normalized pulse. The amplitude is the square root of the small parameter of
the band, times the square root of a covariance weight, times a mask and a transverse cutoff.
The covariance bounds of the construction bound the weight from below. The normalized pulse
solves a linear equation in its own time and starts in the growing direction; for the labels of
large bands its first component stays above a fixed multiple of its reference envelope `P` on
the whole slot. In the middle two thirds of the slot, at profile radii strictly between the two
edge radii, the outer cutoff of the pulse equals one and the edge extension is trivial, so there
the stored error is exactly `ψ'` times the pulse. The product of the lower bounds for the
amplitude and for the pulse, times `|ψ'|`, is the statement. The mask, the transverse cutoff,
the weight and the envelope stay as factors.

In native coordinates (slow point `p`, transverse coordinate `ξ`, pulse clock `v`) the stored
error is
`SelectedInitialExcluded.nativeGaussian l (p, (ξ, v)) = ∂_v ψ · complexify (attached raw velocity)`.
At a native point with `|v / ell - 1/2| ≤ 1/3`, under the conditions of
`norm_nativeGaussian_zero_ge` on the label and on the slow point, the modulus of its component of
index zero is at least `|ψ'(v)|` times `amplitudeFloor · |mask · cutoff|` (a lower bound of the
amplitude of the label) times `pulseFactor · P(v)`.

## Main results

* **definition** `NavierStokes.GaussianError.LargeLabel`: `LargeLabel B N0 L` is the band
  condition `2 coneConstant (eigenGap (1/M) u) (modalConstant M u) ≤ n²` on the band `n` of the
  label `L`, with `M`, `u` the constants of the prepared geometry. It holds from some band on
  (`NavierStokes.GaussianError.exists_largeLabel`).
* **definition** `NavierStokes.GaussianError.pulseFactor`:
  `pulseFactor B N0 = primaryLower (modalConstant M u) (dampingConstant M) (2 r₀ T_g)`, the
  constant `c` of `c P ≤ x`.
* **definition** `NavierStokes.GaussianError.amplitudeFloor`:
  `amplitudeFloor B N0 L p = √ε √(inverseLower √S ζ(p))`, the lower bound of the amplitude of the
  label at the slow point `p`, without the mask; `ε = Q^h` and `S = n²` at the band of `L`,
  `ζ = PrimaryTargetBounds.movingWeight` and `inverseLower` the constant of the chosen covariance
  bounds.
* **construction** `NavierStokes.GaussianError.normalizedPulse_ge_envelope`: for every label of
  the selected construction with `LargeLabel`, both columns, every point of the chart carrier and
  every normalized slot time `θ ∈ [0, 1]`, the first component of the normalized pulse is at
  least `pulseFactor` times the reference envelope.
* **construction** `NavierStokes.GaussianError.fderiv_gaussian`: the derivative of the Gaussian
  cutoff of a label in the clock direction is the derivative of the slot cutoff `ψ` at the clock.
* **construction** `NavierStokes.GaussianError.amplitude_ge`: at a slow point of the positive
  reference set in the carrier of `L`, the amplitude with mask value `m` is at least
  `amplitudeFloor · |m|` in absolute value.
* **construction** `NavierStokes.GaussianError.abs_rawVelocity_ge`: for a label with
  `LargeLabel`, a slow point of the positive reference set in the chart carrier of the label and
  a clock in the slot, the first component of the raw velocity is at least
  `amplitudeFloor · |mask · cutoff| · pulseFactor · P(v)` in absolute value.
* **construction** `NavierStokes.GaussianError.attachedRawVelocity_eq`: the attached raw velocity
  is the raw velocity where the profile radius lies strictly between the two edge radii and
  `|v / ell - 1/2| ≤ 1/3`.
* **construction** `NavierStokes.GaussianError.norm_nativeGaussian_zero_ge`: for a label with
  `LargeLabel` and a native point whose slow point lies in the positive reference set and in the
  chart carrier of the label, with profile radius strictly between the two edge radii and
  `|v / ell - 1/2| ≤ 1/3`, `|ψ'(v)| · amplitudeFloor · |mask · cutoff| · pulseFactor · P(v)` is at
  most the modulus of the component of index zero of `nativeGaussian l x`. The left side can
  vanish.
* **construction** `NavierStokes.GaussianError.exp_le_pulseEnvelope`: for every clock `v` with
  `|v - ell/2| ≤ ell/3`, the reference envelope of a signed label satisfies
  `exp (-(u · referenceMaxSlope λ u) ell / 18) ≤ P(v)`.

All statements are for the labels of the selected construction, for every budget `B` and every
requested threshold `N0`.

## Relations

* `normalizedPulse_ge_envelope` is `NavierStokes.SeedLowerBound.family_radialPrimary_ge_envelope`
  for the pulses of the selected construction. `abs_rawVelocity_ge` follows from it and
  `amplitude_ge`. `norm_nativeGaussian_zero_ge` follows from `abs_rawVelocity_ge`,
  `attachedRawVelocity_eq` and `fderiv_gaussian`. `exp_le_pulseEnvelope` is the case `b = 1/3` of
  `NavierStokes.PulseSeed.le_referenceP`. `exists_largeLabel` is
  `NavierStokes.SeedLowerBound.exists_band_threshold` for the constants of the prepared geometry.
* Used later: `NavierStokes.ResidualOscillation.norm_gaussianCoefficient_ge` carries
  `norm_nativeGaussian_zero_ge` to the Gaussian error of the chart residual, and
  `NavierStokes.ResidualOscillation.exp_neg_le_pulseEnvelope` uses `exp_le_pulseEnvelope`. From
  there `NavierStokes.StageOscillation.exists_chart_oscillation_ge` and
  `NavierStokes.StageOscillation.exists_physical_oscillation_ge` reach the residual of every
  stage. `NavierStokes.Precision.Lower.norm_cut_amplitude_ge` uses `abs_rawVelocity_ge` and
  `attachedRawVelocity_eq`. `NavierStokes.Amplification.exists_band_amplification` uses
  `exists_largeLabel`.

## What stays open

These are lower bounds for the component of index zero of the stored Gaussian error of stage zero
in native coordinates.
The mask `spatialMask L p`, the transverse cutoff at `ξ` and the weight `ζ(p)` stay as explicit
factors: no lower bound for them is proved here, so the bounds say nothing at points where one of
them vanishes. They are not lower bounds for the residual of the stage-zero field or for the force
of the constructed flow. The comparison of this term with the other terms of the chart residual
is made in `NavierStokes.StageOscillation` for every stage, with the decomposition of
`NavierStokes.ResidualOscillation`; `NavierStokes.StageWindow` carries the bound to
the force of a flow. The constants `M`, `u`, `inverseLower` and the slot radius exist by choice,
so the bounds are formulas and are not numerically computed.

## Implementation notes

The masks are not known to be nonnegative in the library, so the bounds are stated with absolute
values of the mask factor. The bounds keep the envelope `P(v)` as a factor, because the bounds
of the residual blocks carry the same envelope (`SelectedPrimaryBounds.pulseEnvelope`). No
private declaration of another module is used.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The cutoff `ψ` of (6.16); Lemma 7.4: the bounds (7.21); Proposition 7.5: the amplitudes (7.25);
  Section 7.4: the cutoff residual (7.40).
-/

open NavierStokes.PhaseCalculus (Slow)
open NavierStokes.SelectedSignedGeometry (Native)

noncomputable section

namespace NavierStokes.GaussianError

open Set
open CorrectionInitialization SeedLowerBound
open SelectedPrimaryBounds (SignedLabel pulseEnvelope)
open SelectedInitialExcluded (nativeGaussian)

/-! ## The selected construction -/

section Selected

variable {B N0 : ℕ}

/-- The band condition of the lower bounds for the label `L` of the selected construction:
`2 coneConstant (eigenGap (1/M) u) (modalConstant M u) ≤ n²`, with `n` the band of `L` and `M`,
`u` the constants of the prepared geometry. -/
def LargeLabel (B N0 : ℕ) (L : SelectedPrimary.Label B N0) : Prop :=
  2 * GrowingMode.coneConstant
      (eigenGap (1 / (SelectedPrimary.choice B N0).prepared.M)
        (SelectedPrimary.choice B N0).prepared.u)
      (BasePhaseGeometry.modalConstant (SelectedPrimary.choice B N0).prepared.M
        (SelectedPrimary.choice B N0).prepared.u) ≤
    ChartScales.S (BaseChartJets.cellBand L)

/-- Every label from some band on satisfies the band condition; the band is not computed.

Why it matters: the lower bounds of this file then hold for every label whose band is large
enough.
Proof idea: `SeedLowerBound.exists_band_threshold` for the constants `M`, `u` of the prepared
geometry. -/
theorem exists_largeLabel (B N0 : ℕ) :
    ∃ N : ℕ, ∀ L : SelectedPrimary.Label B N0, N ≤ BaseChartJets.cellBand L →
      LargeLabel B N0 L := by
  obtain ⟨N, hN⟩ := exists_band_threshold (SelectedPrimary.choice B N0).prepared.M
    (SelectedPrimary.choice B N0).prepared.u
  exact ⟨N, fun L hL ↦ hN _ hL⟩

/-- The constant `c` of the lower bound `c P ≤ x` for the pulses of the selected construction:
`primaryLower (modalConstant M u) (dampingConstant M) (2 r₀ T_g) = exp (-(E + 2C) (2 r₀ T_g)) / 2`
with `C = modalConstant M u`, `E = dampingConstant M`, `M` and `u` the constants of the prepared
geometry and `r₀` the slot radius. -/
def pulseFactor (B N0 : ℕ) : ℝ :=
  PrimaryCovarianceBounds.primaryLower
    (BasePhaseGeometry.modalConstant (SelectedPrimary.choice B N0).prepared.M
      (SelectedPrimary.choice B N0).prepared.u)
    (BasePhaseGeometry.dampingConstant (SelectedPrimary.choice B N0).prepared.M)
    (2 * SelectedPrimary.slots.radius * ChartScales.Tg)

/-- The constant `pulseFactor` is positive. -/
theorem pulseFactor_pos (B N0 : ℕ) : 0 < pulseFactor B N0 :=
  PrimaryCovarianceBounds.primaryLower_pos _ _ _

/-- The reference envelope of a signed label is positive. -/
theorem pulseEnvelope_pos (l : SignedLabel B N0) (v : ℝ) : 0 < pulseEnvelope l v :=
  PrimaryPulseBounds.referenceP_pos _ _ _ v

/-- **The pulses of the selected construction relative to their envelopes.** For a label `L` with
`LargeLabel`, both columns `j`, every point `p` of the chart carrier of `L` and every normalized
slot time `θ ∈ [0, 1]`, the first component of the normalized pulse is at least
`pulseFactor · P (ell θ)`, with `P` the reference envelope of `(j, L)` and `ell` its slot length.

Why it matters: one constant bounds the pulse of every label of a large band below by its
envelope. This gives the factor `pulseFactor · P` of the lower bounds of this file.
Proof idea: `SeedLowerBound.family_radialPrimary_ge_envelope` for the family of frames of the
selected construction; the first component of the normalized pulse is the radial component of
the primary pulse (`SeedLowerBound.normalizedPulse_apply_zero`). -/
theorem normalizedPulse_ge_envelope (j : Fin 2) (L : SelectedPrimary.Label B N0) {p : Slow}
    (hp : p ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).carrier L)
    (hlarge : LargeLabel B N0 L) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    pulseFactor B N0 * pulseEnvelope (j, L) ((SelectedPrimary.phases B N0 j).L L * θ) ≤
      PrimaryPulseBounds.normalizedPulse ((SelectedPrimary.phases B N0 j).frame L)
        ((SelectedPrimary.phases B N0 j).lam L) ((SelectedPrimary.phases B N0 j).u L)
        ((SelectedPrimary.phases B N0 j).L L) (p, θ) 0 := by
  let a := (SelectedPrimary.choice B N0).prepared
  let fam := PrimaryGeometryAssembly.family SelectedPrimary.certificate
    SelectedPrimary.modulation a j
  have hh : 0 ≤ SelectedPrimary.h := SelectedPrimary.outgoing.data.h_pos.le
  have hr := SelectedPrimary.slots.radius_pos
  have hlargeBand : ∀ L', BasePhaseGeometry.LargeBand SelectedPrimary.h a.M a.u (fam.band L') :=
    fun L' ↦ a.large _ L'.property
  have hlen := fam.length_pos hr L
  have hA := PrimaryTargetBounds.coefficient_continuous fam hh hr a.one_le_M a.u_pos a.u_le
    a.length_bound a.slot_bound hlargeBand L
  have hv : fam.length L * θ ∈ Icc 0 (fam.length L) :=
    ⟨mul_nonneg hlen.le hθ.1, by nlinarith [hθ.2]⟩
  have hb := family_radialPrimary_ge_envelope fam hh hr a.one_le_M a.u_pos a.u_le
    a.length_bound a.slot_bound hlargeBand L hp hlarge hv
  have he := normalizedPulse_apply_zero (d := fam.frame L) (lam := fam.lam L) (u := a.u) hlen
    _ hA hp hθ
  change _ ≤ PrimaryPulseBounds.normalizedPulse (fam.frame L) (fam.lam L) a.u (fam.length L)
    (p, θ) 0
  rw [he]
  exact hb

/-! ## The Gaussian cutoff and the amplitude -/

/-- **The fast derivative of the Gaussian cutoff.** In native coordinates the derivative of the
Gaussian cutoff of the label `L` in the clock direction is the derivative of the slot cutoff
`ψ = GaussianTailFlat.slotCutoff ell` at the clock, with `ell` the slot length of `L`.

Why it matters: the stored error is this derivative times the pulse, so its size has the factor
`|ψ'(v)|`.
Proof idea: the Gaussian cutoff of a label is the slot cutoff composed with the projection of a
native point to its clock; the chain rule. -/
theorem fderiv_gaussian (L : SelectedPrimary.Label B N0) (x : Native) :
    fderiv ℝ (SelectedPrimary.gaussian L) x (0, (0, 1)) =
      deriv (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L L)) x.2.2 := by
  have hψ : HasDerivAt (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L L))
      (deriv (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L L)) x.2.2) x.2.2 :=
    (((GaussianTailFlat.slotCutoff_contDiff _).differentiable (by simp)) x.2.2).hasDerivAt
  have hπ : HasFDerivAt (fun y : Native ↦ y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Slow Plane)) x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Slow Plane)).hasFDerivAt
  have hfun : SelectedPrimary.gaussian L =
      GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L L) ∘
        fun y : Native ↦ y.2.2 := rfl
  rw [hfun, (hψ.comp_hasFDerivAt x hπ).fderiv]
  simp

/-- The lower bound of the amplitude of the label `L` at the slow point `p`, without the mask:
`√ε √(inverseLower √S ζ(p))`, with `ε = Q^h` and `S = n²` at the band `n` of `L`,
`ζ = PrimaryTargetBounds.movingWeight` and `inverseLower` the constant of the chosen covariance
bounds. -/
def amplitudeFloor (B N0 : ℕ) (L : SelectedPrimary.Label B N0) (p : Slow) : ℝ :=
  Real.sqrt (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand L)) *
    Real.sqrt ((SelectedPrimary.choice B N0).inverseLower *
      Real.sqrt (ChartScales.S (BaseChartJets.cellBand L)) *
      PrimaryTargetBounds.movingWeight SelectedPrimary.nominal p)

/-- The amplitude floor is nonnegative. -/
theorem amplitudeFloor_nonneg (L : SelectedPrimary.Label B N0) (p : Slow) :
    0 ≤ amplitudeFloor B N0 L p :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- **The amplitude from below.** At a slow point `p` of the positive part of the reference set
that lies in the chart carrier of `L`, the amplitude of column `j` with mask value `m` is at least
`amplitudeFloor · |m|` in absolute value, for every real `m`.

Why it matters: this is the amplitude of a wave from below, in terms of the weight `ζ(p)` and of
the mask value. It gives the factor `amplitudeFloor · |m|` of the lower bounds of this file.
Proof idea: the amplitude is `√ε · √w · m` with `w` the covariance weight of the column, and the
covariance bounds of the selected construction give `inverseLower √S ζ(p) ≤ w`. -/
theorem amplitude_ge (j : Fin 2) (L : SelectedPrimary.Label B N0) {p : Slow}
    (hp : p ∈ PositiveRepresentatives.positivePart
      (AlignedProfileSpectralCone.referenceSet SelectedPrimary.nominal))
    (hL : p ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).carrier L) (m : ℝ) :
    amplitudeFloor B N0 L p * |m| ≤
      |PartitionedCovariance.amplitude
        (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand L)) m
        (SelectedPrimary.covariance B N0 L p)
        (fun k ↦ PrimaryTargetBounds.leadingTarget SelectedPrimary.modulation p k) j| := by
  have hw := (SelectedPrimary.covariance_bounds B N0 L p hp hL).weights j
  have hs : Real.sqrt ((SelectedPrimary.choice B N0).inverseLower *
      Real.sqrt (ChartScales.S (BaseChartJets.cellBand L)) *
      PrimaryTargetBounds.movingWeight SelectedPrimary.nominal p) ≤
      Real.sqrt (SmoothCovariance.weights (SelectedPrimary.covariance B N0 L p)
        (fun k ↦ PrimaryTargetBounds.leadingTarget SelectedPrimary.modulation p k) j) :=
    Real.sqrt_le_sqrt hw
  have he : |PartitionedCovariance.amplitude
      (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand L)) m
      (SelectedPrimary.covariance B N0 L p)
      (fun k ↦ PrimaryTargetBounds.leadingTarget SelectedPrimary.modulation p k) j| =
      Real.sqrt (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand L)) *
        Real.sqrt (SmoothCovariance.weights (SelectedPrimary.covariance B N0 L p)
          (fun k ↦ PrimaryTargetBounds.leadingTarget SelectedPrimary.modulation p k) j) * |m| := by
    change |Real.sqrt _ * Real.sqrt _ * m| = _
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [he]
  unfold amplitudeFloor
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
    (abs_nonneg m)

/-- **The raw velocity from below.** Let `L` be a label with `LargeLabel`, `x = (p, (ξ, v))` a
native point with `p` in the positive part of the reference set and in the chart carrier of `L`,
and `v` in the slot `[0, ell]`. Then the first component of the raw velocity of column `j`
satisfies `amplitudeFloor · |mask(p) · cutoff(ξ)| · pulseFactor · P(v) ≤ |rawVelocity j L x 0|`,
with `P` the reference envelope of `(j, L)`.

Why it matters: this is the size of one wave before its time cutoff, from below, with every
factor explicit.
Proof idea: the first component of the raw velocity is the amplitude, with the mask value
`mask(p) · cutoff(ξ)`, times the first component of the normalized pulse. Multiply `amplitude_ge`
and `normalizedPulse_ge_envelope`. -/
theorem abs_rawVelocity_ge (j : Fin 2) (L : SelectedPrimary.Label B N0) {x : Native}
    (hp : x.1 ∈ PositiveRepresentatives.positivePart
      (AlignedProfileSpectralCone.referenceSet SelectedPrimary.nominal))
    (hc : x.1 ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).carrier L)
    (hlarge : LargeLabel B N0 L)
    (hv : x.2.2 ∈ Icc 0 ((SelectedPrimary.phases B N0 0).L L)) :
    amplitudeFloor B N0 L x.1 *
        |SelectedPrimary.spatialMask L x.1 *
          PartitionedCovariance.cutoff SelectedPrimary.slots.radius x.2.1| *
        (pulseFactor B N0 * pulseEnvelope (j, L) x.2.2) ≤
      |SelectedPrimary.rawVelocity j L x 0| := by
  have hell : 0 < (SelectedPrimary.phases B N0 0).L L := (SelectedPrimary.phases B N0 0).L_pos L
  have hθ : x.2.2 / (SelectedPrimary.phases B N0 0).L L ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hv.1 hell.le, (div_le_one hell).2 hv.2⟩
  have hpulse := normalizedPulse_ge_envelope j L hc hlarge hθ
  have hmul : (SelectedPrimary.phases B N0 j).L L *
      (x.2.2 / (SelectedPrimary.phases B N0 0).L L) = x.2.2 :=
    mul_div_cancel₀ x.2.2 hell.ne'
  rw [hmul] at hpulse
  have henv : 0 ≤ pulseFactor B N0 * pulseEnvelope (j, L) x.2.2 :=
    (mul_pos (pulseFactor_pos B N0) (pulseEnvelope_pos (j, L) x.2.2)).le
  have hamp := amplitude_ge j L hp hc
    (SelectedPrimary.spatialMask L x.1 *
      PartitionedCovariance.cutoff SelectedPrimary.slots.radius x.2.1)
  have he : SelectedPrimary.rawVelocity j L x 0 =
      PartitionedCovariance.amplitude
          (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand L))
          (SelectedPrimary.spatialMask L x.1 *
            PartitionedCovariance.cutoff SelectedPrimary.slots.radius x.2.1)
          (SelectedPrimary.covariance B N0 L x.1)
          (fun k ↦ PrimaryTargetBounds.leadingTarget SelectedPrimary.modulation x.1 k) j *
        PrimaryPulseBounds.normalizedPulse ((SelectedPrimary.phases B N0 j).frame L)
          ((SelectedPrimary.phases B N0 j).lam L) ((SelectedPrimary.phases B N0 j).u L)
          ((SelectedPrimary.phases B N0 j).L L)
          (x.1, x.2.2 / (SelectedPrimary.phases B N0 0).L L) 0 := rfl
  rw [he]
  calc
    _ ≤ _ := mul_le_mul hamp (hpulse.trans (le_abs_self _)) henv (abs_nonneg _)
    _ = _ := (abs_mul _ _).symm

/-! ## The stored Gaussian error -/

/-- **Where the attached raw velocity is the raw velocity.** At a native point whose profile
radius lies strictly between the two edge radii of the active band and whose clock satisfies
`|v / ell - 1/2| ≤ 1/3`, the attached raw velocity of column `j` and label `L` equals the raw
velocity: the edge extension and the outer pulse cutoff are both trivial there.

Why it matters: the stored error is defined with the attached raw velocity. On this set the
lower bound `abs_rawVelocity_ge` for the raw velocity applies to it.
Proof idea: inside the two edge radii the edge extension is the outer raw velocity, and the
outer pulse cutoff equals one where `|v / ell - 1/2| ≤ 1/3`. -/
theorem attachedRawVelocity_eq (j : Fin 2) (L : SelectedPrimary.Label B N0) {x : Native}
    (hrad : PrimaryTargetBounds.profileRadius SelectedPrimary.h x.1 ∈
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal))
    (hclock : |x.2.2 / (SelectedPrimary.phases B N0 0).L L - 1 / 2| ≤ 1 / 3) :
    SelectedPrimary.attachedRawVelocity j L x = SelectedPrimary.rawVelocity j L x := by
  have hin : SelectedPrimary.attachedRawVelocity j L x = SelectedPrimary.outerRawVelocity j L x :=
    WaveEdgeExtension.nativeExtension_inside SelectedPrimary.nominal _ hrad
  have hcut : PrimaryCopyBounds.pulseCutoff (SelectedPrimary.pulseCoordinates L x).2 = 1 :=
    PrimaryCopyBounds.pulseCutoff_one hclock
  rw [hin, SelectedPrimary.outerRawVelocity, hcut, one_smul]

/-- **The component of index zero of the Gaussian error from below at a point.** Let
`l = (j, L)` be a signed label with `LargeLabel B N0 L`, and `x = (p, (ξ, v))` a native point with
`p` in the positive part of the reference set and in the chart carrier of `L`, profile radius
strictly between the two edge radii, and `|v / ell - 1/2| ≤ 1/3`. Then
`|ψ'(v)| · amplitudeFloor · |mask(p) · cutoff(ξ)| · pulseFactor · P(v) ≤ ‖nativeGaussian l x 0‖`,
with `ψ` the slot cutoff and `P` the reference envelope of `l`. The left side vanishes where
`ψ'(v)`, the mask, the transverse cutoff or the weight `ζ(p)` vanishes; no lower bound for these
factors is proved here.

Why it matters: this is a lower bound, at one point and for one label, for the term that the
time cutoff of a wave leaves in the residual. The lower bounds for the residual of every stage
(`NavierStokes.StageOscillation.exists_physical_oscillation_ge`) and for the force of a flow
start from it. It is not itself a bound for a residual or for a force.
Proof idea: at such a point the stored error is `ψ'(v)` times the raw velocity
(`attachedRawVelocity_eq`, `fderiv_gaussian`), and `abs_rawVelocity_ge` bounds the raw velocity
from below. -/
@[answers force : construction]
theorem norm_nativeGaussian_zero_ge (l : SignedLabel B N0) {x : Native}
    (hp : x.1 ∈ PositiveRepresentatives.positivePart
      (AlignedProfileSpectralCone.referenceSet SelectedPrimary.nominal))
    (hc : x.1 ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).carrier l.2)
    (hrad : PrimaryTargetBounds.profileRadius SelectedPrimary.h x.1 ∈
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal))
    (hlarge : LargeLabel B N0 l.2)
    (hclock : |x.2.2 / (SelectedPrimary.phases B N0 0).L l.2 - 1 / 2| ≤ 1 / 3) :
    |deriv (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L l.2)) x.2.2| *
        (amplitudeFloor B N0 l.2 x.1 *
          |SelectedPrimary.spatialMask l.2 x.1 *
            PartitionedCovariance.cutoff SelectedPrimary.slots.radius x.2.1| *
          (pulseFactor B N0 * pulseEnvelope l x.2.2)) ≤
      ‖nativeGaussian l x 0‖ := by
  have hell : 0 < (SelectedPrimary.phases B N0 0).L l.2 :=
    (SelectedPrimary.phases B N0 0).L_pos l.2
  have hv : x.2.2 ∈ Icc 0 ((SelectedPrimary.phases B N0 0).L l.2) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hclock
    have h3 : (1 : ℝ) / 6 ≤ x.2.2 / (SelectedPrimary.phases B N0 0).L l.2 := by linarith
    have h4 : x.2.2 / (SelectedPrimary.phases B N0 0).L l.2 ≤ 5 / 6 := by linarith
    have h5 := (le_div_iff₀ hell).1 h3
    have h6 := (div_le_iff₀ hell).1 h4
    constructor <;> nlinarith
  have hraw := abs_rawVelocity_ge l.1 l.2 hp hc hlarge hv
  have h0 : ‖nativeGaussian l x 0‖ =
      |deriv (GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L l.2)) x.2.2| *
        |SelectedPrimary.rawVelocity l.1 l.2 x 0| := by
    simp only [nativeGaussian, Pi.smul_apply, CurlClassBounds.complexify_apply,
      attachedRawVelocity_eq l.1 l.2 hrad hclock, fderiv_gaussian, Complex.real_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [h0]
  exact mul_le_mul_of_nonneg_left hraw (abs_nonneg _)

/-- **The envelope in the switch-on window.** For a signed label `l` with eigenvalue `λ`, schedule
magnitude `u` and slot length `ell`, and every clock `v` with `|v - ell/2| ≤ ell/3`, the
reference envelope satisfies `exp (-(u · referenceMaxSlope λ u) ell / 18) ≤ P(v)`.

Why it matters: the lower bounds of this file keep the envelope `P(v)` as a factor, and this
bounds it from below in the middle two thirds of the slot.
`NavierStokes.ResidualOscillation.exp_neg_le_pulseEnvelope` turns it into a bound in terms of
the band.
Proof idea: `PulseSeed.le_referenceP` with `b = 1/3`. -/
theorem exp_le_pulseEnvelope (l : SignedLabel B N0) {v : ℝ}
    (hv : |v - (SelectedPrimary.phases B N0 l.1).L l.2 / 2| ≤
      (SelectedPrimary.phases B N0 l.1).L l.2 / 3) :
    Real.exp (-((SelectedPrimary.phases B N0 l.1).u l.2 *
        GaussianEnvelope.referenceMaxSlope ((SelectedPrimary.phases B N0 l.1).lam l.2)
          ((SelectedPrimary.phases B N0 l.1).u l.2)) *
        (SelectedPrimary.phases B N0 l.1).L l.2 / 18) ≤ pulseEnvelope l v := by
  have hell : 0 < (SelectedPrimary.phases B N0 l.1).L l.2 :=
    (SelectedPrimary.phases B N0 l.1).L_pos l.2
  have hM := zero_lt_one.trans_le (SelectedPrimary.choice B N0).prepared.one_le_M
  have hlam : 0 < (SelectedPrimary.phases B N0 l.1).lam l.2 :=
    (one_div_pos.2 hM).trans_le (selected_lam_mem B N0 l.1 l.2).1
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have h := PulseSeed.le_referenceP (u := (SelectedPrimary.phases B N0 l.1).u l.2) hlam hell
    (b := 1 / 3) (v := v) ⟨by linarith, by linarith⟩ (by linarith)
  have he : -((SelectedPrimary.phases B N0 l.1).u l.2 *
      GaussianEnvelope.referenceMaxSlope ((SelectedPrimary.phases B N0 l.1).lam l.2)
        ((SelectedPrimary.phases B N0 l.1).u l.2)) * (1 / 3 : ℝ) ^ 2 *
      (SelectedPrimary.phases B N0 l.1).L l.2 / 2 =
      -((SelectedPrimary.phases B N0 l.1).u l.2 *
        GaussianEnvelope.referenceMaxSlope ((SelectedPrimary.phases B N0 l.1).lam l.2)
          ((SelectedPrimary.phases B N0 l.1).u l.2)) *
        (SelectedPrimary.phases B N0 l.1).L l.2 / 18 := by ring
  rw [he] at h
  exact h

end Selected

end NavierStokes.GaussianError
