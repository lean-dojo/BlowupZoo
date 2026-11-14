/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Cycle.Assembly
import NavierStokes.Actual.Current.Particular.Physical
import NavierStokes.Actual.Carrier.PolarCoverage
import NavierStokes.Iteration
import NavierStokes.Actual.Stage.Support
import NavierStokes.Actual.Waves.ValidDyadicBandCover

/-!
# Support of the current-band waves

The refined source carrier lies over the fixed profile annulus, so outside that annulus the
current-band local modes vanish (`current_modes_zero`). The argument uses the profile radius,
the Cartesian radius over the square root of the physical similarity scale, which is continuous
and band independent (`profileRadius`). It never differentiates a polar chart at the axis and
never evaluates a band formula on an excluded dyadic face. `BandAnnulus` records support on the
valid part of each band; it is closed under finite sums and passes to the glued field.

## Main definitions

* `profileRadius`: the band-independent profile radius of a space-time point.
* `BandAnnulus`: a band family vanishes off the profile annulus on the valid part of each band.

## Main results

* `current_modes_zero`: the current-band local modes vanish off the annulus.
* `current_field_active_germs`: the glued field has zero germs off the active annulus.
* `current_field_support`: the glued field has shrinking support.
* `current_field_axisZeroOn`: the glued field vanishes near the axis.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.2: the solution keeps the shell support `Xa ≤ X ≤ Xb` of its source; the proof of
  Proposition 9.9, Step 1: the representatives vanish near the axis.
-/

noncomputable section

namespace NavierStokes.SelectedCurrentWaveSupport

open Set Function Filter ProblemStatement CorrectionInitialization
open scoped Topology BigOperators



/-- The profile radius in physical coordinates, independent of the valid
dyadic chart used to evaluate a wave. -/
noncomputable def profileRadius (h : ℝ) (w : SpaceTime) : ℝ :=
  AnnularEndpoint.radius w / Real.sqrt (PhysicalWaveSum.physicalQ h w)

/-- The profile radius vanishes on the axis. -/
theorem profileRadius_zero_of_axis (h : ℝ) {w : SpaceTime}
    (ha : PhysicalGraphBounds.radialProjection w = 0) : profileRadius h w = 0 := by
  simp [profileRadius, AnnularEndpoint.radius, ha, PolarCharts.radius]

/-- Half the squared profile radius is the similarity variable `X`. -/
private theorem profileRadius_sq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {w : SpaceTime} (ht : w.1 < 1) :
    profileRadius h w ^ 2 / 2 = (SlowBorelBase.cartesianChart h w).2.1 := by
  have hq := PhysicalWaveSum.physicalQ_pos hh hh1 ht
  unfold profileRadius
  rw [div_pow, Real.sq_sqrt hq.le]
  change PolarCharts.radius (PhysicalGraphBounds.radialProjection w) ^ 2 /
    PhysicalWaveSum.physicalQ h w / 2 =
      ((w.2 0 ^ 2 + w.2 1 ^ 2) / 2) / PhysicalWaveSum.physicalQ h w
  rw [PolarCharts.radius_sq]
  change (w.2 0 ^ 2 + w.2 1 ^ 2) / PhysicalWaveSum.physicalQ h w / 2 = _
  ring

/-- The profile radius lies in the target interval exactly when the similarity variable
`X` lies in the active interval. -/
theorem profileRadius_mem_iff_active {w : SpaceTime} (ht : w.1 < 1) :
    profileRadius SelectedPrimary.h w ∈
      Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ↔
    (SlowBorelBase.cartesianChart SelectedPrimary.h w).2.1 ∈
      Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal) := by
  have hsq := profileRadius_sq SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half ht
  have hr : 0 ≤ profileRadius SelectedPrimary.h w :=
    div_nonneg (AnnularEndpoint.radius_nonneg w) (Real.sqrt_nonneg _)
  have ha := PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal
  have hb := PrimaryTargetBounds.rightRadius_pos SelectedPrimary.nominal
  have hasq : PrimaryTargetBounds.leftRadius SelectedPrimary.nominal ^ 2 =
      2 * NominalConeAssembly.activeLeft SelectedPrimary.nominal :=
    Real.sq_sqrt (mul_nonneg (by norm_num)
      (NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal).le)
  have hbsq : PrimaryTargetBounds.rightRadius SelectedPrimary.nominal ^ 2 =
      2 * NominalConeAssembly.activeRight SelectedPrimary.nominal :=
    Real.sq_sqrt (mul_nonneg (by norm_num)
      (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
  constructor
  · intro hs
    have hl := (sq_le_sq₀ ha.le hr).mpr hs.1
    have hu := (sq_le_sq₀ hr hb.le).mpr hs.2
    constructor <;> nlinarith
  · intro hs
    constructor
    · apply (sq_le_sq₀ ha.le hr).mp
      nlinarith [hs.1]
    · apply (sq_le_sq₀ hr hb.le).mp
      nlinarith [hs.2]

/-- The normalized radius of the scaled graph is the profile radius, also at the axis. -/
theorem graph_profileRadius_eq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (n d : ℕ) {w : SpaceTime} (ht : w.1 < 1) :
    (PhysicalMeanJetBounds.graph h n d w).1 /
      VariableGaugeMean.qLength (2 * h) (PhysicalMeanJetBounds.graph h n d w).2.1 =
        profileRadius h w := by
  have hleft := SelectedPolarCoverage.graph_profileRadius_sq hh hh1 n d ht
  have hright := profileRadius_sq hh hh1 ht
  have hl : 0 ≤ (PhysicalMeanJetBounds.graph h n d w).1 /
      VariableGaugeMean.qLength (2 * h) (PhysicalMeanJetBounds.graph h n d w).2.1 :=
    div_nonneg (SelectedPolarCoverage.graph_radius_nonneg h n d w)
      (PhysicalMeanJetBounds.graph_length_pos hh hh1 n d ht).le
  have hr : 0 ≤ profileRadius h w :=
    div_nonneg (AnnularEndpoint.radius_nonneg w) (Real.sqrt_nonneg _)
  nlinarith

section BandSupport

variable {E : Type*} [NormedAddCommGroup E]

/-- From band `N` on, `f n` vanishes on the valid region of band `n` wherever the profile
radius leaves `[a, b]`. Nothing is asserted at excluded faces. -/
def BandAnnulus (h a b : ℝ) (N : ℕ) (f : ℕ → SpaceTime → E) : Prop :=
  ∀ n, N ≤ n → ∀ w ∈ ValidDyadicBandCover.band h n, f n w ≠ 0 →
    profileRadius h w ∈ Icc a b

/-- Outside the annulus on a valid band, the function vanishes. -/
private theorem BandAnnulus.zero_of_exterior {h a b : ℝ} {N n : ℕ}
    {f : ℕ → SpaceTime → E} (hs : BandAnnulus h a b N f) (hn : N ≤ n)
    {w : SpaceTime} (hw : w ∈ ValidDyadicBandCover.band h n)
    (hr : profileRadius h w ∉ Icc a b) : f n w = 0 := by
  by_contra hf
  exact hr (hs n hn w hw hf)

/-- Outside the annulus on a valid band, the function has a zero germ. -/
theorem BandAnnulus.zero_germ {h a b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {N n : ℕ} {f : ℕ → SpaceTime → E} (hs : BandAnnulus h a b N f)
    (hn : N ≤ n) {w : SpaceTime} (hw : w ∈ ValidDyadicBandCover.band h n)
    (hr : profileRadius h w ∉ Icc a b) : f n =ᶠ[𝓝 w] fun _ ↦ 0 := by
  have hc : ContinuousAt (profileRadius h) w :=
    AnnularEndpoint.radius_continuous.continuousAt.div
      (Real.continuous_sqrt.continuousAt.comp
        (PhysicalWaveSum.physicalQ_smoothAt hh hh1 hw.1).continuousAt)
      (Real.sqrt_pos.mpr (PhysicalWaveSum.physicalQ_pos hh hh1 hw.1)).ne'
  filter_upwards [(ValidDyadicBandCover.band_open hh hh1 n).mem_nhds hw,
    hc (isClosed_Icc.isOpen_compl.mem_nhds hr)] with y hy hyr
  exact hs.zero_of_exterior hn hy hyr

/-- With a positive inner radius, the function has a zero germ on the axis. -/
theorem BandAnnulus.axis_zero_germ {h a b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ha : 0 < a) {N n : ℕ} {f : ℕ → SpaceTime → E}
    (hs : BandAnnulus h a b N f) (hn : N ≤ n) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band h n)
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    f n =ᶠ[𝓝 w] fun _ ↦ 0 := by
  apply hs.zero_germ hh hh1 hn hw
  rw [profileRadius_zero_of_axis h haxis]
  exact fun hc ↦ (not_le_of_gt ha) hc.1

/-- Finite sums of annulus-supported families are annulus supported. -/
private theorem BandAnnulus.finset_sum {ι : Type*} {h a b : ℝ} {N : ℕ}
    {f : ι → ℕ → SpaceTime → E} (s : ℕ → Finset ι)
    (hs : ∀ i, BandAnnulus h a b N (f i)) :
    BandAnnulus h a b N (fun n w ↦ ∑ i ∈ s n, f i n w) := by
  intro n hn w hw hne
  by_contra hr
  apply hne
  apply Finset.sum_eq_zero
  intro i _hi
  exact (hs i).zero_of_exterior hn hw hr

/-- Outside the annulus, the glued field of a compatible family has a zero germ. -/
private theorem BandAnnulus.field_zero_germ {h a b qbig : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {N : ℕ} {f : ℕ → SpaceTime → E}
    (hs : BandAnnulus h a b N f) (hf : ValidDyadicBandCover.Compatible h N f)
    (hqbig : qbig ≤ ChartScales.Q N) {w : SpaceTime}
    (hw : w ∈ CutStageEstimates.physicalSublevel h qbig)
    (hr : profileRadius h w ∉ Icc a b) :
    ValidDyadicBandCover.field h N f =ᶠ[𝓝 w] fun _ ↦ 0 :=
  ValidDyadicBandCover.field_zero_germ hh hh1 hf hqbig hw
    (fun _n hn hband ↦ hs.zero_germ hh hh1 hn hband hr)

/-- The glued field of a compatible annulus-supported family has shrinking support. -/
private theorem BandAnnulus.field_support {h a b qbig : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {N : ℕ} {f : ℕ → SpaceTime → E}
    (hs : BandAnnulus h a b N f) (hf : ValidDyadicBandCover.Compatible h N f)
    (hqbig : qbig ≤ ChartScales.Q N) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h b qbig
      (ValidDyadicBandCover.field h N f) := by
  intro w ht hq hne
  obtain ⟨n, hn, hband, _⟩ := ValidDyadicBandCover.exists_band hh hh1 N ht
    (hq.le.trans hqbig)
  have hfn : f n w ≠ 0 := by
    rwa [ValidDyadicBandCover.field_eq hf hn hband] at hne
  have hr := (hs n hn w hband hfn).2
  exact (div_le_iff₀ (Real.sqrt_pos.mpr
    (PhysicalWaveSum.physicalQ_pos hh hh1 ht))).mp hr

end BandSupport

/-- The outer constant of the physical stage assembly is at least the profile outer
radius. -/
theorem rightRadius_le_patchOuterConstant :
    PrimaryTargetBounds.rightRadius SelectedPrimary.nominal ≤
      PhysicalStageSupport.patchOuterConstant := by
  rw [PhysicalStageSupport.patchOuterConstant_eq]
  have hb := PrimaryTargetBounds.rightRadius_pos SelectedPrimary.nominal
  have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  nlinarith

section CurrentCoordinates

/-- The radius of the native point is `Q^(-1/2)` times the Cartesian radius. -/
theorem nativePoint_radius (n : ℕ) (w : SpaceTime) :
    (SelectedCurrentParticularPhysical.nativePoint n w).1.1.1 =
      (ChartScales.Q n) ^ (-(1 / 2 : ℝ)) * AnnularEndpoint.radius w := by
  simp only [SelectedCurrentParticularPhysical.nativePoint, PhysicalParticularWave.nativeMap,
    PhysicalParticularWave.waveEquiv_apply, PhysicalResidualBridge.ScaledGraph.map,
    SelectedCurrentParticularPhysical.cylinderPoint, AxisymmetricResidual.pack_zero,
    PhysicalResidualBridge.commonGraph, AnnularEndpoint.radius]

/-- The slow coordinates of the native point. -/
theorem nativePoint_slow (n : ℕ) (w : SpaceTime) :
    (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2 =
      ((1 - w.1) / ChartScales.Q n,
        (ChartScales.Q n) ^ (-CoordinateAlgebra.D SelectedPrimary.h) * w.2 2) := by
  simp only [SelectedCurrentParticularPhysical.nativePoint, PhysicalParticularWave.nativeMap,
    PhysicalParticularWave.waveEquiv_apply, PhysicalResidualBridge.ScaledGraph.map,
    SelectedCurrentParticularPhysical.cylinderPoint, AxisymmetricResidual.pack_two]
  change
    ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
        (CommonWindow.index SelectedPrimary.h n)).velocityScale *
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
        (CommonWindow.index SelectedPrimary.h n)).radialScale *
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
        (CommonWindow.index SelectedPrimary.h n)).epsilon * (1 - w.1),
     (PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
        (CommonWindow.index SelectedPrimary.h n)).radialScale *
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
        (CommonWindow.index SelectedPrimary.h n)).epsilon * w.2 2) = _
  rw [PhysicalResidualBridge.commonGraph_slowTimeScale (ChartScales.Q_pos n),
    PhysicalResidualBridge.commonGraph_axialScale (ChartScales.Q_pos n)]
  simp only [Real.rpow_neg_one, div_eq_mul_inv, mul_comm]

/-- The slow part of the native point is that of the scaled graph. -/
private theorem nativePoint_slow_eq_graph (n : ℕ) (w : SpaceTime) :
    (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2 =
      (PhysicalMeanJetBounds.graph SelectedPrimary.h n 0 w).2.1 := by
  rw [nativePoint_slow, PhysicalMeanJetBounds.graph_slow]

/-- The similarity scale of the native point is `q / Q n`. -/
theorem nativePoint_coordinateQ (n : ℕ) {w : SpaceTime} (ht : w.1 < 1) :
    SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h)
      (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2 =
        PhysicalWaveSum.physicalQ SelectedPrimary.h w / ChartScales.Q n := by
  rw [nativePoint_slow_eq_graph]
  exact PhysicalMeanJetBounds.graph_q_eq SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half n 0 ht

/-- On a valid band the native point lies in the parameter domain. -/
theorem nativePoint_parameterDomain (n : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band SelectedPrimary.h n) :
    (SelectedCurrentParticularPhysical.nativePoint n w).1.1 ∈
      SelectedCarrierTransport.parameterDomain := by
  change 0 < (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2.1 ∧
    SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h)
      (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2 ∈ Ioo (1 / 2 : ℝ) 2
  refine ⟨?_, ?_⟩
  · rw [nativePoint_slow]
    exact div_pos (sub_pos.mpr hw.1) (ChartScales.Q_pos n)
  · rw [nativePoint_coordinateQ n hw.1]
    exact (ValidDyadicBandCover.mem_band_iff.mp hw).2

/-- The radial ratio of the native point is the profile radius. -/
theorem nativePoint_profileRadius (n : ℕ) {w : SpaceTime} (ht : w.1 < 1) :
    SelectedCoreSupport.radialRatio
      (SelectedCarrierTransport.associatedPoint
        (SelectedCurrentParticularPhysical.nativePoint n w).1.1
        (SelectedCurrentParticularPhysical.nativePoint n w).2) =
      profileRadius SelectedPrimary.h w := by
  change (SelectedCurrentParticularPhysical.nativePoint n w).1.1.1 /
    VariableGaugeMean.qLength (2 * SelectedPrimary.h)
      (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2 = _
  have hr : (SelectedCurrentParticularPhysical.nativePoint n w).1.1.1 =
      (PhysicalMeanJetBounds.graph SelectedPrimary.h n 0 w).1 := by
    rw [nativePoint_radius, PhysicalMeanJetBounds.graph_radius]
    exact (PhysicalMeanJetBounds.cartesianRadius_smul
      (Real.rpow_pos_of_pos (ChartScales.Q_pos n) (-(1 / 2 : ℝ))).le
      (PhysicalGraphBounds.radialProjection w)).symm
  rw [hr, nativePoint_slow_eq_graph]
  exact graph_profileRadius_eq SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half n 0 ht

end CurrentCoordinates

section CurrentFields

variable {B N0 : ℕ}

/-- Off the refined carrier the local potential and pressure modes vanish: the zero germs
of the copy solve pass through the normal coefficient, phase, frame rotation and physical
scaling. -/
theorem current_modes_zero_off_carrier
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (l : SelectedParticularStageControls.Label B N0)
    (hs : HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))
    (j : ℤ) (n : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band SelectedPrimary.h n)
    (hn : SelectedCarrierTransport.associatedPoint
      (SelectedCurrentParticularPhysical.nativePoint n w).1.1
      (SelectedCurrentParticularPhysical.nativePoint n w).2 ∉
        SelectedCoreSupport.refinedCarrier (l.2, l.1) n) :
    SelectedCurrentParticularPhysical.localPotentialMode x l j n w = 0 ∧
      SelectedCurrentParticularPhysical.localPressureMode x l j n w = 0 := by
  have hg := SelectedCycleAssembly.refined_particular_zero_germs hN (l.2, l.1)
    (SelectedPrimary.commonContext B) x.state (x.coefficients.blocks l)
    (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l) hs j
    (UniformBlockBounds.nativeStrip
        SelectedParticularStageControls.associatedStrip)
    n (nativePoint_parameterDomain n hw) hn
  have ha : (SelectedCurrentParticularPhysical.copyData x l j).common.amplitude n
      (SelectedCurrentParticularPhysical.nativePoint n w) = 0 := hg.1.self_of_nhds
  have hp : (SelectedCurrentParticularPhysical.copyData x l j).common.pressure n
      (SelectedCurrentParticularPhysical.nativePoint n w) = 0 := hg.2.2.1.self_of_nhds
  have hpot : SelectedCurrentParticularPhysical.nativePotential x l j n
      (SelectedCurrentParticularPhysical.nativePoint n w) = 0 := by
    rw [SelectedCurrentParticularPhysical.nativePotential_eq]
    ext i
    simp [CurlClassBounds.vectorPotential, HarmonicCalculus.vectorMode,
      CurlClassBounds.coefficient, CurlClassBounds.normalCoefficient,
      CurlClassBounds.normalCross, HarmonicCalculus.mode, ha]
  have hpre : SelectedCurrentParticularPhysical.nativePressure x l j n
      (SelectedCurrentParticularPhysical.nativePoint n w) = 0 := by
    simp [SelectedCurrentParticularPhysical.nativePressure, HarmonicCalculus.mode, hp]
  constructor
  · rw [SelectedCurrentParticularPhysical.localPotentialMode_eq, hpot]
    ext i
    fin_cases i <;> simp [PhysicalCurlCovariance.realVector, AxisymmetricResidual.pack]
  · change (ChartScales.Q n) ^ (-2 * CoordinateAlgebra.A SelectedPrimary.h) *
      (SelectedCurrentParticularPhysical.nativePressure x l j n
        (SelectedCurrentParticularPhysical.nativePoint n w)).re = 0
    rw [hpre]
    simp

/-- Nonzero local modes sit over the refined carrier. -/
theorem current_modes_support
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (l : SelectedParticularStageControls.Label B N0)
    (hs : HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))
    (j : ℤ) (n : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band SelectedPrimary.h n) :
    (SelectedCurrentParticularPhysical.localPotentialMode x l j n w ≠ 0 →
      SelectedCarrierTransport.associatedPoint
        (SelectedCurrentParticularPhysical.nativePoint n w).1.1
        (SelectedCurrentParticularPhysical.nativePoint n w).2 ∈
          SelectedCoreSupport.refinedCarrier (l.2, l.1) n) ∧
    (SelectedCurrentParticularPhysical.localPressureMode x l j n w ≠ 0 →
      SelectedCarrierTransport.associatedPoint
        (SelectedCurrentParticularPhysical.nativePoint n w).1.1
        (SelectedCurrentParticularPhysical.nativePoint n w).2 ∈
          SelectedCoreSupport.refinedCarrier (l.2, l.1) n) := by
  have h := fun hn ↦ current_modes_zero_off_carrier hN x l hs j n hw hn
  exact ⟨fun hne ↦ by_contra fun hn ↦ hne (h hn).1, fun hne ↦ by_contra fun hn ↦ hne (h hn).2⟩

/-- Outside the profile annulus the local potential and pressure modes vanish, since the
native point then leaves the refined carrier. No continuity of a polar angle is needed. -/
private theorem current_modes_zero
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (l : SelectedParticularStageControls.Label B N0)
    (hs : HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))
    (j : ℤ) (n : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band SelectedPrimary.h n)
    (hr : profileRadius SelectedPrimary.h w ∉
      Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    SelectedCurrentParticularPhysical.localPotentialMode x l j n w = 0 ∧
      SelectedCurrentParticularPhysical.localPressureMode x l j n w = 0 := by
  refine current_modes_zero_off_carrier hN x l hs j n hw fun hx ↦ hr ?_
  rw [← nativePoint_profileRadius n hw.1]
  exact ((SelectedCoreSupport.mem_refinedCarrier_iff (l.2, l.1) n
    (nativePoint_parameterDomain n hw).1).mp hx).2.1

/-- Each local potential and pressure mode is supported in the profile annulus. -/
theorem current_mode_annulus
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (l : SelectedParticularStageControls.Label B N0)
    (hs : HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)) (j : ℤ) (N : ℕ) :
    BandAnnulus SelectedPrimary.h (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) N
      (SelectedCurrentParticularPhysical.localPotentialMode x l j) ∧
    BandAnnulus SelectedPrimary.h (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) N
      (SelectedCurrentParticularPhysical.localPressureMode x l j) := by
  exact ⟨fun n _ w hw hne ↦ by_contra fun hr ↦ hne (current_modes_zero hN x l hs j n hw hr).1,
    fun n _ w hw hne ↦ by_contra fun hr ↦ hne (current_modes_zero hN x l hs j n hw hr).2⟩

/-- The local potential and pressure, summed over labels and harmonics, are supported in
the profile annulus. -/
private theorem current_annulus
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (hs : ∀ l, HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)) (N : ℕ) :
    BandAnnulus SelectedPrimary.h (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) N
      (SelectedCurrentParticularPhysical.localPotential x) ∧
    BandAnnulus SelectedPrimary.h (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) N
      (SelectedCurrentParticularPhysical.localPressure x) := by
  constructor
  · exact BandAnnulus.finset_sum x.coefficients.labels (fun l ↦
      BandAnnulus.finset_sum (fun _ ↦ ParticularWaveAssembly.modes x.coefficients.residualBand)
        (fun j ↦ (current_mode_annulus hN x l (hs l) j N).1))
  · exact BandAnnulus.finset_sum x.coefficients.labels (fun l ↦
      BandAnnulus.finset_sum (fun _ ↦ ParticularWaveAssembly.modes x.coefficients.residualBand)
        (fun j ↦ (current_mode_annulus hN x l (hs l) j N).2))

/-- The local potential and pressure have zero germs on the axis. -/
theorem current_local_axis_germs
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (hs : ∀ l, HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))
    (n : ℕ) {w : SpaceTime} (hw : w ∈ ValidDyadicBandCover.band SelectedPrimary.h n)
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    (SelectedCurrentParticularPhysical.localPotential x n =ᶠ[𝓝 w] fun _ ↦ 0) ∧
      (SelectedCurrentParticularPhysical.localPressure x n =ᶠ[𝓝 w] fun _ ↦ 0) := by
  have hh := current_annulus hN x hs 0
  exact ⟨hh.1.axis_zero_germ SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half
          (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
      (Nat.zero_le n) hw haxis,
    hh.2.axis_zero_germ SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half
          (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
      (Nat.zero_le n) hw haxis⟩

section Glued

variable (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (hs : ∀ l, HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))
    {N : ℕ} {qbig : ℝ}
    (hA : ValidDyadicBandCover.Compatible SelectedPrimary.h N
      (SelectedCurrentParticularPhysical.localPotential x))
    (hP : ValidDyadicBandCover.Compatible SelectedPrimary.h N
      (SelectedCurrentParticularPhysical.localPressure x))
    (hqbig : qbig ≤ ChartScales.Q N)

include hN hs hA hP hqbig

/-- Outside the active annulus the glued potential and pressure have zero germs. This is
sharper than the outer support bound used at the terminal plane. -/
theorem current_field_active_germs {w : SpaceTime}
    (hw : w ∈ CutStageEstimates.physicalSublevel SelectedPrimary.h qbig)
    (hX : (SlowBorelBase.cartesianChart SelectedPrimary.h w).2.1 ∉
      Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal)) :
    (ValidDyadicBandCover.field SelectedPrimary.h N
      (SelectedCurrentParticularPhysical.localPotential x) =ᶠ[𝓝 w] fun _ ↦ 0) ∧
    (ValidDyadicBandCover.field SelectedPrimary.h N
      (SelectedCurrentParticularPhysical.localPressure x) =ᶠ[𝓝 w] fun _ ↦ 0) := by
  have hr : profileRadius SelectedPrimary.h w ∉
      Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) :=
    fun hp ↦ hX ((profileRadius_mem_iff_active hw.1).mp hp)
  have hh := current_annulus hN x hs N
  exact ⟨hh.1.field_zero_germ SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half hA hqbig hw hr,
    hh.2.field_zero_germ SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half hP hqbig hw hr⟩

/-- The glued potential and pressure have shrinking support inside the outer constant. -/
theorem current_field_support :
    MixedDiagonalExtensions.SublevelShrinkingSupport SelectedPrimary.h
      PhysicalStageSupport.patchOuterConstant qbig
      (ValidDyadicBandCover.field SelectedPrimary.h N
        (SelectedCurrentParticularPhysical.localPotential x)) ∧
    MixedDiagonalExtensions.SublevelShrinkingSupport SelectedPrimary.h
      PhysicalStageSupport.patchOuterConstant qbig
      (ValidDyadicBandCover.field SelectedPrimary.h N
        (SelectedCurrentParticularPhysical.localPressure x)) := by
  have hh := current_annulus hN x hs N
  exact ⟨PhysicalStageSupport.support_mono
      (hh.1.field_support SelectedPrimary.outgoing.data.h_pos
        SelectedPrimary.outgoing.data.h_lt_half hA hqbig) rightRadius_le_patchOuterConstant,
    PhysicalStageSupport.support_mono
      (hh.2.field_support SelectedPrimary.outgoing.data.h_pos
        SelectedPrimary.outgoing.data.h_lt_half hP hqbig) rightRadius_le_patchOuterConstant⟩

omit hP in
/-- The glued potential vanishes near the axis. -/
theorem current_field_axisZeroOn :
    GermCandidateAssembly.AxisZeroOn (MixedAxisPreservation.localDomain SelectedPrimary.h qbig)
      (ValidDyadicBandCover.field SelectedPrimary.h N
        (SelectedCurrentParticularPhysical.localPotential x)) := by
  intro w hw haxis
  apply (current_annulus hN x hs N).1.field_zero_germ SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half hA hqbig hw
  rw [profileRadius_zero_of_axis SelectedPrimary.h haxis]
  exact fun hc ↦ (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal).not_ge hc.1

end Glued

end CurrentFields

end NavierStokes.SelectedCurrentWaveSupport
