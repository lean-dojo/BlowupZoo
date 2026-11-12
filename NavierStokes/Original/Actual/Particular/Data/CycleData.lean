/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Cycle.Assembly
import NavierStokes.Original.Actual.Particular.MeanGain
import NavierStokes.Original.Actual.Cycle.Coherence
import NavierStokes.Original.Actual.Cycle.Periodicity
import NavierStokes.Original.Actual.Particular.Dynamics
import NavierStokes.Original.Actual.Particular.Gaussian

/-!
# Particular-wave data for the correction cycle

The analytic outputs of the particular increment in step (i) of Proposition 9.6. The record
`Data` lists the weighted bounds of Corollary 7.3 for the velocity, pressure and Gaussian
parts, the smoothness of their coefficients, the solenoidal condition, and the regularity,
periodicity and support of the assembled velocity. Its producer `cycleData_of_invariant` uses
the fixed-parameter solve of `SelectedParticularStageControls` and the incoming analytic
invariant. No signed-wave estimate enters, so the mean and the signed request can be prepared
from `Data` alone.

## Main definitions

* `Invariant`: the analytic invariant of a cycle state.
* `Data`: the analytic outputs of the particular increment.

## Main results

* `cycleData_of_invariant`: the invariant and periodicity of a cycle state give its `Data`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.2: the bounds (7.14) and (7.15); the proof of Proposition 9.6, Step 1: the velocity
  increment of class `W_B` and its pressure of class `W_{B+1/2}`.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.SelectedParticularCycleData

open Set Function Filter WeightedClasses CorrectionState CorrectionStep CorrectionInitialization
open scoped ContDiff Topology BigOperators

/-- Fixed particular parameters of the cycle. -/
noncomputable abbrev parameters (B N0 : ℕ) := SelectedCycleParameters.fixedParameters B N0

/-- Particular block of the cycle state. -/
noncomputable abbrev block {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (parameters B N0).particularBlock x.coefficients (SelectedPrimary.commonContext B) x.state

/-- Gaussian part of the particular block. -/
noncomputable abbrev gaussianBlock {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (parameters B N0).particularGaussianBlock x.coefficients (SelectedPrimary.commonContext B) x.state

/-- The analytic invariant of the cycle for the initializer geometry and envelope. -/
abbrev Invariant {B N0 : ℕ} (σ : ℝ) (x : CycleState (Index B N0)) : Prop :=
  CycleAnalyticInvariant SelectedInitialization.geometry (SelectedPrimary.commonContext B)
    SelectedInitialization.tangentBlock SelectedInitialization.envelope
    SelectedCoreSupport.refinedCarrier σ x

/-- Analytic outputs of the particular increment. No signed-wave estimate is required to prepare its
mean and the subsequent signed request. -/
structure Data {B N0 : ℕ} (x : CycleState (Index B N0)) (σ : ℝ) : Prop where
  /-- Velocity bound with exponent `1/2 + σ`. -/
  amplitude : ∀ i j, LabelSumBounds.UniformWaveClass SelectedInitialMean.strip
    SelectedInitialization.envelope (1/2+σ) (fun l n z ↦ (block x l).velocity n i j z)
  /-- Pressure bound with exponent `1 + σ`. -/
  pressure : ∀ j, LabelSumBounds.UniformWaveClass SelectedInitialMean.strip
    SelectedInitialization.envelope (1+σ) (fun l n z ↦ (block x l).pressure n j z)
  /-- Velocity coefficients are smooth. -/
  coefficients : ∀ l n i, HarmonicResidual.SmoothCoefficients SelectedInitialization.geometry.domain
    ((block x l).velocity n i)
  /-- Pressure coefficients are smooth. -/
  pressureCoefficients : ∀ l n,
    HarmonicResidual.SmoothCoefficients SelectedInitialization.geometry.domain
    ((block x l).pressure n)
  /-- Gaussian coefficients are smooth. -/
  gaussianCoefficients : ∀ l n i,
    HarmonicResidual.SmoothCoefficients SelectedInitialization.geometry.domain
    ((gaussianBlock x l).velocity n i)
  /-- Each mode of the block is solenoidal. -/
  solenoidal : ∀ l, HarmonicWaveInteraction.ModeSolenoidal SelectedInitialMean.strip
    (SelectedPrimary.commonContext B) (block x l)
  /-- The Gaussian part is bounded for every exponent `β`. -/
  gaussian : ∀ β i j, LabelSumBounds.UniformClass SelectedInitialMean.strip
    (fun _ _ z ↦ Real.sqrt (SelectedInitialMean.strip.zeta z)) β
    (fun l n z ↦ (gaussianBlock x l).velocity n i j z)
  /-- The particular velocity is angularly smooth. -/
  field : WaveStateRegularity.AngularSmooth SelectedInitialization.geometry.domain
    ((parameters B N0).particularVelocity x.coefficients (SelectedPrimary.commonContext B) x.state)
  /-- Each particular pressure harmonic is smooth. -/
  pressureField : ∀ n, ContDiffOn ℝ ∞
    ((parameters B N0).particularPressure x.coefficients
      (SelectedPrimary.commonContext B) x.state n)
    (SelectedInitialization.geometry.domain ×ˢ (univ : Set ℝ))
  /-- The particular velocity is periodic on the carrier. -/
  periodic : OscillationPeriodic SelectedPrimary.standardRegion.carrier
    ((parameters B N0).particularVelocity x.coefficients (SelectedPrimary.commonContext B) x.state)
  /-- The particular velocity is supported in the patch. -/
  support : WaveStateRegularity.WaveSupport SelectedPrimary.standardRegion
    SelectedInitialization.patch.a SelectedInitialization.patch.b
    ((parameters B N0).particularVelocity x.coefficients (SelectedPrimary.commonContext B) x.state)
  /-- The residual plus the linear good block has exponent `1 + σ - 3κ`. -/
  linear : ∀ i j, j ≠ 0 → LabelSumBounds.UniformWaveClass SelectedInitialMean.strip
    SelectedInitialization.envelope (1+σ-3*ChartScales.kappa)
    (fun l n z ↦
      (HarmonicResidual.residualBlock (SelectedPrimary.commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l)).velocity n i j z +
      (HarmonicWaveInteraction.linearGoodBlock (SelectedPrimary.commonContext B)
        (x.coefficients.blocks l) (block x l) (gaussianBlock x l).velocity).velocity n i j z)

namespace Data

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}

/-- The geometric support supplies the remaining first-wave mean
inputs; this does not use any signed increment. -/
theorem inputs (d : Data x σ) (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    SelectedParticularMeanGain.Inputs x σ where
  amplitude := d.amplitude
  smooth := d.field
  periodic := d.periodic
  supported := d.support
  old_support := SelectedCycleAssembly.supportedOscillations_blocks x H hN
    SelectedCoreSupport.refinedCarrier_subset_broad
  particular_support := SelectedCycleAssembly.particular_supported_of_inputSupport x hN
    (SelectedCycleAssembly.cycle_particular_inputSupport hN x (SelectedPrimary.commonContext B)
      (fun l ↦ SelectedCycleAssembly.inputSupport_mono (H.inputSupport l)
        (SelectedCoreSupport.refinedCarrier_subset_broad l)))

end Data

section NativeData

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}

/-- Copy data of label `l` and harmonic `j` in native coordinates. -/
noncomputable def nativeData (x : CycleState (Index B N0)) (l : Index B N0) (j : ℤ) :=
  (SelectedParticularStageControls.canonicalParameters (l.2,l.1)).copyData
    (StateReindex.context cycleAssoc.symm (SelectedPrimary.commonContext B))
    (StateReindex.state cycleAssoc.symm x.state)
    (StateReindex.block cycleAssoc.symm (x.coefficients.blocks l))
    (StateReindex.blockCoefficients cycleAssoc.symm (x.coefficients.gaussian l))
    (StateReindex.blockCoefficients cycleAssoc.symm (x.coefficients.aliasCoefficients l)) j

/-- The invariant preserves the carriers of the particular state. -/
theorem preservesCarriers (H : Invariant σ x) :
    SelectedParticularDynamics.PreservesCarriers (SelectedCycleParameters.particularState x) :=
  fun l ↦ H.carrier (l.2,l.1)

/-- The invariant gives the input support of the particular state. -/
theorem native_inputSupport (H : Invariant σ x) :
    SelectedParticularStageControls.InputSupport (SelectedCycleParameters.particularState x) :=
  fun l ↦ SelectedCycleAssembly.inputSupport_mono (H.inputSupport (l.2,l.1))
    (SelectedCoreSupport.refinedCarrier_subset_broad (l.2,l.1))

/-- The native data are the stage-control data of the particular state. -/
private theorem nativeData_eq_data (H : Invariant σ x) (l : Index B N0) (j : ℤ) :
    nativeData x l j = SelectedParticularStageControls.data
      (SelectedCycleParameters.particularState x) (l.2,l.1) j := by
  unfold SelectedParticularStageControls.data
  rw [SelectedParticularStageControls.parameters_eq_canonical _ _
    (SelectedCycleParameters.current_frequency x l (H.carrier l))]
  rfl

/-- The native background phase is the reference background phase. -/
theorem native_phase (H : Invariant σ x) (l : Index B N0) (j : ℤ) :
    (nativeData x l j).background.phase =
      (SelectedParticularStageControls.background (l.2,l.1)).phase := by
  rw [nativeData_eq_data H]
  exact SelectedParticularDynamics.data_phase (preservesCarriers H) (l.2,l.1) j

/-- The native source is the residual source at the associated point. -/
private theorem native_source_pull (l : Index B N0) (j : ℤ) (n : ℕ) :
    (nativeData x l j).source n = fun z ↦
      ParticularWaveAssembly.residualSource (SelectedPrimary.commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)
        j n (SelectedCarrierTransport.associatedPoint z.1.1 z.2) :=
  SelectedParticularStageControls.currentSource_pull (SelectedCycleParameters.particularState x)
    (l.2,l.1) j n

/-- The native source is smooth on the native domain. -/
private theorem native_source_smooth (H : Invariant σ x) (l : Index B N0) (j : ℤ) (n : ℕ) :
    ContDiffOn ℝ ∞ ((nativeData x l j).source n)
      (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion) := by
  rw [native_source_pull]
  apply (SelectedCycleCoherence.source_smooth H SelectedCoreSupport.refinedCarrier_closed
    (fun l n _ hz hc ↦ SelectedCycleCoherence.core_radius_pos l n hz hc) l j n).comp
  · exact (show ContDiff ℝ ∞ (fun z : SelectedParticularStageControls.Native ↦
      SelectedCarrierTransport.associatedPoint z.1.1 z.2) by
        exact cycleAssoc.symm.contDiff.comp
          (contDiff_fst.fst.prodMk contDiff_snd)).contDiffOn
  · intro z hz
    exact hz.1

/-- The native source vanishes outside the closed radial interval. -/
private theorem native_source_exterior (H : Invariant σ x) (l : Index B N0) (j : ℤ) (n : ℕ)
    {z : SelectedParticularStageControls.Native}
    (hz : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    (hr : SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    (nativeData x l j).source n z = 0 := by
  rw [native_source_pull]
  apply (HarmonicSourceSupport.residualSource_zero_germ_on (SelectedPrimary.commonContext B) x.state
    (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)
    SelectedInitialization.geometry.domain_open (SelectedCoreSupport.refinedCarrier_closed l)
    (H.inputSupport l) j n hz.1 ?_).self_of_nhds
  intro hc
  exact hr ((SelectedCoreSupport.mem_refinedCarrier_iff l n hz.1.1).mp hc).2.1

/-- Unordered label-band pairs have zero common amplitude near every native point. -/
private theorem native_inactive (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (n : ℕ) (hn : ¬SelectedWaveRegularityData.Ordered l n) (j : ℤ)
    {z : SelectedParticularStageControls.Native}
    (hz : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion) :
    (nativeData x l j).common.amplitude n =ᶠ[𝓝 z] fun _ ↦ 0 :=
  (SelectedCycleAssembly.refined_particular_zero_germs hN l (SelectedPrimary.commonContext B)
    x.state (x.coefficients.blocks l) (x.coefficients.gaussian l)
      (x.coefficients.aliasCoefficients l)
    (H.inputSupport l) j SelectedWaveRegularityData.particularFullStrip n hz.1
      (fun hc ↦ hn (SelectedCycleCoherence.core_ordered l n hz.1 hc))).1

/-- The native source vanishes off the open radial interval. -/
private theorem native_source_boundary (H : Invariant σ x) (l : Index B N0) (j : ℤ) (n : ℕ)
    {z : SelectedParticularStageControls.Native}
    (hz : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    (hr : SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    (nativeData x l j).source n z = 0 :=
  SelectedWaveRegularityData.particular_zero_on_radial_faces
    (native_source_smooth H l j n).continuousOn
    (fun _ hz hr ↦ native_source_exterior H l j n hz hr) hz hr

/-- The raw amplitude vanishes off the open radial interval. -/
private theorem native_raw_boundary (H : Invariant σ x) (l : Index B N0) (j : ℤ) (n : ℕ)
    (k : TorusInverse.Frequency) {z : SelectedParticularStageControls.Native}
    (hz : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    (hr : SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    (nativeData x l j).amplitude n k z = 0 := by
  change ParticularWaveBounds.complexCopyVelocity
    (ParticularWaveAssembly.angleTangent
      ((SelectedParticularStageControls.canonicalParameters (l.2,l.1)).tangent j n))
    ((nativeData x l j).source n)
      ((SelectedParticularStageControls.canonicalParameters (l.2,l.1)).geometry n)
    ((SelectedParticularStageControls.canonicalParameters (l.2,l.1)).length_pos n).le k z = 0
  apply ParticularWaveBounds.complexCopyVelocity_zero_of_path
  intro v _hv
  exact native_source_boundary H l j n hz hr

/-- The raw pressure vanishes off the open radial interval. -/
private theorem native_pressure_boundary (H : Invariant σ x) (l : Index B N0) (j : ℤ) (n : ℕ)
    (k : TorusInverse.Frequency) {z : SelectedParticularStageControls.Native}
    (hz : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    (hr : SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    (nativeData x l j).pressure n k z = 0 := by
  let t := ParticularWaveAssembly.angleTangent
    ((SelectedParticularStageControls.canonicalParameters (l.2,l.1)).tangent j n)
  let g := (SelectedParticularStageControls.canonicalParameters (l.2,l.1)).geometry n
  let L := (SelectedParticularStageControls.canonicalParameters (l.2,l.1)).length n
  have hL : 0 ≤ L := ((SelectedParticularStageControls.canonicalParameters
    (l.2,l.1)).length_pos n).le
  let f := (nativeData x l j).source n
  have hpath (v : ℝ) (_hv : v ∈ Icc 0 L) : f (z.1, g.path k z.2 v) = 0 :=
    native_source_boundary H l j n hz hr
  have hcurrent : f z = 0 := native_source_boundary H l j n hz hr
  change ParticularWaveBounds.complexCopyPressure t f g hL k
    ((nativeData x l j).background.frequency n) z = 0
  unfold ParticularWaveBounds.complexCopyPressure
  have hr0 := ParticularWaveBounds.copyPressure_zero_of_path (ParticularWaveBounds.realData t f)
    g hL k ((nativeData x l j).background.frequency n) z.1 z.2
    (fun v hv ↦ by
      change ParticularWaveBounds.realPart (f (z.1,g.path k z.2 v)) = 0
      rw [hpath v hv, map_zero])
    (by change ParticularWaveBounds.realPart (f z) = 0; rw [hcurrent, map_zero])
  have hi0 := ParticularWaveBounds.copyPressure_zero_of_path (ParticularWaveBounds.imagData t f)
    g hL k ((nativeData x l j).background.frequency n) z.1 z.2
    (fun v hv ↦ by
      change ParticularWaveBounds.imagPart (f (z.1,g.path k z.2 v)) = 0
      rw [hpath v hv, map_zero])
    (by change ParticularWaveBounds.imagPart (f z) = 0; rw [hcurrent, map_zero])
  rw [hr0, hi0, mul_zero, add_zero]

/-- The common amplitude and pressure vanish off the open radial interval. -/
theorem native_common_boundary (H : Invariant σ x) (l : Index B N0) (j : ℤ) (n : ℕ)
    {z : SelectedParticularStageControls.Native}
    (hz : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    (hr : SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    (nativeData x l j).common.amplitude n z = 0 ∧ (nativeData x l j).common.pressure n z = 0 := by
  constructor
  · change (∑' k, (nativeData x l j).cutoff n k z • (nativeData x l j).amplitude n k z) = 0
    simp only [native_raw_boundary H l j n _ hz hr, smul_zero, tsum_zero]
  · change (∑' k, ((nativeData x l j).cutoff n k z : ℂ) * (nativeData x l j).pressure n k z) = 0
    simp only [native_pressure_boundary H l j n _ hz hr, mul_zero, tsum_zero]

/-- The global Gaussian vanishes off the open radial interval. -/
private theorem native_gaussian_boundary (H : Invariant σ x) (l : Index B N0) (j : ℤ) (n : ℕ)
    {z : SelectedParticularStageControls.Native}
    (hz : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    (hr : SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    (nativeData x l j).globalGaussian
      (SelectedParticularStageControls.canonicalParameters (l.2,l.1)).directions n z = 0 := by
  simp only [PeriodizedWaveBounds.CopyData.globalGaussian, PeriodizedWaveBounds.CopyData.globalTail,
    PeriodizedWaveBounds.copySum, PeriodizedWaveBounds.CopyData.localTail,
    native_raw_boundary H l j n _ hz hr, native_source_boundary H l j n hz hr,
    smul_zero, tsum_zero, add_zero]

/-- The residual of the particular state satisfies the uniform velocity bound with exponent `1/2 +
σ`. -/
private theorem native_residual (H : Invariant σ x) :
    UniformHarmonicInteraction.UniformVelocity
      (BaseContextAssembly.nativeStrip SelectedPrimary.nominal SelectedPrimary.standardRegion)
      SelectedParticularStageControls.meanEnvelope (1/2+σ)
      (fun l ↦ HarmonicResidual.residualBlock (SelectedPrimary.commonContext B)
        (SelectedCycleParameters.particularState x).state
        ((SelectedCycleParameters.particularState x).coefficients.blocks l)
        ((SelectedCycleParameters.particularState x).coefficients.gaussian l)
        ((SelectedCycleParameters.particularState x).coefficients.aliasCoefficients l)) := by
  intro i j hj
  have hh := (H.residual i j hj).reindex
    (fun l : SelectedParticularStageControls.Label B N0 ↦ (l.2,l.1))
  refine ⟨?_, hh.smooth, ?_⟩
  · intro l n z hz
    simp only [SelectedParticularStageControls.meanEnvelope_eq_primary]
    exact hh.weight_nonneg l n z hz
  · intro m
    obtain ⟨C,hC,p,hb⟩ := hh.bounds m
    refine ⟨C,hC,p,?_⟩
    intro l n z hz q hq
    have he := hb l n z hz q hq
    simp only [majorant, SelectedParticularStageControls.meanEnvelope_eq_primary] at he ⊢
    exact he

/-- Nonzero harmonics of the current source are in the uniform wave class. -/
theorem native_source_class (H : Invariant σ x) (j : ℤ) (hj : j ≠ 0) :
    LabelSumBounds.UniformWaveClass
      (CommonCoverClass.sourceStrip
        (SelectedParticularControl.angleStrip SelectedParticularStageControls.slowStrip))
      SelectedParticularStageControls.nativeEnvelope (1/2+σ)
      (SelectedParticularStageControls.currentSource
        (SelectedCycleParameters.particularState x) j) :=
  SelectedParticularStageControls.current_source_class _ (native_residual H) j hj

/-- The native envelope is at most one. -/
private theorem native_envelope_le_one (l : Index B N0) (n : ℕ)
    (z : SelectedParticularStageControls.Native) :
    SelectedParticularStageControls.nativeEnvelope (l.2,l.1) n z ≤ 1 :=
  SelectedPrimaryBounds.envelope_le_one (l.2,l.1) n (0,z.2)

/-- The common amplitude is in the weighted class with exponent `1/2 + σ`. -/
theorem native_raw_class (H : Invariant σ x) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (j : ℤ) (hj : j ≠ 0) :
    MemClass SelectedWaveRegularityData.particularFullStrip
      (fun _ z ↦ Real.sqrt (SelectedWaveRegularityData.particularFullStrip.zeta z))
      (1/2+σ) (nativeData x l j).common.amplitude := by
  have ha := (SelectedParticularStageControls.common_bounds _ (preservesCarriers H)
    (native_inputSupport H) hN j hj (native_source_class H j hj)).1.each (l.2,l.1)
  rw [← nativeData_eq_data H l j] at ha
  exact ha.mono_weight (fun _ _ _ ↦ Real.sqrt_nonneg _)
    (fun n z _ ↦ mul_le_of_le_one_right (Real.sqrt_nonneg _) (native_envelope_le_one l n z))

/-- The common pressure is in the weighted class with exponent `1 + σ`. -/
theorem native_pressure_class (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (j : ℤ) (hj : j ≠ 0) :
    MemClass SelectedWaveRegularityData.particularFullStrip
      (fun _ z ↦ Real.sqrt (SelectedWaveRegularityData.particularFullStrip.zeta z))
      ((1/2+σ)+1/2) (nativeData x l j).common.pressure := by
  have hp := (SelectedParticularStageControls.common_bounds _ (preservesCarriers H)
    (native_inputSupport H) hN j hj (native_source_class H j hj)).2.2.1.each (l.2,l.1)
  rw [← nativeData_eq_data H l j] at hp
  exact hp.mono_weight (fun _ _ _ ↦ Real.sqrt_nonneg _)
    (fun n z _ ↦ mul_le_of_le_one_right (Real.sqrt_nonneg _) (native_envelope_le_one l n z))

/-- The global Gaussian is in the weighted class for every exponent. -/
private theorem native_gaussian_class (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (j : ℤ) (hj : j ≠ 0) (β : ℝ) :
    MemClass SelectedWaveRegularityData.particularFullStrip
      (fun _ z ↦ Real.sqrt (SelectedWaveRegularityData.particularFullStrip.zeta z)) β
      ((nativeData x l j).globalGaussian
        (SelectedParticularStageControls.canonicalParameters (l.2,l.1)).directions) := by
  have hg := (SelectedParticularGaussian.globalGaussian_all_gains _
    (fun l ↦ SelectedCycleParameters.current_frequency x (l.2,l.1) (H.carrier (l.2,l.1)))
    (native_inputSupport H) hN j hj (native_source_class H j hj) β).each (l.2,l.1)
  rwa [← nativeData_eq_data H l j] at hg

/-- The common pressure is smooth on the native domain. -/
private theorem native_pressure_smooth (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((nativeData x l j).common.pressure n)
      (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion) :=
  (SelectedWaveRegularityData.particular_full_regular_of_class (native_pressure_class H hN l j hj)
    (fun n _ hz hr ↦ (native_common_boundary H l j n hz hr).2) n).1

/-- The global Gaussian is smooth on the native domain. -/
private theorem native_gaussian_smooth (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((nativeData x l j).globalGaussian
      (SelectedParticularStageControls.canonicalParameters (l.2,l.1)).directions n)
      (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion) :=
  (SelectedWaveRegularityData.particular_full_regular_of_class (native_gaussian_class H hN l j hj 0)
    (fun n _ hz hr ↦ native_gaussian_boundary H l j n hz hr) n).1

/-- The corrected common amplitude is smooth on the native domain. -/
private theorem native_corrected_smooth (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ) :
    ContDiffOn ℝ ∞ (((nativeData x l j).commonCorrected
      SelectedWaveRegularityData.particularFullStrip
      (SelectedParticularStageControls.canonicalParameters (l.2,l.1)).directions).amplitude n)
      (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion) :=
  SelectedWaveRegularityData.particular_corrected_smooth (l.2,l.1) _ _ _ _ _ j
    (native_phase H l j) (native_raw_class H hN l j hj)
    (fun n _ hz hr ↦ (native_common_boundary H l j n hz hr).1) n

/-- The residual source vanishes on unordered label-band pairs. -/
private theorem source_inactive (H : Invariant σ x) (l : Index B N0) (n : ℕ)
    (hn : ¬SelectedWaveRegularityData.Ordered l n) (j : ℤ) {z : Point}
    (hz : z ∈ SelectedInitialization.geometry.domain) :
    ParticularWaveAssembly.residualSource (SelectedPrimary.commonContext B) x.state
      (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)
        j n z = 0 :=
  (HarmonicSourceSupport.residualSource_zero_germ_on (SelectedPrimary.commonContext B) x.state
    (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)
    SelectedInitialization.geometry.domain_open (SelectedCoreSupport.refinedCarrier_closed l)
    (H.inputSupport l) j n hz (fun hc ↦
      hn (SelectedCycleCoherence.core_ordered l n hz hc))).self_of_nhds

/-- The native source is periodic for a periodic state. -/
private theorem native_source_periodic (H : Invariant σ x) (T : SelectedCyclePeriodicity.Periodic x)
    (l : Index B N0) (j : ℤ) (n : ℕ) (z : SelectedParticularStageControls.Native)
    (hz : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion) :
    CommonCoverSolve.PeriodicAt ((nativeData x l j).source n) z.1 :=
  SelectedCyclePeriodicity.copies_source_periodic H T
    (fun l n hn j _ hz ↦ source_inactive H l n hn j hz) l j n z hz

/-- Mode oscillation of label `l` and harmonic `j`. -/
noncomputable def nativeMode (x : CycleState (Index B N0)) (l : Index B N0) (j : ℤ) :=
  SelectedWaveRegularity.modeOscillation (nativeData x l j)
    SelectedWaveRegularityData.particularFullStrip
    (SelectedParticularStageControls.canonicalParameters (l.2,l.1)).directions
    SelectedWaveRegularity.particularChart

/-- Nonzero modes are angularly smooth. -/
private theorem native_mode_smooth (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (j : ℤ) (hj : j ≠ 0) :
    WaveStateRegularity.AngularSmooth SelectedInitialization.geometry.domain (nativeMode x l j) :=
  SelectedWaveRegularityData.particular_mode_smooth (l.2,l.1) _ _ _ _ _ j
    (native_phase H l j) (native_raw_class H hN l j hj)
    (fun n _ hz hr ↦ (native_common_boundary H l j n hz hr).1)

/-- Modes are supported in the patch. -/
private theorem native_mode_support (H : Invariant σ x) (l : Index B N0) (j : ℤ) :
    WaveStateRegularity.WaveSupport SelectedPrimary.standardRegion
      SelectedInitialization.patch.a SelectedInitialization.patch.b (nativeMode x l j) :=
  SelectedWaveRegularityData.particular_mode_support (l.2,l.1) _ _ _ _ _ j
    (fun n _ hz hr ↦ (native_common_boundary H l j n hz hr).1)

/-- Modes are periodic for a periodic state. -/
private theorem native_mode_periodic (H : Invariant σ x) (T : SelectedCyclePeriodicity.Periodic x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (l : Index B N0) (j : ℤ) :
    OscillationPeriodic SelectedPrimary.standardRegion.carrier (nativeMode x l j) :=
  SelectedWaveRegularityData.particular_mode_periodic (l.2,l.1) _ _ _ _ _ j
    (native_phase H l j) (native_source_periodic H T l j)
    (fun n hn _ hz ↦ native_inactive H hN l n hn j hz)

/-- The block oscillation is the sum of its modes. -/
theorem block_eq_modes (H : Invariant σ x) (l : Index B N0) :
    (block x l).oscillation = LabelSumBounds.fieldSum
      (fun _ ↦ ParticularWaveAssembly.modes x.coefficients.residualBand) (nativeMode x l) :=
  SelectedWaveRegularity.particularBlock_eq_modes (parameters B N0) x.coefficients
    (SelectedPrimary.commonContext B) x.state l
    (fun n ↦ (SelectedParticularDynamics.native_angular (SelectedCycleParameters.particularState x)
      (l.2,l.1) 1 n 0).radius)
    (fun n ↦ (SelectedParticularDynamics.native_angular (SelectedCycleParameters.particularState x)
      (l.2,l.1) 1 n 0).radial_field)
    (H.frequency l)

/-- The block oscillation is smooth, periodic and supported. -/
private theorem block_regular (H : Invariant σ x) (T : SelectedCyclePeriodicity.Periodic x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (l : Index B N0) :
    WaveStateRegularity.AngularSmooth SelectedInitialization.geometry.domain
      (block x l).oscillation ∧
    OscillationPeriodic SelectedPrimary.standardRegion.carrier (block x l).oscillation ∧
    WaveStateRegularity.WaveSupport SelectedPrimary.standardRegion
      SelectedInitialization.patch.a SelectedInitialization.patch.b (block x l).oscillation := by
  rw [block_eq_modes H l]
  exact SelectedWaveRegularity.finset_regular _ _ (fun j hj ↦
    ⟨native_mode_smooth H hN l j ((ParticularWaveAssembly.mem_modes _ _).mp hj).1,
      native_mode_periodic H T hN l j, native_mode_support H l j⟩)

/-- The particular velocity is smooth, periodic and supported. -/
private theorem field_regular (H : Invariant σ x) (T : SelectedCyclePeriodicity.Periodic x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    WaveStateRegularity.AngularSmooth SelectedInitialization.geometry.domain
      ((parameters B N0).particularVelocity x.coefficients
        (SelectedPrimary.commonContext B) x.state) ∧
    OscillationPeriodic SelectedPrimary.standardRegion.carrier
      ((parameters B N0).particularVelocity x.coefficients
        (SelectedPrimary.commonContext B) x.state) ∧
    WaveStateRegularity.WaveSupport SelectedPrimary.standardRegion
      SelectedInitialization.patch.a SelectedInitialization.patch.b
      ((parameters B N0).particularVelocity x.coefficients
        (SelectedPrimary.commonContext B) x.state) :=
  ⟨SelectedWaveRegularity.finite_smooth _ _ (fun l ↦ (block_regular H T hN l).1),
    SelectedWaveRegularity.finite_periodic _ _ (fun l ↦ (block_regular H T hN l).2.1),
    SelectedWaveRegularity.finite_support _ _ (fun l ↦ (block_regular H T hN l).2.2)⟩

end NativeData

section FiniteCoefficients

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A finite sum of conjugate pairs of smooth functions has smooth coefficients. -/
private theorem conjugatePair_sum_smooth {U : Set D} (s : Finset ℤ) (f : ℤ → D → ℂ)
    (hf : ∀ j ∈ s, ContDiffOn ℝ ∞ (f j) U) :
    HarmonicResidual.SmoothCoefficients U (∑ j ∈ s, ErrorHarmonics.conjugatePair j (f j)) := by
  intro m
  have he : (∑ j ∈ s, ErrorHarmonics.conjugatePair j (f j)) m =
      fun x ↦ ∑ j ∈ s, ErrorHarmonics.conjugatePair j (f j) m x := by
    funext x
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_apply]
  rw [he]
  exact ContDiffOn.sum fun j hj ↦ LocalSignedRequest.smooth_conjugatePair (hf j hj) j m

end FiniteCoefficients

section Outputs

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (Index B N0)}

/-- Parameter domain times the plane. -/
noncomputable def associatedDomain : Set (CycleSlow × Plane) :=
  SelectedCarrierTransport.parameterDomain ×ˢ Set.univ

/-- Smoothness on the native domain restricts to the zero-angle slice. -/
private theorem native_slice_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SelectedParticularStageControls.Native → E}
    (hf : ContDiffOn ℝ ∞ f (SelectedWaveRegularity.nativeDomain
      SelectedWaveRegularity.particularChart SelectedPrimary.standardRegion)) :
    ContDiffOn ℝ ∞ (fun z ↦ f (ParticularWaveAssembly.angleShuffle (z,0))) associatedDomain := by
  apply hf.comp
    (ParticularWaveAssembly.angleShuffle.contDiff.comp
      (contDiff_id.prodMk contDiff_const)).contDiffOn
  intro z hz
  exact ⟨hz.1, mem_univ _⟩

/-- Velocity coefficients of the block are smooth. -/
private theorem coefficients_smooth (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) (n : ℕ) (i : Fin 3) :
    HarmonicResidual.SmoothCoefficients SelectedInitialization.geometry.domain
      ((block x l).velocity n i) := by
  let a := SelectedParticularStageControls.assembly
    (SelectedCycleParameters.particularState x) (l.2,l.1)
  let p := SelectedParticularStageControls.canonicalParameters (l.2,l.1)
  have hh : HarmonicResidual.SmoothCoefficients associatedDomain
      ((p.updateBlock SelectedParticularStageControls.associatedStrip a.context a.state
        a.carrierBlock
        a.gaussianInput a.aliasInput x.coefficients.residualBand).velocity n i) := by
    exact conjugatePair_sum_smooth _ _ fun j hj ↦ contDiffOn_pi.mp (native_slice_smooth
      (native_corrected_smooth H hN l j ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 n)) i
  intro q
  exact (hh q).comp cycleAssoc.contDiff.contDiffOn (fun z hz ↦ ⟨hz, mem_univ _⟩)

/-- Pressure coefficients of the block are smooth. -/
private theorem pressure_coefficients_smooth (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (l : Index B N0) (n : ℕ) :
    HarmonicResidual.SmoothCoefficients SelectedInitialization.geometry.domain
      ((block x l).pressure n) := by
  let a := SelectedParticularStageControls.assembly
    (SelectedCycleParameters.particularState x) (l.2,l.1)
  let p := SelectedParticularStageControls.canonicalParameters (l.2,l.1)
  have hh : HarmonicResidual.SmoothCoefficients associatedDomain
      ((p.updateBlock SelectedParticularStageControls.associatedStrip a.context a.state
        a.carrierBlock
        a.gaussianInput a.aliasInput x.coefficients.residualBand).pressure n) := by
    exact conjugatePair_sum_smooth _ _ fun j hj ↦ native_slice_smooth
      (native_pressure_smooth H hN l j ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 n)
  intro q
  exact (hh q).comp cycleAssoc.contDiff.contDiffOn (fun z hz ↦ ⟨hz, mem_univ _⟩)

/-- Gaussian velocity coefficients are smooth. -/
private theorem gaussian_coefficients_smooth (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (l : Index B N0) (n : ℕ) (i : Fin 3) :
    HarmonicResidual.SmoothCoefficients SelectedInitialization.geometry.domain
      ((gaussianBlock x l).velocity n i) := by
  let a := SelectedParticularStageControls.assembly
    (SelectedCycleParameters.particularState x) (l.2,l.1)
  let p := SelectedParticularStageControls.canonicalParameters (l.2,l.1)
  have hh : HarmonicResidual.SmoothCoefficients associatedDomain
      ((p.gaussianBlock a.context a.state a.carrierBlock a.gaussianInput a.aliasInput
        x.coefficients.residualBand).velocity n i) := by
    exact conjugatePair_sum_smooth _ _ fun j hj ↦ contDiffOn_pi.mp (native_slice_smooth
      (native_gaussian_smooth H hN l j ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 n)) i
  intro q
  exact (hh q).comp cycleAssoc.contDiff.contDiffOn (fun z hz ↦ ⟨hz, mem_univ _⟩)

/-- The block is the stage-control output block. -/
private theorem block_eq_output (H : Invariant σ x) (l : Index B N0) :
    block x l = SelectedParticularStageControls.outputBlock
      (SelectedCycleParameters.particularState x)
      x.coefficients.residualBand (l.2,l.1) := by
  unfold SelectedParticularStageControls.outputBlock
    SelectedParticularStageControls.associatedUpdate
  rw [SelectedParticularStageControls.parameters_eq_canonical _ _
    (SelectedCycleParameters.current_frequency x l (H.carrier l))]
  rfl

/-- Good block of label `l`. -/
noncomputable def goodBlock (x : CycleState (Index B N0)) (l : Index B N0) :=
  SelectedParticularStageControls.outputGood (SelectedCycleParameters.particularState x)
    x.coefficients.residualBand (l.2,l.1)

/-- Velocity bound with exponent `1/2 + σ`. -/
private theorem amplitude_bounds (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (i : Fin 3) (j : ℤ) :
    LabelSumBounds.UniformWaveClass SelectedInitialMean.strip SelectedInitialization.envelope
      (1/2+σ) (fun l n z ↦ (block x l).velocity n i j z) := by
  have hh := ((SelectedParticularStageControls.assembled_bounds _ (preservesCarriers H)
    (native_inputSupport H) hN (native_residual H) x.coefficients.residualBand).1 i j).reindex
    (fun l : Index B N0 ↦ (l.2,l.1))
  have ht : LabelSumBounds.UniformWaveClass SelectedInitialMean.strip
    SelectedInitialization.envelope
      (1/2+σ) (fun l n z ↦ (SelectedParticularStageControls.outputBlock
        (SelectedCycleParameters.particularState x) x.coefficients.residualBand (l.2,l.1)).velocity
          n i j z) := by
    simp only [LabelSumBounds.UniformWaveClass,
      SelectedParticularStageControls.meanEnvelope_eq_primary] at hh ⊢
    exact hh
  apply ht.congr
  intro l n z _
  exact congrArg (fun b : HarmonicBlock Point ↦ b.velocity n i j z) (block_eq_output H l).symm

/-- Pressure bound with exponent `1 + σ`. -/
private theorem pressure_bounds (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℤ) :
    LabelSumBounds.UniformWaveClass SelectedInitialMean.strip SelectedInitialization.envelope
      (1+σ) (fun l n z ↦ (block x l).pressure n j z) := by
  have hh := ((SelectedParticularStageControls.assembled_bounds _ (preservesCarriers H)
    (native_inputSupport H) hN (native_residual H) x.coefficients.residualBand).2.1 j).reindex
    (fun l : Index B N0 ↦ (l.2,l.1))
  have he : (1/2:ℝ)+σ+1/2 = 1+σ := by ring
  have ht : LabelSumBounds.UniformWaveClass SelectedInitialMean.strip
    SelectedInitialization.envelope
      (1+σ) (fun l n z ↦ (SelectedParticularStageControls.outputBlock
        (SelectedCycleParameters.particularState x) x.coefficients.residualBand (l.2,l.1)).pressure
          n j z) := by
    simp only [LabelSumBounds.UniformWaveClass,
      SelectedParticularStageControls.meanEnvelope_eq_primary, he] at hh ⊢
    exact hh
  apply ht.congr
  intro l n z _
  exact congrArg (fun b : HarmonicBlock Point ↦ b.pressure n j z) (block_eq_output H l).symm

/-- Good-block bound with exponent `1 + σ - 3κ`. -/
private theorem good_bounds (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (i : Fin 3) (j : ℤ) :
    LabelSumBounds.UniformWaveClass SelectedInitialMean.strip SelectedInitialization.envelope
      (1+σ-3*ChartScales.kappa) (fun l n z ↦ (goodBlock x l).velocity n i j z) := by
  have hh := ((SelectedParticularStageControls.assembled_bounds _ (preservesCarriers H)
    (native_inputSupport H) hN (native_residual H) x.coefficients.residualBand).2.2 i j).reindex
    (fun l : Index B N0 ↦ (l.2,l.1))
  have he : (1/2:ℝ)+σ+1/2 = 1+σ := by ring
  simp only [LabelSumBounds.UniformWaveClass,
    SelectedParticularStageControls.meanEnvelope_eq_primary, he] at hh ⊢
  exact hh

/-- Gaussian bound for every exponent. -/
private theorem gaussian_bounds (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (β : ℝ) (i : Fin 3) (m : ℤ) :
    LabelSumBounds.UniformClass SelectedInitialMean.strip
      (fun _ _ z ↦ Real.sqrt (SelectedInitialMean.strip.zeta z)) β
      (fun l n z ↦ (gaussianBlock x l).velocity n i m z) := by
  have hg := SelectedParticularGaussian.gaussianBlock_all_gains _
    (fun l ↦ SelectedCycleParameters.current_frequency x (l.2,l.1) (H.carrier (l.2,l.1)))
    (native_inputSupport H) hN x.coefficients.residualBand
    (fun j hj ↦ native_source_class H j ((ParticularWaveAssembly.mem_modes _ _).mp hj).1) β i m
  have hh := (MeanBoundsReindex.uniformClass_return (s := SelectedInitialMean.strip)
    (w := fun (_ : SelectedParticularStageControls.Label B N0) _ z ↦
      Real.sqrt (SelectedInitialMean.strip.zeta z)) cycleAssoc hg).reindex
    (fun l : Index B N0 ↦ (l.2,l.1))
  apply hh.congr
  intro l n z _
  rw [SelectedParticularStageControls.parameters_eq_canonical _ _
    (SelectedCycleParameters.current_frequency x l (H.carrier l))]
  rfl

/-- The block is mode-solenoidal. -/
theorem solenoidal (H : Invariant σ x) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : Index B N0) : HarmonicWaveInteraction.ModeSolenoidal SelectedInitialMean.strip
      (SelectedPrimary.commonContext B) (block x l) := by
  rw [block_eq_output H l]
  exact SelectedParticularDynamics.cycle_modeSolenoidal (preservesCarriers H)
    (native_inputSupport H)
    hN x.coefficients.residualBand
    (fun j hj ↦ native_source_class H j ((ParticularWaveAssembly.mem_modes _ _).mp hj).1) (l.2,l.1)

/-- The good block keeps the carrier of the incoming block. -/
private theorem good_carrier (x : CycleState (Index B N0)) (l : Index B N0) :
    LabelSumBounds.SameCarrier (x.coefficients.blocks l) (goodBlock x l) := ⟨rfl,rfl,rfl⟩

/-- The good block is real. -/
private theorem good_real (x : CycleState (Index B N0)) (l : Index B N0) :
    ErrorHarmonics.RealBlock (goodBlock x l) := by
  constructor
  · intro n i j z
    exact (ParticularWaveAssembly.assembledBlock_real _ _ _ _ _ _).1 n i j (cycleAssoc z)
  · intro n j z
    exact (ParticularWaveAssembly.assembledBlock_real _ _ _ _ _ _).2 n j (cycleAssoc z)

/-- The Gaussian block is the dynamics Gaussian moved to cycle points. -/
private theorem gaussian_eq_cycle (H : Invariant σ x) (l : Index B N0) :
    gaussianBlock x l = StateReindex.block cycleAssoc
      (SelectedParticularDynamics.currentGaussian
        (SelectedCycleParameters.particularState x) (l.2,l.1)
        x.coefficients.residualBand) := by
  unfold SelectedParticularDynamics.currentGaussian
  rw [SelectedParticularStageControls.parameters_eq_canonical _ _
    (SelectedCycleParameters.current_frequency x l (H.carrier l))]
  rfl

/-- The linear field plus the residual equals the good block plus the Gaussian block. -/
private theorem field_cancellation (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (l : Index B N0)
    (n : ℕ) (z : Point × ℝ) (hz : z.1 ∈ SelectedInitialMean.strip.domain) :
    linearBlockField (SelectedPrimary.commonContext B) (x.coefficients.blocks l) (block x l) n z +
      (HarmonicResidual.residualBlock (SelectedPrimary.commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l)).oscillation n z =
      (goodBlock x l).oscillation n z + (gaussianBlock x l).oscillation n z := by
  have hh := SelectedParticularDynamics.cycle_context_linear_cancellation
    (preservesCarriers H) (native_inputSupport H) hN x.coefficients.residualBand
    (fun j hj ↦ native_source_class H j ((ParticularWaveAssembly.mem_modes _ _).mp hj).1)
    (l.2,l.1) (H.sourceBand l) n z hz
  change linearBlockField (SelectedPrimary.commonContext B) (x.coefficients.blocks l)
      (SelectedParticularStageControls.outputBlock (SelectedCycleParameters.particularState x)
        x.coefficients.residualBand (l.2,l.1)) n z +
      (HarmonicResidual.residualBlock (SelectedPrimary.commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l)
        (x.coefficients.aliasCoefficients l)).oscillation n z =
      (goodBlock x l).oscillation n z + (StateReindex.block cycleAssoc
        (SelectedParticularDynamics.currentGaussian
          (SelectedCycleParameters.particularState x) (l.2,l.1)
          x.coefficients.residualBand)).oscillation n z at hh
  rwa [← block_eq_output H l, ← gaussian_eq_cycle H l] at hh

/-- The residual plus the linear good block has exponent `1 + σ - 3κ`. -/
private theorem linear_bounds (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∀ i j, j ≠ 0 → LabelSumBounds.UniformWaveClass SelectedInitialMean.strip
      SelectedInitialization.envelope (1+σ-3*ChartScales.kappa)
      (fun l n z ↦
        (HarmonicResidual.residualBlock (SelectedPrimary.commonContext B) x.state
          (x.coefficients.blocks l) (x.coefficients.gaussian l)
          (x.coefficients.aliasCoefficients l)).velocity n i j z +
        (HarmonicWaveInteraction.linearGoodBlock (SelectedPrimary.commonContext B)
          (x.coefficients.blocks l) (block x l) (gaussianBlock x l).velocity).velocity n
            i j z) := by
  apply linearGoodBlock_cancel_uniform (SelectedPrimary.commonContext B)
    x.coefficients.blocks (block x)
    (fun l ↦ HarmonicResidual.residualBlock (SelectedPrimary.commonContext B) x.state
      (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))
    (goodBlock x) (fun l ↦ (gaussianBlock x l).velocity)
  · intro n
    exact contDiffOn_const.add ((contDiffOn_const.mul
      ((SelectedInitialization.operatorBounds_commonContext B).radialProfile.smooth 0)).smul
          contDiffOn_const)
  · intro n
    exact contDiffOn_const
  · exact (SelectedInitialization.base_bounds B).smooth
  · intro l n i j
    exact (coefficients_smooth H hN l n i j).mono SelectedInitialization.geometry.strip_subset
  · intro l n j
    exact (pressure_coefficients_smooth H hN l n j).mono
      SelectedInitialization.geometry.strip_subset
  · exact H.phase
  · exact H.angular
  · intro l n i
    exact HarmonicResidual.residualBlock_conjugate _ _ _ _ _ n i
  · intro l n i
    exact (good_real x l).1 n i
  · intro i j _
    exact good_bounds H hN i j
  · intro l n z hz θ i
    have hs : LabelSumBounds.SameCarrier (x.coefficients.blocks l)
        (HarmonicResidual.residualBlock (SelectedPrimary.commonContext B) x.state
          (x.coefficients.blocks l) (x.coefficients.gaussian l)
          (x.coefficients.aliasCoefficients l)) := ⟨rfl,rfl,rfl⟩
    rw [withCarrier_of_same hs, withCarrier_of_same (good_carrier x l)]
    change _ + _ = _ + (gaussianBlock x l).oscillation n (z,θ) i
    exact congrArg (fun f : Fin 3 → ℝ ↦ f i) (field_cancellation H hN l n (z,θ) hz)

section PressureAssembly

open HarmonicCalculus LinearWaveBounds PeriodizedWaveBounds ParticularWaveAssembly
open ParticularWaveBounds CopyAngularInvariance SelectedWaveRegularity

/-- Pressure is assembled from the same modes as velocity. -/
theorem particularBlock_pressure_eq_modes {ι : Type} (p : CycleParameters ι)
    (v : CycleCoefficients ι) (c : Context Point) (u : State Point) (l : ι)
    (hf : ∀ n, (v.blocks l).frequency n ≠ 0) :
    (p.particularBlock v c u l).oscillatoryPressure = fun n z ↦
      ∑ j ∈ modes v.residualBand,
        (mode ((particularCopyData p v c u l j).background.frequency n)
          ((particularCopyData p v c u l j).background.phase n)
          ((particularCopyData p v c u l j).common.pressure n) (particularChart z)).re := by
  have ha (j : ℤ) (n : ℕ) :
      CopyAngularInvariance.Invariant (((0 : CycleSlow), 1), (0 : Plane))
        ((particularCopyData p v c u l j).common.pressure n) := by
    apply CopyData.common_pressure_invariant
    · intro m k
      exact nativeCutoff_invariant ((0 : CycleSlow), (1 : ℝ)) _ _ k
    · intro m k
      exact complexCopyPressure_invariant (angleTangent_invariant _) (angleLift_invariant _)
        _ ((p.particular l).length_pos m).le k _
  funext n z
  unfold CycleParameters.particularBlock
  rw [StateReindex.block_pressure]
  change ((p.particular l).updateBlock _ _ _ _ _ _ _).oscillatoryPressure n
    (cycleAssoc z.1, z.2) = _
  rw [ParticularParameters.updateBlock, assembledBlock_pressure_value]
  apply Finset.sum_congr rfl
  intro j _hj
  have hi := invariant_angleShuffle (ha j n) (cycleAssoc z.1) z.2
  have hc := residualCarrier_character (p.particular l).background
    (StateReindex.block cycleAssoc.symm (v.blocks l)) j hf n (cycleAssoc z.1, z.2)
  change Complex.re (_ * _) = Complex.re
    (((particularCopyData p v c u l j).common.pressure n
      (angleShuffle (cycleAssoc z.1, z.2))) *
      carrier ((residualCarrier (p.particular l).background
        (StateReindex.block cycleAssoc.symm (v.blocks l)) j).frequency n)
        ((residualCarrier (p.particular l).background
          (StateReindex.block cycleAssoc.symm (v.blocks l)) j).phase n)
        (angleShuffle (cycleAssoc z.1, z.2)))
  rw [hc, hi]
  rfl

/-- Each particular pressure harmonic is smooth. -/
private theorem pressure_field_smooth (H : Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((parameters B N0).particularPressure x.coefficients
      (SelectedPrimary.commonContext B) x.state n)
      (SelectedInitialization.geometry.domain ×ˢ (univ : Set ℝ)) := by
  change ContDiffOn ℝ ∞ (fun z ↦ ∑ l ∈ x.coefficients.labels n,
    (block x l).oscillatoryPressure n z) _
  apply ContDiffOn.sum
  intro l _hl
  change ContDiffOn ℝ ∞ (((parameters B N0).particularBlock x.coefficients
    (SelectedPrimary.commonContext B) x.state l).oscillatoryPressure n) _
  rw [particularBlock_pressure_eq_modes _ _ _ _ _ (H.frequency l)]
  apply ContDiffOn.sum
  intro j hj
  exact SelectedWaveRegularityData.particular_mode_pressure_smooth (l.2,l.1) _ _ _ _ _ j
    (native_phase H l j)
    (native_pressure_class H hN l j ((mem_modes _ _).mp hj).1)
    (fun n _ hz hr ↦ (native_common_boundary H l j n hz hr).2) n

end PressureAssembly

/-- Every field is derived for the particular construction from
the incoming analytic invariant and its separately tracked periods. -/
theorem cycleData_of_invariant (H : Invariant σ x) (T : SelectedCyclePeriodicity.Periodic x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (_hσ : 1 / 5 ≤ σ) : Data x σ where
  amplitude := amplitude_bounds H hN
  pressure := pressure_bounds H hN
  coefficients := coefficients_smooth H hN
  pressureCoefficients := pressure_coefficients_smooth H hN
  gaussianCoefficients := gaussian_coefficients_smooth H hN
  solenoidal := solenoidal H hN
  gaussian := gaussian_bounds H hN
  field := (field_regular H T hN).1
  pressureField := pressure_field_smooth H hN
  periodic := (field_regular H T hN).2.1
  support := (field_regular H T hN).2.2
  linear := linear_bounds H hN

end Outputs

end NavierStokes.SelectedParticularCycleData
