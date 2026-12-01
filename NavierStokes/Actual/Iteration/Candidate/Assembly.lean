/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Iteration.Candidate.Construction
import NavierStokes.Actual.Stage.InitialData
import NavierStokes.Actual.Iteration.Physical.StageBounds
import NavierStokes.Iteration
import NavierStokes.Actual.Waves.ValidBands
import NavierStokes.Actual.Mean.Exterior
import NavierStokes.Actual.Iteration.Physical.PrefixFields
import NavierStokes.Actual.Iteration.StageEstimates
import NavierStokes.Actual.Signed.Physical.Exterior
import NavierStokes.Actual.Current.Particular.Assembly
import NavierStokes.Actual.Iteration.Candidate.GluedStageEstimates
import NavierStokes.Actual.Signed.Physical.WaveData
import NavierStokes.Actual.Current.SignedCurl
import NavierStokes.Actual.Signed.Physical.Coherence
import NavierStokes.Actual.Iteration.Candidate.GermEndpointInputs

/-!
# The selected candidate

The generic germ assembly of `GermCandidateAssembly` is evaluated at the chosen data. The primary
choice and the initialized mean state come from `SelectedCandidateConstruction`, and the cycle
estimates come from `SelectedStageEstimates`.

The stage sequences follow (9.15) of the paper. Stage zero is the slow base plus the finite
initialization block (primary waves and mean fields). Stage `j + 1` adds the particular correction,
the signed correction and the next mean stage of cycle `j`. Each of these pieces is smooth on
`0 < q < qbig` (Lemma 9.7), has shrinking support, vanishes near the axis and outside the active
annulus, and agrees with the chart fields of the cycle states, which feed `estimates` and
`endpoints`. The summation of Lemma 5.4 then gives `witness` (Proposition 9.9), and
`selected_witness` is its value at the selected budget and threshold.

## Main definitions

* `WitnessAt`: the forcing and blow-up properties of the periodic candidate summed with a given
  schedule of cutoff scales.
* `Witness`: `WitnessAt` for some schedule.
* `estimates`: the stage estimates of the selected run.

## Main results

* `gapped_witness`: above the geometric threshold there is a schedule `a` with `WitnessAt`, with
  `a 0` above any given bound and `G j (a j) ≤ a (j + 1)` for any given gap function `G`.
* `witness`: a `Witness` exists above the geometric threshold.
* `selected_witness`: the witness at the selected budget and threshold.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Steps 1 and 2: the representatives (9.15) on the domain of Lemma 9.7
  and their summation by Lemma 5.4.
-/
noncomputable section

namespace NavierStokes.SelectedCandidateAssembly

open Set Function Filter ProblemStatement
open CorrectionInitialization.SelectedPrimary
open scoped Topology ContDiff BigOperators

/-! ## The finite initialization block -/

/-- The vector potential of the finite initialization block without the slow base: the primary wave
potential of `InitialPhysicalData` plus the stage-zero mean stream potential. -/
noncomputable def initialPotential (B N0 : ℕ) : VelocityField :=
  InitialPhysicalData.potential B N0 + SelectedCandidateConstruction.streamMeanStages B N0 0

/-- The pressure of the finite initialization block without the slow base: the primary wave pressure
plus the stage-zero mean pressure. -/
noncomputable def initialPressure (B N0 : ℕ) : PressureField :=
  InitialPhysicalData.pressure B N0 + SelectedCandidateConstruction.pressureMeanStages B N0 0

/-- The direct azimuthal velocity of the initialization block, the stage-zero angular mean field. -/
noncomputable def initialDirect (B N0 : ℕ) : VelocityField :=
  SelectedCandidateConstruction.angularMeanStages B N0 0

/-- `initialPotential` agrees with the generic initial increment of `SelectedPhysicalStageBounds`,
fed with the primary wave data and the initial temporal and rank inputs. -/
private theorem initialPotential_eq_increment (B N0 : ℕ) :
    initialPotential B N0 = SelectedPhysicalStageBounds.initialIncrement
      (InitialPhysicalData.potentialWaveData B N0)
      (SelectedPhysicalStageBounds.initialTemporalInput B N0
        (SelectedCandidateConstruction.firstBand B N0)
          (SelectedCandidateConstruction.four_le_firstBand B N0))
      (SelectedPhysicalStageBounds.initialRankInput B N0
        (SelectedCandidateConstruction.firstBand B N0)
          (SelectedCandidateConstruction.four_le_firstBand B N0)) := by
  rw [initialPotential, SelectedCandidateConstruction.streamMeanStages_zero,
    SelectedMeanPhysicalData.initialStream_angularField]
  funext w
  change InitialPhysicalData.potential B N0 w +
      ((SelectedMeanPhysicalData.initialTemporalFamily B N0
        (SelectedCandidateConstruction.firstBand B N0)).angularField w +
       (SelectedMeanPhysicalData.initialRankFamily B N0
        (SelectedCandidateConstruction.firstBand B N0)).angularField w) = _
  exact (add_assoc _ _ _).symm

/-- The initial potential is smooth on the physical domain `0 < q < qbig`. -/
private theorem initialPotential_smooth (B N0 : ℕ) :
    ContDiffOn ℝ ∞ (initialPotential B N0) (SelectedCandidateConstruction.physicalDomain B N0) := by
  rw [initialPotential_eq_increment]
  exact SelectedPhysicalStageBounds.initialIncrement_smooth _ _ _
    outgoing.data.h_pos outgoing.data.h_lt_half le_rfl le_rfl

/-- The initial potential has shrinking support: at each point with `q < qbig` where it is nonzero,
`r/√q` stays below the outer constant. -/
theorem initialPotential_support (B N0 : ℕ) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
      (SelectedCandidateConstruction.qbig B N0) (initialPotential B N0) := by
  have hw := PhysicalStageSupport.wave_vector_support
    (InitialPhysicalData.potentialWaveData B N0)
    (qbig := SelectedCandidateConstruction.qbig B N0)
    (R := SelectedInitialization.geometry.patch.b) (by exact le_rfl)
  have hm := (SelectedMeanStageData.initial_shrinkingSupport B N0
    (SelectedCandidateConstruction.firstBand B N0) (SelectedCandidateConstruction.qbig B N0)
      le_rfl).2.2.2
  erw [SelectedMeanStageData.initialStreamSupport_field] at hm
  rw [initialPotential, SelectedCandidateConstruction.streamMeanStages_zero]
  exact PhysicalStageSupport.support_add hw hm

/-- The initial pressure has shrinking support in the same sense as `initialPotential_support`. -/
theorem initialPressure_support (B N0 : ℕ) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
      (SelectedCandidateConstruction.qbig B N0) (initialPressure B N0) := by
  have hw := PhysicalStageSupport.wave_pressure_support
    (InitialPhysicalData.pressureWaveData B N0)
    (qbig := SelectedCandidateConstruction.qbig B N0)
    (R := SelectedInitialization.geometry.patch.b) (by exact le_rfl)
  have hm := (PhysicalStageSupport.coherent_support
    (SelectedMeanPhysicalData.initialPressureFamily B N0
      (SelectedCandidateConstruction.firstBand B N0))
    (SelectedMeanStageData.nativeSupport_of_moving _
      (SelectedMeanPhysicalData.initial_pressure_moving B N0))
    (qbig := SelectedCandidateConstruction.qbig B N0) le_rfl).1
  rw [initialPressure, SelectedCandidateConstruction.pressureMeanStages_zero]
  exact PhysicalStageSupport.support_add hw hm

/-- The initial potential vanishes near the symmetry axis on the local domain `q < qbig`. -/
theorem initialPotential_axisZeroOn (B N0 : ℕ) :
    GermCandidateAssembly.AxisZeroOn
      (MixedAxisPreservation.localDomain h (SelectedCandidateConstruction.qbig B N0))
      (initialPotential B N0) := by
  have he : initialPotential B N0 = (SelectedCandidateConstruction.initialPotentialStage B N0
      (InitialPhysicalData.copyPotential B N0)).field := by
    rw [SelectedCandidateConstruction.initialPotentialStage_field,
      InitialPhysicalData.copyPotential_field]
    rfl
  rw [he]
  exact GermCandidateAssembly.potentialStage_axisZeroOn outgoing.data.h_pos
    outgoing.data.h_lt_half _

/-! ## Vanishing outside the active annulus -/

/-- Before the singular time, below `qbig` and outside the active annulus, the initial potential
and pressure vanish. -/
theorem initial_exterior (B N0 : ℕ) {w : SpaceTime}
    (ht : w ∈ PhysicalWaveSum.preterminal)
    (hq : PhysicalWaveSum.physicalQ h w ≤ SelectedCandidateConstruction.qbig B N0)
    (he : w ∉ SelectedPolarCoverage.active) :
    initialPotential B N0 w = 0 ∧ initialPressure B N0 w = 0 := by
  -- The profile coordinate `r² / (2q)` is the slow Cartesian coordinate `X`.
  have hX : PhysicalWaveSum.physicalPosition w 0 ^ 2 / (2 * PhysicalWaveSum.physicalQ h w) =
      (SlowBorelBase.cartesianChart h w).2.1 := by
    change PolarCharts.radius (PhysicalGraphBounds.radialProjection w) ^ 2 /
        (2 * PhysicalWaveSum.physicalQ h w) =
      AxisymmetricFields.radialEnergy w.2 / PhysicalWaveSum.physicalQ h w
    rw [PolarCharts.radius_sq]
    change (w.2 0 ^ 2 + w.2 1 ^ 2) / (2 * PhysicalWaveSum.physicalQ h w) =
      ((w.2 0 ^ 2 + w.2 1 ^ 2) / 2) / PhysicalWaveSum.physicalQ h w
    rw [div_div]
  have hx : InitialPhysicalData.physicalX w ∉
      Icc (NominalConeAssembly.activeLeft nominal) (NominalConeAssembly.activeRight nominal) := by
    simpa only [InitialPhysicalData.physicalX, hX,
      SelectedPolarCoverage.active, Set.mem_ofPred_eq] using he
  constructor
  · change InitialPhysicalData.potential B N0 w +
      SelectedCandidateConstruction.streamMeanStages B N0 0 w = 0
    rw [InitialPhysicalData.potential_zero_exterior B N0 ht hx,
      SelectedCandidateConstruction.streamMeanStages_zero,
      (SelectedMeanExterior.initialStream_exterior B N0
        (SelectedCandidateConstruction.firstBand B N0) ht hq he).2, add_zero]
  · change InitialPhysicalData.pressure B N0 w +
      SelectedCandidateConstruction.pressureMeanStages B N0 0 w = 0
    rw [InitialPhysicalData.pressure_zero_exterior B N0 ht hx,
      SelectedCandidateConstruction.pressureMeanStages_zero,
      (SelectedMeanExterior.initialPressure_exterior B N0
        (SelectedCandidateConstruction.firstBand B N0) ht hq he).1, add_zero]

/-! ## Stage zero, base included -/

/-- The stage-zero potential `U₀`: the final slow-base potential plus the initialization block. -/
noncomputable def zerothPotential (B N0 : ℕ) : VelocityField :=
  TailGaugePotential.entranceAlignedPotential certificate modulation upper B + initialPotential B N0

/-- The stage-zero pressure: the final slow-base pressure plus the initialization pressure. -/
noncomputable def zerothPressure (B N0 : ℕ) : PressureField :=
  AnnularSlowBase.pressure certificate modulation upper B + initialPressure B N0

/-! ## The particular fields

The valid-band representative uses the common physical floor. Its local formulas are the
current solves of the cycle, with the initializer's label order converted by
`SelectedCycleParameters.particularState`.
-/

/-- The physical wave potential of the particular correction in cycle `j`, the valid-band
representative evaluated at the common floor `firstBand`. -/
noncomputable def particularPotential (B N0 j : ℕ) : VelocityField :=
  SelectedValidBandWaves.potential (SelectedCandidateConstruction.cycle B N0 j)
    (SelectedCandidateConstruction.firstBand B N0)

/-- The physical pressure of the particular correction in cycle `j`, the valid-band representative
at the common floor `firstBand`. -/
noncomputable def particularPressure (B N0 j : ℕ) : PressureField :=
  SelectedValidBandWaves.pressure (SelectedCandidateConstruction.cycle B N0 j)
    (SelectedCandidateConstruction.firstBand B N0)

/-! ## Mean fields on the residual-comparison charts -/

/-- A point of a Cartesian chart domain at band `n` lies, after the mean graph map with the atlas
gap, in the standard slow region. -/
private theorem meanChart_mem (B N0 n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
    {w : SpaceTime}
    (hw : w ∈ SelectedPhysicalPrefixFields.cartesianChartDomain
      (SelectedCandidateConstruction.qbig B N0) n a i) :
    (PhysicalMeanJetBounds.graph h n
      ((SelectedCandidateConstruction.meanAtlas B N0).gap n) w).2.1 ∈ standardRegion.carrier := by
  have he := SelectedMeanPotentialRealization.chartPoint_eq_graph ha i h n
    (CurrentPhysicalModeGerms.commonGap n) (Nat.sub_le _ _) hw.2.1
  rw [CurrentPhysicalModeGerms.commonGap_index] at he
  change (PhysicalMeanJetBounds.graph h n (CurrentPhysicalModeGerms.commonGap n) w).2.1 ∈
    standardRegion.carrier
  rw [← he]
  exact hw.2.2.2.1.1

/-- On each Cartesian chart domain at band `n`, the curl of the primary wave potential and the
primary wave pressure are the chart wave velocity and pressure of stage zero. -/
private theorem initialWave_on_chart (B N0 n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0))
      (SelectedCandidateConstruction.chartWaveParts B N0 a i n 0)
      (SelectedPhysicalPrefixFields.cartesianChartDomain
        (SelectedCandidateConstruction.qbig B N0) n a i) ∧
    EqOn (InitialPhysicalData.pressure B N0)
      (SelectedCandidateConstruction.chartWavePressureParts B N0 a i n 0)
      (SelectedPhysicalPrefixFields.cartesianChartDomain
        (SelectedCandidateConstruction.qbig B N0) n a i) := by
  suffices ∀ w ∈ SelectedPhysicalPrefixFields.cartesianChartDomain
      (SelectedCandidateConstruction.qbig B N0) n a i,
      SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w =
        SelectedCandidateConstruction.chartWaveParts B N0 a i n 0 w ∧
      InitialPhysicalData.pressure B N0 w =
        SelectedCandidateConstruction.chartWavePressureParts B N0 a i n 0 w from
    ⟨fun w hw ↦ (this w hw).1, fun w hw ↦ (this w hw).2⟩
  intro w hw
  let z := PhysicalCurlCovariance.polarCoordinates a i w
  have hr : 0 < z.2 0 := (SelectedMeanPotentialRealization.polarCoordinates_valid ha i hw.2.1).1
  have hb : (z.1, CylindricalResidual.chart z.2) = w :=
    SelectedMeanPotentialRealization.polarCoordinates_back ha i hw.2.1
  have hs : (PhysicalMeanJetBounds.graph h n
      ((SelectedCandidateConstruction.meanAtlas B N0).gap n)
      (z.1, CylindricalResidual.chart z.2)).2.1 ∈ standardRegion.carrier := by
    rw [hb]
    exact meanChart_mem B N0 n ha i hw
  have hQ := ChartScales.Q_pos n
  let x := PhysicalResidualTZ.graphMapTZ (SelectedCandidateConstruction.graph n) z
  constructor
  · -- The stage-zero oscillation is the sum of the primary piece velocities.
    have he (j : Fin 3) : (SelectedCandidateConstruction.cycle B N0 0).state.oscillation n x j =
        ChartScales.Q n ^ CoordinateAlgebra.A h *
          CylindricalResidual.frame (-(z.2 1))
            (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
              (z.1, CylindricalResidual.chart z.2)) j := by
      change (SelectedInitialization.initialState B N0).oscillation n x j = _
      rw [SelectedInitialization.initialState_oscillation]
      exact InitialPhysicalData.velocity_chart_slow n _ z hw.1.1 hr hs j
    have hv : CyclePhysicalPrefixes.velocityMap (SelectedCandidateConstruction.graph n)
        ((SelectedCandidateConstruction.cycle B N0 0).state.oscillation n) z =
          CylindricalResidual.frame (-(z.2 1))
            (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
              (z.1, CylindricalResidual.chart z.2)) := by
      ext j
      simp only [CyclePhysicalPrefixes.velocityMap, LinearMap.coe_mk, AddHom.coe_mk,
        PhysicalResidualTZ.velocityTZ, PhysicalResidualBridge.ScaledGraph.velocity_apply]
      change ChartScales.Q n ^ (-CoordinateAlgebra.A h) *
        (SelectedCandidateConstruction.cycle B N0 0).state.oscillation n x j = _
      rw [he, ← mul_assoc, ← Real.rpow_add hQ]
      simp
    have hangle : z.2 1 = (PhysicalCurlCovariance.polarInput a i w).2 := by
      simp only [z, PhysicalCurlCovariance.polarCoordinates, AxisymmetricResidual.pack_one]
    symm
    change CyclePhysicalPrefixes.polarVelocityMap a i
      (CyclePhysicalPrefixes.velocityMap (SelectedCandidateConstruction.graph n)
        ((SelectedCandidateConstruction.cycle B N0 0).state.oscillation n)) w = _
    simp only [CyclePhysicalPrefixes.polarVelocityMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hangle]
    change CylindricalResidual.frame (z.2 1)
      (CyclePhysicalPrefixes.velocityMap (SelectedCandidateConstruction.graph n)
        ((SelectedCandidateConstruction.cycle B N0 0).state.oscillation n) z) = _
    rw [hv, CylindricalResidual.frame_inverse', hb]
  · -- The stage-zero oscillatory pressure is the sum of the primary piece pressures.
    have hp : (SelectedCandidateConstruction.cycle B N0 0).state.oscillatoryPressure n x =
        ∑ l ∈ activeLabels standardRegion B N0 n, (piece standardRegion l.2 l.1).pressure n x := by
      change (SelectedInitialization.initialState B N0).oscillatoryPressure n x =
        ∑ l ∈ (SelectedInitialization.coefficients B N0).labels n,
          (SelectedInitialization.primaryPiece l).pressure n x
      simp [SelectedInitialization.initialState, SelectedInitialization.rankState,
        SelectedInitialization.temporalState, SelectedInitialization.primaryState,
        SelectedInitialization.sourceState, CorrectionInitialization.bandSeed,
        CorrectionInitialization.GaugeInitialization.retainPressureAlias,
        VariableGaugeMean.rankStageState, VariableGaugeMean.temporalStageState,
        VariableGaugeMean.reconstructState, CorrectionState.State.addIncrement]
    have he := hp.trans (InitialPhysicalData.pressure_chart_slow n _ z hw.1.1 hr hs)
    symm
    change (ChartScales.Q n ^ (-CoordinateAlgebra.A h)) ^ 2 *
      (SelectedCandidateConstruction.cycle B N0 0).state.oscillatoryPressure n x = _
    rw [he, pow_two, ← mul_assoc, ← Real.rpow_add hQ, ← Real.rpow_add hQ,
      show -CoordinateAlgebra.A h + -CoordinateAlgebra.A h + 2 * CoordinateAlgebra.A h = 0 by ring,
      Real.rpow_zero, one_mul, hb]

/-- Every Cartesian chart domain at band `n` lies inside the dyadic band `n` of the valid band
cover. -/
private theorem chartDomain_band (B N0 n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
    {w : SpaceTime}
    (hw : w ∈ SelectedPhysicalPrefixFields.cartesianChartDomain
      (SelectedCandidateConstruction.qbig B N0) n a i) :
    w ∈ ValidDyadicBandCover.band h n := by
  apply ValidDyadicBandCover.mem_band_iff.mpr
  refine ⟨hw.1.1, ?_⟩
  have hs := (meanChart_mem B N0 n ha i hw).2
  rwa [PhysicalMeanJetBounds.graph_q_eq outgoing.data.h_pos outgoing.data.h_lt_half n
    ((SelectedCandidateConstruction.meanAtlas B N0).gap n) hw.1.1] at hs

/-- On each chart domain at a band `n ≥ firstBand`, the curl of the stage-`j` mean stream potential
equals the chart stream velocity. -/
private theorem stream_on_chart {B N0 : ℕ} (M : SelectedCandidateConstruction.MeanCycleInput B N0)
    (j n : ℕ) (hn : SelectedCandidateConstruction.firstBand B N0 ≤ n)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (SpatialCurl.spatialCurl (SelectedCandidateConstruction.streamMeanStages B N0 j))
      (SelectedCandidateConstruction.chartStreamParts B N0 a i n j)
      (SelectedPhysicalPrefixFields.cartesianChartDomain
        (SelectedCandidateConstruction.qbig B N0) n a i) := by
  intro w hw
  exact SelectedCandidateConstruction.streamMeanStages_curl_on_chart M j ha i n hn hw.1.1
    (meanChart_mem B N0 n ha i hw) hw.2.1

/-- On each chart domain at a band `n ≥ firstBand`, the stage-`j` mean pressure equals the chart
mean pressure. -/
private theorem meanPressure_on_chart {B N0 : ℕ}
    (M : SelectedCandidateConstruction.MeanCycleInput B N0)
    (j n : ℕ) (hn : SelectedCandidateConstruction.firstBand B N0 ≤ n)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (SelectedCandidateConstruction.pressureMeanStages B N0 j)
      (SelectedCandidateConstruction.chartMeanPressureParts B N0 a i n j)
      (SelectedPhysicalPrefixFields.cartesianChartDomain
        (SelectedCandidateConstruction.qbig B N0) n a i) := by
  intro w hw
  exact SelectedCandidateConstruction.pressureMeanStages_on_chart M j ha i n hn hw.1.1
    (meanChart_mem B N0 n ha i hw) hw.2.1

/-! ## The cycle run and the stage sequences -/

/-- The run data of the cycle iteration for thresholds `N0` above the geometric threshold: the
analytic invariant, the step data and the particular inputs of every cycle. -/
noncomputable def runData (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    SelectedStageEstimates.RunData B N0 where
  invariant := SelectedCyclePreservation.state_invariant B N0 hN
  step := SelectedCyclePreservation.stateStepData B N0 hN
  particular := SelectedCyclePreservation.state_particularInputs B N0 hN

/-- The mean cycle input of the iteration, produced from the invariant, the wave data and wave
transport of every cycle. -/
theorem meanCycleInput (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    SelectedCandidateConstruction.MeanCycleInput B N0 :=
  SelectedCycleCoherence.mean_input_of_transport B N0 (SelectedCandidateConstruction.firstBand B N0)
    SelectedIterationLedger.sigma SelectedCoreSupport.refinedCarrier
    (SelectedCyclePreservation.state_invariant B N0 hN)
    (SelectedCyclePreservation.state_waveData B N0 hN)
    (SelectedCyclePreservation.state_wave_transport B N0 hN)

/-- After the particular correction of cycle `j`, the mean gain result at exponent `sigma j`, with
its primitive and reconstruction. -/
private theorem postParticularResult (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    SelectedParticularMeanGain.Result (SelectedCandidateConstruction.cycle B N0 j)
      (SelectedIterationLedger.sigma j) :=
  SelectedParticularMeanGain.postParticular_gain
    (SelectedCyclePreservation.state_invariant B N0 hN j)
    (SelectedCyclePreservation.state_particularInputs B N0 hN j)
    (SelectedIterationLedger.sigma_admissible j)

/-- The physical potential of the signed correction in cycle `j`, built from the primitive of the
post-particular mean gain. -/
noncomputable def signedPotential (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) : VelocityField :=
  SelectedSignedExterior.cyclePotential (SelectedCandidateConstruction.cycle B N0 j)
    (postParticularResult B N0 hN j).primitive
    (SelectedSignedPhysicalBinding.afterParticular_pressure
      (SelectedCandidateConstruction.cycle B N0 j)
      (postParticularResult B N0 hN j).primitive)

/-- The physical pressure of the signed correction in cycle `j`. -/
noncomputable def signedPressure (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) : PressureField :=
  SelectedSignedExterior.cyclePressure (SelectedCandidateConstruction.cycle B N0 j)
    (postParticularResult B N0 hN j).primitive
    (SelectedSignedPhysicalBinding.afterParticular_pressure
      (SelectedCandidateConstruction.cycle B N0 j)
      (postParticularResult B N0 hN j).primitive)

/-- The potential increment `A_{j+1}` of cycle `j`: particular wave potential, signed potential and
the stage `j+1` mean stream potential. -/
noncomputable def positivePotential (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) : VelocityField :=
  particularPotential B N0 j + signedPotential B N0 hN j +
    SelectedCandidateConstruction.streamMeanStages B N0 (j + 1)

/-- The pressure increment `p_{j+1}` of cycle `j`: particular, signed and stage `j+1` mean pressure.
-/
noncomputable def positivePressure (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) : PressureField :=
  particularPressure B N0 j + signedPressure B N0 hN j +
    SelectedCandidateConstruction.pressureMeanStages B N0 (j + 1)

/-- The direct angular data of every stage, as angular data on the slow domain. -/
noncomputable def directData (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ℕ → DirectAngularDiagonal.AngularData
      (LocalAngularDiagonal.localSlowDomain h (SelectedCandidateConstruction.qbig B N0)) :=
  SelectedCandidateConstruction.directData (meanCycleInput B N0 hN)

/-- The potential stages of the candidate: the stage-zero potential with base, then the increments
`positivePotential`. -/
noncomputable def potentialStages (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) : ℕ → VelocityField :=
  GermCandidateAssembly.potentialStages certificate modulation upper B
    (initialPotential B N0) (positivePotential B N0 hN)

/-- The direct azimuthal velocity stages, the raw series of `directData`. -/
noncomputable def directStages (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) : ℕ → VelocityField :=
  LocalAngularDiagonal.rawSeries (directData B N0 hN)

/-- The pressure stages of the candidate: the stage-zero pressure with base, then the increments
`positivePressure`. -/
noncomputable def pressureStages (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) : ℕ → PressureField :=
  MixedCandidateAssembly.pressureStages certificate modulation upper B
    (initialPressure B N0) (positivePressure B N0 hN)

/-- Stage zero of the potential is the zeroth potential. -/
theorem potentialStages_zero (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    potentialStages B N0 hN 0 = zerothPotential B N0 := rfl

/-- Stage `j + 1` of the potential is the positive potential of index `j`. -/
private theorem potentialStages_succ (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    potentialStages B N0 hN (j + 1) = positivePotential B N0 hN j := rfl

/-- Every direct stage is the angular mean stage of the same index. -/
private theorem directStages_eq (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    directStages B N0 hN j = SelectedCandidateConstruction.angularMeanStages B N0 j :=
  SelectedCandidateConstruction.directData_field (meanCycleInput B N0 hN) j

/-- The zeroth direct stage is the initial direct field. -/
private theorem directStages_zero (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    directStages B N0 hN 0 = initialDirect B N0 := directStages_eq B N0 hN 0

/-- Stage zero of the pressure is the zeroth pressure. -/
theorem pressureStages_zero (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    pressureStages B N0 hN 0 = zerothPressure B N0 := rfl

/-- Stage `j + 1` of the pressure is the positive pressure of index `j`. -/
private theorem pressureStages_succ (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    pressureStages B N0 hN (j + 1) = positivePressure B N0 hN j := rfl

/-! ## Support, smoothness and axis germs -/

/-- The particular potential and pressure of each cycle are smooth on the physical domain. -/
private theorem particular_smooth (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    ContDiffOn ℝ ∞ (particularPotential B N0 j)
      (SelectedCandidateConstruction.physicalDomain B N0) ∧
      ContDiffOn ℝ ∞ (particularPressure B N0 j)
        (SelectedCandidateConstruction.physicalDomain B N0) :=
  SelectedValidBandWaves.fields_smooth
    (SelectedCyclePreservation.state_invariant B N0 hN j)
    (SelectedCyclePreservation.state_coherent B N0 hN j) hN
    SelectedCoreSupport.refinedCarrier_closed (fun _ _ ↦ Subset.rfl) le_rfl

/-- The particular potential and pressure of each cycle have shrinking support. -/
private theorem particular_support (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
        (SelectedCandidateConstruction.qbig B N0) (particularPotential B N0 j) ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
        (SelectedCandidateConstruction.qbig B N0) (particularPressure B N0 j) :=
  SelectedValidBandWaves.shrinking_support
    (SelectedCyclePreservation.state_invariant B N0 hN j)
    (SelectedCyclePreservation.state_coherent B N0 hN j) hN
    SelectedCoreSupport.refinedCarrier_closed (fun _ _ ↦ Subset.rfl) le_rfl

/-- Outside the active annulus, before the singular time, the signed potential and pressure have
zero germs. -/
private theorem signed_zero_germs (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) {w : SpaceTime}
    (ht : w ∈ PhysicalWaveSum.preterminal) (he : w ∉ SelectedPolarCoverage.active) :
    (signedPotential B N0 hN j =ᶠ[𝓝 w] fun _ ↦ 0) ∧
      (signedPressure B N0 hN j =ᶠ[𝓝 w] fun _ ↦ 0) :=
  SelectedSignedExterior.cycle_zero_germs _ _ _ ht he

/-- A field that vanishes before the singular time outside the active annulus has shrinking support,
because the active annulus lies below the outer constant in `r/√q`. -/
private theorem support_of_exterior_zero {V : Type*} [NormedAddCommGroup V]
    {f : SpaceTime → V} {qbig : ℝ}
    (hz : ∀ w, w ∈ PhysicalWaveSum.preterminal → w ∉ SelectedPolarCoverage.active → f w = 0) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
      qbig f := by
  intro w ht _ hn
  have ha : w ∈ SelectedPolarCoverage.active := by
    by_contra hna
    exact hn (hz w ht hna)
  have hr := ((SelectedCurrentWaveSupport.profileRadius_mem_iff_active ht).mpr ha).2.trans
    SelectedCurrentWaveSupport.rightRadius_le_patchOuterConstant
  exact (div_le_iff₀ (Real.sqrt_pos.mpr
    (PhysicalWaveSum.physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half ht))).mp hr

/-- The signed potential and pressure of each cycle have shrinking support. -/
private theorem signed_support (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
        (SelectedCandidateConstruction.qbig B N0) (signedPotential B N0 hN j) ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
        (SelectedCandidateConstruction.qbig B N0) (signedPressure B N0 hN j) :=
  ⟨support_of_exterior_zero (fun _ ht he ↦ (signed_zero_germs B N0 hN j ht he).1.eq_of_nhds),
    support_of_exterior_zero (fun _ ht he ↦ (signed_zero_germs B N0 hN j ht he).2.eq_of_nhds)⟩

/-- Each potential increment has shrinking support. -/
theorem positivePotential_support (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
      (SelectedCandidateConstruction.qbig B N0) (positivePotential B N0 hN j) :=
  PhysicalStageSupport.support_add
    (PhysicalStageSupport.support_add (particular_support B N0 hN j).1 (signed_support B N0 hN j).1)
    (SelectedCandidateConstruction.streamMeanStages_shrinkingSupport
      (meanCycleInput B N0 hN) (j + 1))

/-- Each pressure increment has shrinking support. -/
theorem positivePressure_support (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
      (SelectedCandidateConstruction.qbig B N0) (positivePressure B N0 hN j) :=
  PhysicalStageSupport.support_add
    (PhysicalStageSupport.support_add (particular_support B N0 hN j).2 (signed_support B N0 hN j).2)
    (SelectedCandidateConstruction.pressureMeanStages_shrinkingSupport
      (meanCycleInput B N0 hN) (j + 1))

/-- Each direct stage has shrinking support. -/
theorem directStages_support (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
      (SelectedCandidateConstruction.qbig B N0) (directStages B N0 hN j) := by
  rw [directStages_eq]
  exact SelectedCandidateConstruction.angularMeanStages_shrinkingSupport (meanCycleInput B N0 hN) j

/-- Each potential increment vanishes near the axis. -/
theorem positivePotential_axisZeroOn (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    GermCandidateAssembly.AxisZeroOn
      (MixedAxisPreservation.localDomain h (SelectedCandidateConstruction.qbig B N0))
      (positivePotential B N0 hN j) := by
  -- The signed potential vanishes near the axis, since the axis lies outside the active
  -- annulus, whose inner radius is positive.
  have hs : GermCandidateAssembly.AxisZeroOn
      (MixedAxisPreservation.localDomain h (SelectedCandidateConstruction.qbig B N0))
      (signedPotential B N0 hN j) := by
    intro w hw ha
    refine (signed_zero_germs B N0 hN j hw.1 fun hm ↦ ?_).1
    have hr := ((SelectedCurrentWaveSupport.profileRadius_mem_iff_active hw.1).mpr hm).1
    rw [SelectedCurrentWaveSupport.profileRadius_zero_of_axis h ha] at hr
    exact (not_le_of_gt (PrimaryTargetBounds.leftRadius_pos nominal)) hr
  have hm : GermCandidateAssembly.AxisZeroOn
      (MixedAxisPreservation.localDomain h (SelectedCandidateConstruction.qbig B N0))
      (SelectedCandidateConstruction.streamMeanStages B N0 (j + 1)) := by
    rw [← SelectedCandidateConstruction.meanStreamSupport_field (meanCycleInput B N0 hN) (j + 1)]
    exact GermCandidateAssembly.angularSupport_axisZeroOn _
  exact ((SelectedValidBandWaves.axis_zero
    (SelectedCyclePreservation.state_invariant B N0 hN j)
    (SelectedCyclePreservation.state_coherent B N0 hN j) hN
    SelectedCoreSupport.refinedCarrier_closed (fun _ _ ↦ Subset.rfl) le_rfl).add hs).add hm

/-- Each potential and pressure increment vanishes on the physical domain outside the active
annulus. -/
theorem positive_exterior (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) {w : SpaceTime}
    (hw : w ∈ SelectedCandidateConstruction.physicalDomain B N0)
    (he : w ∉ SelectedPolarCoverage.active) :
    positivePotential B N0 hN j w = 0 ∧ positivePressure B N0 hN j w = 0 := by
  have hp : (particularPotential B N0 j =ᶠ[𝓝 w] fun _ ↦ 0) ∧
      (particularPressure B N0 j =ᶠ[𝓝 w] fun _ ↦ 0) := SelectedValidBandWaves.active_zero_germs
    (SelectedCyclePreservation.state_invariant B N0 hN j)
    (SelectedCyclePreservation.state_coherent B N0 hN j) hN
    SelectedCoreSupport.refinedCarrier_closed (fun _ _ ↦ Subset.rfl) le_rfl hw he
  have hs := signed_zero_germs B N0 hN j hw.1 he
  have hm := SelectedMeanExterior.cycleStream_exterior (meanCycleInput B N0 hN) j hw.1 hw.2.le he
  have hmp := SelectedMeanExterior.cyclePressureIncrement_exterior (meanCycleInput B N0 hN) j
    hw.1 hw.2.le he
  constructor
  · simp only [positivePotential, Pi.add_apply, hp.1.eq_of_nhds,
      hs.1.eq_of_nhds, SelectedCandidateConstruction.streamMeanStages_succ (meanCycleInput B N0 hN),
      hm.2, add_zero]
  · simp only [positivePressure, Pi.add_apply, hp.2.eq_of_nhds,
      hs.2.eq_of_nhds, SelectedCandidateConstruction.pressureMeanStages_succ
        (meanCycleInput B N0 hN),
      hmp.1, add_zero]

/-- All stages vanish on the exterior domain of the residual band apart from the slow base, the
exterior input of `SelectedExteriorPrefix`. -/
theorem exteriorStages (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    SelectedExteriorPrefix.ExteriorStages B (SelectedCandidateConstruction.residualBand B N0)
      (potentialStages B N0 hN) (directStages B N0 hN) (pressureStages B N0 hN) := by
  have hsub {w : SpaceTime}
      (hw : w ∈ SelectedExteriorPrefix.exteriorDomain
        (SelectedCandidateConstruction.residualBand B N0)) :
      w ∈ SelectedCandidateConstruction.physicalDomain B N0 :=
    ⟨hw.1.1, hw.2.2.trans_le (SelectedPrimaryCovariance.Q_antitone
      (SelectedCandidateConstruction.firstBand_le_residualBand B N0))⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [potentialStages_zero]
    change _ + initialPotential B N0 w = _
    rw [(initial_exterior B N0 (hsub hw).1 (hsub hw).2.le hw.1.2).1, add_zero]
  · intro j w hw
    exact (positive_exterior B N0 hN j (hsub hw) hw.1.2).1
  · intro j w hw
    change LocalAngularDiagonal.rawSeries (SelectedCandidateConstruction.directData
      (meanCycleInput B N0 hN)) j w = 0
    rw [SelectedCandidateConstruction.directData_field]
    cases j with
    | zero =>
        rw [SelectedCandidateConstruction.angularMeanStages_zero]
        exact (SelectedMeanExterior.initialAngular_exterior B N0
          (SelectedCandidateConstruction.firstBand B N0) (hsub hw).1 (hsub hw).2.le hw.1.2).2
    | succ j =>
        rw [SelectedCandidateConstruction.angularMeanStages_succ (meanCycleInput B N0 hN)]
        exact (SelectedMeanExterior.cycleAngularIncrement_exterior (meanCycleInput B N0 hN) j
          (hsub hw).1 (hsub hw).2.le hw.1.2).2
  · intro w hw
    rw [pressureStages_zero]
    change _ + initialPressure B N0 w = _
    rw [(initial_exterior B N0 (hsub hw).1 (hsub hw).2.le hw.1.2).2, add_zero]
  · intro j w hw
    exact (positive_exterior B N0 hN j (hsub hw) hw.1.2).2

/-! ## Representations and chart realizations -/

/-- The three stage sequences are representations of the glued stage estimates for the native signed
inputs: stage zero is the initial increment with base, and stage `j+1` is particular plus signed
plus mean. -/
theorem representations (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    GluedStageEstimates.GluedRepresentations (runData B N0 hN) (meanCycleInput B N0 hN)
      (SelectedCandidateConstruction.four_le_firstBand B N0)
        (SelectedSignedWaveData.signedInputs B N0 hN)
      (SelectedCandidateConstruction.qbig B N0)
      (potentialStages B N0 hN) (directStages B N0 hN) (pressureStages B N0 hN) := by
  have hA : ∀ j, EqOn ((SelectedSignedWaveData.signedInputs B N0 hN).potential j).vector
      (signedPotential B N0 hN j) PhysicalWaveSum.preterminal :=
    SelectedSignedWaveData.signedInputs_potential_eq B N0 hN
  have hP : ∀ j, EqOn ((SelectedSignedWaveData.signedInputs B N0 hN).pressure j).pressure
      (signedPressure B N0 hN j) PhysicalWaveSum.preterminal :=
    SelectedSignedWaveData.signedInputs_pressure_eq B N0 hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _
    rw [potentialStages_zero, zerothPotential, initialPotential_eq_increment]
    rfl
  · intro w _
    rw [directStages_zero]
    rfl
  · intro w _
    rw [pressureStages_zero, zerothPressure, initialPressure,
      SelectedCandidateConstruction.pressureMeanStages_zero]
    rfl
  · intro j w hw
    rw [potentialStages_succ]
    change particularPotential B N0 j w +
      ((SelectedSignedWaveData.signedInputs B N0 hN).potential j).vector w +
        ((SelectedMeanPhysicalData.initialCycleData (meanCycleInput B N0 hN)).temporalFamily
          j).angularField w +
        ((SelectedMeanPhysicalData.initialCycleData (meanCycleInput B N0 hN)).rankFamily
          j).angularField w = _
    erw [hA j hw.1, positivePotential,
      SelectedCandidateConstruction.streamMeanStages_succ (meanCycleInput B N0 hN),
      SelectedMeanPhysicalData.CycleData.stream_angularField]
    simp only [Pi.add_apply, add_assoc]
  · intro j w _
    rw [directStages_eq, SelectedCandidateConstruction.angularMeanStages_succ
      (meanCycleInput B N0 hN)]
    rfl
  · intro j w hw
    rw [pressureStages_succ]
    change particularPressure B N0 j w +
      ((SelectedSignedWaveData.signedInputs B N0 hN).pressure j).pressure w +
        ((SelectedMeanPhysicalData.initialCycleData
          (meanCycleInput B N0 hN)).pressureIncrementFamily j).field w = _
    rw [hP j hw.1, positivePressure,
      SelectedCandidateConstruction.pressureMeanStages_succ (meanCycleInput B N0 hN)]
    rfl

/-- The state after the particular correction of each cycle is coherent. -/
private theorem postParticular_coherent (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    SelectedCycleCoherence.StateCoherent
      (SelectedParticularMeanGain.postParticular (SelectedCandidateConstruction.cycle B N0 j)) :=
  SelectedCycleCoherence.afterParticular_coherent
    (SelectedCyclePreservation.state_invariant B N0 hN j)
    (SelectedCyclePreservation.state_waveData B N0 hN j)
    (SelectedCyclePreservation.state_coherent B N0 hN j)
    (fun n m k hi ↦ (SelectedCyclePreservation.state_wave_transport B N0 hN j n m k hi).particular)

/-- On each chart domain at a band `n ≥ firstBand`, the curl of the stage-zero potential (base,
primary waves and mean stream) equals the stage-zero chart potential parts. -/
private theorem zerothPotential_on_chart (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (n : ℕ)
    (hn : SelectedCandidateConstruction.firstBand B N0 ≤ n)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (SpatialCurl.spatialCurl (zerothPotential B N0))
      (SelectedCandidateConstruction.chartPotentialParts B N0 a i n 0)
      (SelectedPhysicalPrefixFields.cartesianChartDomain
        (SelectedCandidateConstruction.qbig B N0) n a i) := by
  have hU := CutStageEstimates.physicalSublevel_open outgoing.data.h_pos
    outgoing.data.h_lt_half (SelectedCandidateConstruction.qbig B N0)
  have hb : ContDiffOn ℝ ∞
      (TailGaugePotential.entranceAlignedPotential certificate modulation upper B)
      (SelectedCandidateConstruction.physicalDomain B N0) :=
    (TailGaugePotential.entranceAlignedPotential_smooth certificate modulation upper B).mono
      (fun _ hw ↦ ⟨hw.1, mem_univ _⟩)
  have hwave : ContDiffOn ℝ ∞ (InitialPhysicalData.potential B N0)
      (SelectedCandidateConstruction.physicalDomain B N0) :=
    (InitialPhysicalData.potential_smooth B N0).mono (fun _ hw ↦ hw.1)
  have hmean := SelectedCandidateConstruction.streamMeanStages_smooth (meanCycleInput B N0 hN) 0
  intro w hw
  have hi : SpatialCurl.spatialCurl (initialPotential B N0) w =
      SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w +
        SpatialCurl.spatialCurl (SelectedCandidateConstruction.streamMeanStages B N0 0) w :=
    InitializedPhysicalBackground.spatialCurl_add_on hU hwave hmean hw.1
  calc
    _ = SpatialCurl.spatialCurl
      (TailGaugePotential.entranceAlignedPotential certificate modulation upper B) w +
        SpatialCurl.spatialCurl (initialPotential B N0) w :=
      InitializedPhysicalBackground.spatialCurl_add_on hU hb (initialPotential_smooth B N0) hw.1
    _ = SelectedCandidateConstruction.chartBaseVelocity B a i n w +
        (SelectedCandidateConstruction.chartWaveParts B N0 a i n 0 w +
          SelectedCandidateConstruction.chartStreamParts B N0 a i n 0 w) := by
      rw [SelectedCandidateConstruction.basePotential_curl_on_chart B ha i n hw.1.1 hw.2.1, hi,
        (initialWave_on_chart B N0 n ha i).1 hw,
        stream_on_chart (meanCycleInput B N0 hN) 0 n hn ha i hw]
    _ = _ := by
      rw [SelectedCandidateConstruction.chartPotentialParts_zero]
      simp only [Pi.add_apply, add_assoc]

/-- On each chart domain at a band `n ≥ firstBand`, the stage-zero pressure equals the stage-zero
chart pressure. -/
private theorem zerothPressure_on_chart (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (n : ℕ)
    (hn : SelectedCandidateConstruction.firstBand B N0 ≤ n)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (zerothPressure B N0)
      (SelectedCandidateConstruction.chartPressureStages B N0 a i n 0)
      (SelectedPhysicalPrefixFields.cartesianChartDomain
        (SelectedCandidateConstruction.qbig B N0) n a i) := by
  intro w hw
  change AnnularSlowBase.pressure certificate modulation upper B w +
    (InitialPhysicalData.pressure B N0 w +
      SelectedCandidateConstruction.pressureMeanStages B N0 0 w) = _
  rw [← SelectedCandidateConstruction.chartBasePressure_eq B ha i n hw.2.1,
    (initialWave_on_chart B N0 n ha i).2 hw,
    meanPressure_on_chart (meanCycleInput B N0 hN) 0 n hn ha i hw,
    SelectedCandidateConstruction.chartPressureParts_zero]
  simp only [Pi.add_apply, add_assoc]

/-- On each chart domain at a band `n ≥ firstBand`, the curl of the potential increment of cycle `j`
equals the chart potential parts of stage `j+1`: the curl splits into the curls of the particular,
signed and mean parts. -/
private theorem positivePotential_on_chart (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j n : ℕ)
    (hn : SelectedCandidateConstruction.firstBand B N0 ≤ n)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (SpatialCurl.spatialCurl (positivePotential B N0 hN j))
      (SelectedCandidateConstruction.chartPotentialParts B N0 a i n (j + 1))
      (SelectedPhysicalPrefixFields.cartesianChartDomain
        (SelectedCandidateConstruction.qbig B N0) n a i) := by
  have hU := CutStageEstimates.physicalSublevel_open outgoing.data.h_pos
    outgoing.data.h_lt_half (SelectedCandidateConstruction.qbig B N0)
  have hp := (particular_smooth B N0 hN j).1
  have hs : ContDiffOn ℝ ∞ (signedPotential B N0 hN j)
      (SelectedCandidateConstruction.physicalDomain B N0) :=
    ((((SelectedSignedWaveData.signedInputs B N0 hN).potential j).vector_smooth
      outgoing.data.h_pos outgoing.data.h_lt_half).mono fun _ ↦ And.left).congr
        fun _ hw ↦ (SelectedSignedWaveData.signedInputs_potential_eq B N0 hN j hw.1).symm
  have hm := SelectedCandidateConstruction.streamMeanStages_smooth (meanCycleInput B N0 hN) (j + 1)
  intro w hw
  change SpatialCurl.spatialCurl
    (fun z ↦ (particularPotential B N0 j z + signedPotential B N0 hN j z) +
      SelectedCandidateConstruction.streamMeanStages B N0 (j + 1) z) w = _
  rw [InitializedPhysicalBackground.spatialCurl_add_on hU (hp.add hs) hm hw.1]
  dsimp only
  rw [InitializedPhysicalBackground.spatialCurl_add_on hU hp hs hw.1]
  dsimp only
  -- The particular part is the local potential of the current solve, the signed part the
  -- signed chart velocity.
  have hpc : SpatialCurl.spatialCurl (particularPotential B N0 j) w = _ :=
    (SelectedValidBandWaves.potential_curl_germ
      (SelectedCyclePreservation.state_invariant B N0 hN j)
      (SelectedCyclePreservation.state_coherent B N0 hN j) hN
      SelectedCoreSupport.refinedCarrier_closed (fun _ _ ↦ Subset.rfl)
      (SelectedCandidateConstruction.firstBand B N0) n hn
      (chartDomain_band B N0 n ha i hw)).eq_of_nhds.trans
    (SelectedCurrentParticularAssembly.localPotential_curl_eqOn
      (SelectedCyclePreservation.state_invariant B N0 hN j) hN
      (SelectedCandidateConstruction.qbig B N0) n ha i hw)
  have hsc : SpatialCurl.spatialCurl (signedPotential B N0 hN j) w = _ :=
    (SelectedSignedPhysicalCoherence.cyclePotential_curl
      (SelectedCandidateConstruction.cycle B N0 j) (postParticularResult B N0 hN j).primitive
        (SelectedSignedPhysicalBinding.afterParticular_pressure _
          (postParticularResult B N0 hN j).primitive)
        (congrArg (fun u : CorrectionState.State LocalSignedRequest.Point ↦ u.pressure)
          (postParticularResult B N0 hN j).reconstructed)
        (postParticular_coherent B N0 hN j)
          (SelectedCyclePreservation.state_coherent B N0 hN j).labels
        n (fun l _ ↦ CurrentSignedCurl.amplitudeBound_of_mean l _ _
          (postParticularResult B N0 hN j).primitive (postParticularResult B N0 hN j).reconstructed
          (postParticularResult B N0 hN j).theta (postParticularResult B N0 hN j).axial) ha i) hw
  rw [hpc, hsc,
    stream_on_chart (meanCycleInput B N0 hN) (j + 1) n hn ha i hw,
    SelectedCandidateConstruction.chartPotentialParts_succ]
  simp only [SelectedCandidateConstruction.chartWaveParts, map_add, Pi.add_apply]
  rfl

/-- On each chart domain at a band `n ≥ firstBand`, the pressure increment of cycle `j` equals the
chart pressure of stage `j+1`. -/
private theorem positivePressure_on_chart (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j n : ℕ)
    (hn : SelectedCandidateConstruction.firstBand B N0 ≤ n)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (positivePressure B N0 hN j)
      (SelectedCandidateConstruction.chartPressureStages B N0 a i n (j + 1))
      (SelectedPhysicalPrefixFields.cartesianChartDomain
        (SelectedCandidateConstruction.qbig B N0) n a i) := by
  intro w hw
  change particularPressure B N0 j w + signedPressure B N0 hN j w +
    SelectedCandidateConstruction.pressureMeanStages B N0 (j + 1) w = _
  have hpp : particularPressure B N0 j w = _ := (SelectedValidBandWaves.fields_eq
    (SelectedCyclePreservation.state_invariant B N0 hN j)
    (SelectedCyclePreservation.state_coherent B N0 hN j) hN
    SelectedCoreSupport.refinedCarrier_closed (fun _ _ ↦ Subset.rfl)
    (SelectedCandidateConstruction.firstBand B N0) n hn (chartDomain_band B N0 n ha i hw)).2.trans
    (SelectedCurrentParticularAssembly.localPressure_eqOn
      (SelectedCyclePreservation.state_invariant B N0 hN j)
      (SelectedCandidateConstruction.qbig B N0) n ha i hw)
  have hsp : signedPressure B N0 hN j w = _ :=
    (SelectedSignedPhysicalCoherence.cyclePressure_eq (SelectedCandidateConstruction.cycle B N0 j)
      (postParticularResult B N0 hN j).primitive
      (SelectedSignedPhysicalBinding.afterParticular_pressure _
        (postParticularResult B N0 hN j).primitive)
      (congrArg (fun u : CorrectionState.State LocalSignedRequest.Point ↦ u.pressure)
        (postParticularResult B N0 hN j).reconstructed)
      (postParticular_coherent B N0 hN j)
        (SelectedCyclePreservation.state_coherent B N0 hN j).labels n ha i) hw
  rw [hpp, hsp,
    meanPressure_on_chart (meanCycleInput B N0 hN) (j + 1) n hn ha i hw,
    SelectedCandidateConstruction.chartPressureParts_succ]
  simp only [SelectedCandidateConstruction.chartWavePressureParts, map_add, Pi.add_apply]
  rfl

/-- Every potential, direct and pressure stage is realized in every chart at bands from the residual
band on, the chart input of `SelectedPhysicalPrefixFields`. -/
private theorem stageRealizations (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    SelectedPhysicalPrefixFields.StageRealizations B N0
      (SelectedCandidateConstruction.residualBand B N0)
      (SelectedCandidateConstruction.parameterSequence B N0)
        (SelectedCandidateConstruction.qbig B N0)
      (potentialStages B N0 hN) (directStages B N0 hN) (pressureStages B N0 hN) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn a ha i k
    have hn' := (SelectedCandidateConstruction.firstBand_le_residualBand B N0).trans hn
    cases k with
    | zero => exact zerothPotential_on_chart B N0 hN n hn' ha i
    | succ j => exact positivePotential_on_chart B N0 hN j n hn' ha i
  · intro n hn a ha i k w hw
    rw [directStages, directData, SelectedCandidateConstruction.directData_field]
    exact SelectedCandidateConstruction.angularMeanStages_on_chart (meanCycleInput B N0 hN) k ha i n
      ((SelectedCandidateConstruction.firstBand_le_residualBand B N0).trans hn) hw.1.1
      (meanChart_mem B N0 n ha i hw) hw.2.1
  · intro n hn a ha i k
    have hn' := (SelectedCandidateConstruction.firstBand_le_residualBand B N0).trans hn
    cases k with
    | zero => exact zerothPressure_on_chart B N0 hN n hn' ha i
    | succ j => exact positivePressure_on_chart B N0 hN j n hn' ha i

/-- For every `J`, the uncut prefix of the first `J + 1` stages is the physical field of cycle state
`J`, in the sense of the residual bounds `SelectedCycleResidualBounds.PhysicalData`. -/
theorem physicalData (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∀ J, SelectedCycleResidualBounds.PhysicalData B
      (SelectedCandidateConstruction.residualBand B N0)
      (SelectedCandidateConstruction.cycle B N0 J).state
      (MixedDiagonalResidual.uncutVelocity (potentialStages B N0 hN) (directStages B N0 hN) J)
      (DiagonalJetBounds.uncutPrefix (pressureStages B N0 hN) (J + 1)) :=
  SelectedPhysicalPrefixFields.physicalFields_all (stageRealizations B N0 hN)
    (exteriorStages B N0 hN)
    (SelectedCandidateConstruction.two_mul_Q_residualBand B N0).le
    (GluedStageEstimates.Representations.potential_smooth _ _ _ _ _ _ le_rfl _ _
      (representations B N0 hN) fun k ↦ (particular_smooth B N0 hN k).1)
    (GluedStageEstimates.Representations.direct_smooth _ _ _ _ _ _ le_rfl _ _
      (representations B N0 hN))
    (GluedStageEstimates.Representations.pressure_smooth _ _ _ _ _ _ le_rfl _ _
      (representations B N0 hN) fun k ↦ (particular_smooth B N0 hN k).2)
    (SelectedCandidateConstruction.cycle_representation B N0)

/-- The stage estimates of the candidate, the input of the summation of Lemma 5.4 on the common
domain `0 < q < qbig` of Lemma 9.7. -/
noncomputable def estimates (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    MixedCandidateAssembly.StageEstimates h (SelectedCandidateConstruction.qbig B N0)
      (potentialStages B N0 hN) (directStages B N0 hN) (pressureStages B N0 hN) :=
  GluedStageEstimates.gluedStageEstimates (runData B N0 hN) (meanCycleInput B N0 hN)
    (SelectedCandidateConstruction.four_le_firstBand B N0)
      (SelectedSignedWaveData.signedInputs B N0 hN)
    (SelectedCyclePreservation.state_coherent B N0 hN) le_rfl
    (SelectedCandidateConstruction.qbig_pos B N0) hN _ _ _
    (representations B N0 hN) (physicalData B N0 hN)

/-- The endpoint inputs of the three stage sequences at `q = 0`. -/
theorem endpoints (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    SelectedEndpointInputs.EndpointInputs h (SelectedCandidateConstruction.qbig B N0)
      (potentialStages B N0 hN) (directStages B N0 hN) (pressureStages B N0 hN) := by
  apply GermEndpointInputs.germ_stage_endpoints_of_initial_estimates B N0
    (SelectedCandidateConstruction.firstBand B N0)
      (SelectedCandidateConstruction.four_le_firstBand B N0)
    le_rfl (initialPotential B N0) (positivePotential B N0 hN) (directData B N0 hN)
    (initialPressure B N0) (positivePressure B N0 hN) (estimates B N0 hN)
  · intro w _
    rfl
  · intro w _
    change directStages B N0 hN 0 w = _
    rw [directStages_zero]
    rfl
  · intro w _
    rfl

/-! ## The summation witness -/

/-- The conclusion of the local summation (Proposition 9.9 and Lemma 5.4) for a given schedule
`a` of cutoff scales: `a` is a selected schedule, the cut sums `ASum`, `BSum`, `PSum` of the
potential, direct and pressure stages have smooth extensions away from `q = 0`, and there is a
smooth force `f` for which the time-activated periodic velocity and pressure built from these
sums satisfy `CandidateProperties`; the `H³` norm of the velocity blows up as `t → 1⁻`, every
derivative of `f` decays faster than any power of `1 + t`, and the jets of `f` at `t = 1` are the
boundary limits of the three sums. -/
def WitnessAt (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (a : ℕ → ℕ) :
    Prop :=
    MixedCandidateWitness.SelectedSchedule h (SelectedCandidateConstruction.qbig B N0)
      (potentialStages B N0 hN) (directStages B N0 hN) (pressureStages B N0 hN) a ∧
    let ASum := SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ h) (potentialStages B N0 hN)
    let BSum := SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ h) (directStages B N0 hN)
    let PSum := SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ h) (pressureStages B N0 hN)
    ∃ (ea : JointResidualLimits.AwayExtensions ASum)
      (eb : JointResidualLimits.AwayExtensions BSum)
      (ep : JointResidualLimits.AwayExtensions PSum),
    ∃ forcing : VelocityField,
      CandidateProperties
        (TimeLocalization.activatedVelocity (MixedPeriodicAssembly.periodicVelocity ASum BSum))
        (TimeLocalization.activatedPressure (SpatialLocalization.periodicPressure PSum)) forcing ∧
      ContDiff ℝ ∞ forcing ∧
      Tendsto (fun t ↦ PeriodicSobolev.derivativeH3Norm (fun x ↦
        TimeLocalization.activatedVelocity
          (MixedPeriodicAssembly.periodicVelocity ASum BSum) (t, x)))
        (𝓝[<] (1 : ℝ)) atTop ∧
      (∀ m : ℕ, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ^3, ∀ directions : Fin m → Fin 4, ∀ j : Fin 3,
          |(iteratedFDeriv ℝ m forcing (t, x)
            (fun i ↦ CompactForceDecay.spacetimeCoordinate (directions i))) j| ≤
              C * (1 + t) ^ (-K)) ∧
      (∀ n : ℕ, ∀ x : ℝ^3, iteratedFDeriv ℝ n forcing (1, x) =
        MixedPeriodicAssembly.boundaryLimits ASum BSum PSum ea eb ep x n)

/-- The conclusion of the local summation (Proposition 9.9 and Lemma 5.4). There is a
schedule `a` of cutoff scales such that the cut sums `ASum`, `BSum`, `PSum` of the potential,
direct and pressure stages have smooth extensions away from `q = 0`, and a smooth force `f`
for which the time-activated periodic velocity and pressure built from these sums satisfy
`CandidateProperties`. The witness also records that the `H³` norm of the velocity blows up
as `t → 1⁻`, that every derivative of `f` decays faster than any power of `1 + t`, and that
the jets of `f` at `t = 1` are the boundary limits of the three sums. -/
def Witness (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) : Prop :=
  ∃ a : ℕ → ℕ, WitnessAt B N0 hN a

/-- The local summation with a prescribed lower bound and prescribed gaps: for every threshold
`N0` above the geometric threshold, every `lower` and every gap function `G` there is a schedule
`a` with `lower ≤ a 0`, `G j (a j) ≤ a (j + 1)` and `WitnessAt B N0 hN a`, from the stage
estimates, supports, endpoint inputs and axis germs above. -/
theorem gapped_witness (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (lower : ℕ) (G : ℕ → ℕ → ℕ) :
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ WitnessAt B N0 hN a := by
  obtain ⟨a, hlower, hG, ha, ea, eb, ep, forcing, hF⟩ :=
    GermCandidateAssembly.exists_gapped_witness_of_finite_stages certificate modulation upper B
      (SelectedCandidateConstruction.qbig_pos B N0) (initialPotential B N0)
        (positivePotential B N0 hN)
      (directData B N0 hN) (initialPressure B N0) (positivePressure B N0 hN) (estimates B N0 hN)
      (initialPotential_support B N0) (positivePotential_support B N0 hN)
        (directStages_support B N0 hN)
      (initialPressure_support B N0) (positivePressure_support B N0 hN)
      (endpoints B N0 hN).potential (endpoints B N0 hN).direct (endpoints B N0 hN).pressure
      (initialPotential_axisZeroOn B N0) (positivePotential_axisZeroOn B N0 hN) lower G
  exact ⟨a, hlower, hG, ha, ea, eb, ep, forcing, hF.properties, hF.smooth, hF.h3_tendsto,
    hF.derivative_decay, hF.boundary_jets⟩

/-- The local summation produces a `Witness` for every threshold `N0` above the geometric threshold,
from the stage estimates, supports, endpoint inputs and axis germs above. -/
theorem witness (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    Witness B N0 hN := by
  obtain ⟨a, -, -, ha⟩ := gapped_witness B N0 hN 0 fun _ _ ↦ 0
  exact ⟨a, ha⟩

/-! ## The selected parameters -/

/-- The potential stages at the selected budget and threshold. -/
noncomputable def selectedPotentialStages : ℕ → VelocityField :=
  potentialStages SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold
    SelectedCandidateConstruction.selectedThreshold_geometry

/-- The direct stages at the selected budget and threshold. -/
noncomputable def selectedDirectStages : ℕ → VelocityField :=
  directStages SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold
    SelectedCandidateConstruction.selectedThreshold_geometry

/-- The pressure stages at the selected budget and threshold. -/
noncomputable def selectedPressureStages : ℕ → PressureField :=
  pressureStages SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold
    SelectedCandidateConstruction.selectedThreshold_geometry

/-- The witness at the selected budget `0` and threshold `startingThreshold 0`. -/
theorem selected_witness :
    Witness SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold
      SelectedCandidateConstruction.selectedThreshold_geometry :=
  witness SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold
    SelectedCandidateConstruction.selectedThreshold_geometry

end NavierStokes.SelectedCandidateAssembly
