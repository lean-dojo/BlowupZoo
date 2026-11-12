/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Construction.SignedStages

/-!
# Parameters of one correction cycle

A cycle of Proposition 9.6 is determined by fixed solver data: the particular parameters of
the Volterra inverse in step (i), the periodized signed parameters of step (ii), and the gauge,
temporal and rank data of steps (iii) and (iv). From these and the current coefficients the
four stages are computed in order, each followed by pressure reconstruction, and the radial
pressure alias is then refreshed. The cycle preserves the two conserved masses of (9.10), and
the mean and rank stages satisfy the constructed class bounds.

## Main definitions

* `PeriodizedSignedParameters`: the native data of one signed spatial label.
* `ParticularParameters`: the per-band data of the complex Volterra inverse.
* `CycleCoefficients`: the labeled coefficient data of the current fields.
* `CycleParameters`: the fixed solver data of one cycle.
* `CycleParameters.next`: the state after one full cycle.

## Main results

* `CycleParameters.next_oscillation`: the cycle adds the particular and signed velocities.
* `CycleParameters.next_mean`: the cycle mean after the temporal and rank increments.
* `gaugeTemporalStage_constructed`, `gaugeRankStage_constructed`: the class bounds of the
  temporal and rank stages.
* `CycleParameters.next_preserve_masses`: the cycle preserves both conserved masses.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.6: the corrections (i) to (iv) in their order, each followed by pressure
  reconstruction, and the moments (9.10).
-/

noncomputable section

namespace NavierStokes.CorrectionStep

open UniformBlockBounds (nativeStrip)
open MovingMomentBounds (GaugeSupported GaugeSupportedTriple)

open Set WeightedClasses MeanIncrementBounds
open scoped ContDiff BigOperators

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

section PeriodizedSignedConstruction

open CorrectionState VariableGaugeMean LocalSignedRequest

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {I : Type}

/-- The native data of one signed spatial label, indexed by copy `i : I` and band. All copies
share the same carrier, base and graph directions. -/
structure PeriodizedSignedParameters (D I : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  /-- The background wave coefficients shared by all copies. -/
  base : LinearWaveBounds.WaveCoefficients (D × ℝ)
  /-- The graph directions shared by all copies. -/
  directions : LinearWaveBounds.GraphDirections (D × ℝ)
  /-- The covariance matrix `H` of the signed increment. -/
  matrix : I → ℕ → D × ℝ → Mat2
  /-- The target vector `T` of the signed increment. -/
  target : I → ℕ → D × ℝ → Vec2
  /-- The mask multiplying the signed scalar amplitude. -/
  mask : I → ℕ → D × ℝ → ℝ
  /-- The homogeneous fundamental amplitude. -/
  fundamental : I → ℕ → D × ℝ → ℝ^3
  /-- The normal motion entering the projected pressure. -/
  normalMotion : I → ℕ → D × ℝ → ℝ^3
  /-- The linear action entering the projected pressure. -/
  action : I → ℕ → D × ℝ → ℝ^3 →L[ℝ] ℝ^3
  /-- The native cutoff of each copy. -/
  cutoff : I → ℕ → D × ℝ → ℝ
  /-- The angular frequency of each band. -/
  angularFrequency : ℕ → ℤ
  /-- The column of the signed increment. -/
  column : Fin 2

namespace PeriodizedSignedParameters
variable (p : PeriodizedSignedParameters D I)

/-- The wave coefficients of copy `i` on the product strip, built by
`SignedWaveUpdate.coefficients` from the base and directions of the label. -/
noncomputable def coefficients (i : I) (s : StripData D)
    (request : ℕ → D × ℝ → Vec2) : LinearWaveBounds.WaveCoefficients (D × ℝ) :=
  SignedWaveUpdate.coefficients p.base (HarmonicWaveInteraction.productStrip s) p.directions
    (p.matrix i) (p.target i) request (p.mask i) (p.fundamental i) (p.normalMotion i) (p.action i)
    p.column

/-- The copy data of the label: the signed amplitudes and projected homogeneous pressures of
all copies, with the native cutoff and no source. -/
noncomputable def copyData (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    PeriodizedWaveBounds.CopyData (D × ℝ) I where
  background := p.base
  amplitude n i := (p.coefficients i s request).amplitude n
  pressure n i := (p.coefficients i s request).pressure n
  cutoff n i := p.cutoff i n
  source := fun _ _ ↦ 0

/-- The exact block of the label: the common corrected coefficients of all copies. -/
noncomputable def exactBlock (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    HarmonicBlock D :=
  SignedWaveUpdate.blockOfCoefficients
    ((p.copyData s request).commonCorrected (HarmonicWaveInteraction.productStrip s) p.directions)
    p.angularFrequency

/-- The tangent block: the common coefficients before the curl correction. -/
noncomputable def tangentBlock (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    HarmonicBlock D :=
  SignedWaveUpdate.blockOfCoefficients (p.copyData s request).common p.angularFrequency

/-- The curl block, the exact block minus the tangent block. -/
noncomputable def curlBlock (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    HarmonicBlock D := LabelSumBounds.subBlock (p.exactBlock s request) (p.tangentBlock s request)

/-- The good part of the global coefficients, evaluated at fast phase zero. -/
noncomputable def goodBlock (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    HarmonicBlock D :=
  SignedWaveUpdate.coefficientBlock p.base.frequency (fun n x ↦ p.base.phase n (x, 0))
      p.angularFrequency
    (fun n x ↦ (p.copyData s request).globalGood (HarmonicWaveInteraction.productStrip s)
        p.directions n (x, 0))
    (fun _ _ ↦ 0)

/-- The Gaussian part of the global coefficients, evaluated at fast phase zero. -/
noncomputable def gaussianBlock (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    HarmonicBlock D :=
  SignedWaveUpdate.coefficientBlock p.base.frequency (fun n x ↦ p.base.phase n (x, 0))
      p.angularFrequency
    (fun n x ↦ (p.copyData s request).globalGaussian p.directions n (x, 0)) (fun _ _ ↦ 0)

/-- The exact and tangent blocks share frequency, phase and angular frequency. -/
private theorem exact_tangent_carrier (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    LabelSumBounds.SameCarrier (p.exactBlock s request) (p.tangentBlock s request) :=
        ⟨rfl, rfl, rfl⟩

/-- The exact oscillation splits into its tangent and curl parts. -/
theorem exactBlock_split (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    (p.exactBlock s request).oscillation =
      (p.tangentBlock s request).oscillation + (p.curlBlock s request).oscillation := by
  rw [curlBlock, LabelSumBounds.subBlock_oscillation _ _ (p.exact_tangent_carrier s request)]
  abel

/-- The exact block has band 1. -/
theorem exactBlock_band (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    (p.exactBlock s request).BandLimited 1 := SignedWaveUpdate.coefficientBlock_band _ _ _ _ _

/-- The tangent block has band 1. -/
theorem tangentBlock_band (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    (p.tangentBlock s request).BandLimited 1 := SignedWaveUpdate.coefficientBlock_band _ _ _ _ _

/-- The Gaussian block has band 1. -/
theorem gaussianBlock_band (s : StripData D) (request : ℕ → D × ℝ → Vec2) :
    (p.gaussianBlock s request).BandLimited 1 := SignedWaveUpdate.coefficientBlock_band _ _ _ _ _

end PeriodizedSignedParameters
end PeriodizedSignedConstruction

section ParticularConstruction

open CorrectionState VariableGaugeMean

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The per-band data of the complex Volterra inverse, whose interval length may vary with the
band. -/
structure ParticularParameters (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The tangent data of harmonic `j` in each band. -/
  tangent : ℤ → ℕ → CommonCoverSolve.TangentData P ℝ^3
  /-- The common-cover geometry of each band. -/
  geometry : ℕ → CommonCoverSolve.Geometry
  /-- The length of the Volterra interval in each band. -/
  length : ℕ → ℝ
  /-- Every band has positive particular-wave interval length. -/
  length_pos : ∀ n, 0 < length n
  /-- The cutoff of each band in the cover coordinates. -/
  cutoff : ℕ → Plane → ℝ
  /-- The background wave coefficients on the native coordinates. -/
  background : LinearWaveBounds.WaveCoefficients ((P × ℝ) × Plane)
  /-- The graph directions on the native coordinates. -/
  directions : LinearWaveBounds.GraphDirections ((P × ℝ) × Plane)

namespace ParticularParameters
variable (p : ParticularParameters P)

/-- The copy data of band `j` for the particular solve of step (i) of Proposition 9.6,
built from the complex Volterra inverse on the carried background. -/
noncomputable def copyData (c : Context (P × Plane)) (u : State (P × Plane))
    (b : HarmonicBlock (P × Plane))
    (G A : HarmonicResidual.BlockCoefficients (P × Plane)) (j : ℤ) :
    PeriodizedWaveBounds.CopyData ((P × ℝ) × Plane) TorusInverse.Frequency where
  background := ParticularWaveAssembly.residualCarrier p.background b j
  amplitude n k := (ParticularWaveBounds.complexCopyCoefficients
    (ParticularWaveAssembly.residualCarrier p.background b j)
    (fun n ↦ ParticularWaveAssembly.angleTangent (p.tangent j n))
    (ParticularWaveAssembly.sourceFamily c u b G A j) p.geometry (fun _ ↦ k) p.length
        p.length_pos).amplitude n
  pressure n k := (ParticularWaveBounds.complexCopyCoefficients
    (ParticularWaveAssembly.residualCarrier p.background b j)
    (fun n ↦ ParticularWaveAssembly.angleTangent (p.tangent j n))
    (ParticularWaveAssembly.sourceFamily c u b G A j) p.geometry (fun _ ↦ k) p.length
        p.length_pos).pressure n
  cutoff n k x := p.cutoff n ((p.geometry n).coordinates k x.2)
  source := ParticularWaveAssembly.sourceFamily c u b G A j

/-- The common corrected wave coefficients of band `j` on the native strip. -/
noncomputable def wave (s : StripData (P × Plane))
    (c : Context (P × Plane)) (u : State (P × Plane))
    (b : HarmonicBlock (P × Plane))
    (G A : HarmonicResidual.BlockCoefficients (P × Plane)) (j : ℤ) :
    LinearWaveBounds.WaveCoefficients ((P × ℝ) × Plane) :=
  (p.copyData c u b G A j).commonCorrected (nativeStrip s) p.directions

/-- The particular velocity and pressure block, summed over the bands up to `N`. -/
noncomputable def updateBlock (s : StripData (P × Plane))
    (c : Context (P × Plane)) (u : State (P × Plane))
    (b : HarmonicBlock (P × Plane))
    (G A : HarmonicResidual.BlockCoefficients (P × Plane)) (N : ℕ) : HarmonicBlock (P × Plane) :=
  ParticularWaveAssembly.assembledBlock N b.frequency b.phase b.angularFrequency
    (fun j n x ↦ (p.wave s c u b G A j).amplitude n (ParticularWaveAssembly.angleShuffle (x, 0)))
    (fun j n x ↦ (p.wave s c u b G A j).pressure n (ParticularWaveAssembly.angleShuffle (x, 0)))

/-- The good part of the particular block, summed over the bands up to `N`. -/
noncomputable def goodBlock (s : StripData (P × Plane))
    (c : Context (P × Plane)) (u : State (P × Plane))
    (b : HarmonicBlock (P × Plane))
    (G A : HarmonicResidual.BlockCoefficients (P × Plane)) (N : ℕ) : HarmonicBlock (P × Plane) :=
  ParticularWaveAssembly.assembledBlock N b.frequency b.phase b.angularFrequency
    (fun j n x ↦ (p.copyData c u b G A j).globalGood (nativeStrip s) p.directions n
      (ParticularWaveAssembly.angleShuffle (x, 0))) (fun _ _ _ ↦ 0)

/-- The Gaussian part of the particular block, summed over the bands up to `N`. -/
noncomputable def gaussianBlock
    (c : Context (P × Plane)) (u : State (P × Plane))
    (b : HarmonicBlock (P × Plane))
    (G A : HarmonicResidual.BlockCoefficients (P × Plane)) (N : ℕ) : HarmonicBlock (P × Plane) :=
  ParticularWaveAssembly.assembledBlock N b.frequency b.phase b.angularFrequency
    (fun j n x ↦ (p.copyData c u b G A j).globalGaussian p.directions n
      (ParticularWaveAssembly.angleShuffle (x, 0))) (fun _ _ _ ↦ 0)

/-- The particular update block has band `N`. -/
private theorem updateBlock_band (s : StripData (P × Plane))
    (c : Context (P × Plane)) (u : State (P × Plane))
    (b : HarmonicBlock (P × Plane))
    (G A : HarmonicResidual.BlockCoefficients (P × Plane)) (N : ℕ) :
    (p.updateBlock s c u b G A N).BandLimited N :=
        ParticularWaveAssembly.assembledBlock_band _ _ _ _ _ _

/-- The Gaussian particular block has band `N`. -/
theorem gaussianBlock_band
    (c : Context (P × Plane)) (u : State (P × Plane))
    (b : HarmonicBlock (P × Plane))
    (G A : HarmonicResidual.BlockCoefficients (P × Plane)) (N : ℕ) :
    (p.gaussianBlock c u b G A N).BandLimited N :=
        ParticularWaveAssembly.assembledBlock_band _ _ _ _ _ _

end ParticularParameters
end ParticularConstruction

section Cycle

open CorrectionState VariableGaugeMean

/-- The spacetime point of one cycle. -/
abbrev CyclePoint := LocalSignedRequest.Point
/-- The slow coordinates of one cycle, time and the slow plane. -/
abbrev CycleSlow := ℝ × Plane

/-- The isometry that separates the slow coordinates from the fast plane. -/
noncomputable def cycleAssoc : CyclePoint ≃ₗᵢ[ℝ] (CycleSlow × Plane) :=
  ParticularWaveBounds.liftAssoc Plane

/-- Finite labeled coefficient data of the current fields. -/
structure CycleCoefficients (ι : Type) where
  /-- The finite set of active labels in each band. -/
  labels : ℕ → Finset ι
  /-- The harmonic block of each label. -/
  blocks : ι → HarmonicBlock CyclePoint
  /-- The Gaussian error coefficients of each label. -/
  gaussian : ι → HarmonicResidual.BlockCoefficients CyclePoint
  /-- The alias error coefficients of each label. -/
  aliasCoefficients : ι → HarmonicResidual.BlockCoefficients CyclePoint
  /-- The band of the residual blocks. -/
  residualBand : ℕ

/-- The fixed geometric and solver data of a correction cycle. The sources of each stage are
computed from the state inside the stages. -/
structure CycleParameters (ι : Type) where
  /-- The gauge data of the mean stages and the pressure reconstruction. -/
  gauge : GaugeData Plane
  /-- The strip on which the cycle is estimated. -/
  strip : StripData CyclePoint
  /-- The patch of the signed stress primitive. -/
  patch : SignedStressPrimitive.Patch
  /-- The slow coordinate of the signed request. -/
  coordinate : ℝ
  /-- The time exponent of the temporal mean inverse. -/
  timeExponent : ℝ
  /-- The common index of the temporal mean inverse in each band. -/
  commonIndex : ℕ → ℕ
  /-- The axial data of the temporal and rank stages. -/
  axial : Plane × Plane
  /-- The particular parameters of each label. -/
  particular : ι → ParticularParameters CycleSlow
  /-- The periodized signed parameters of each label. -/
  signed : ι → PeriodizedSignedParameters CyclePoint TorusInverse.Frequency
  /-- The data of the rank stage. -/
  rank : RankData Plane

namespace CycleParameters
variable {ι : Type} (p : CycleParameters ι) (v : CycleCoefficients ι)
    (c : Context CyclePoint) (u : State CyclePoint)

/-- The particular block of label `l`, solved on the native coordinates and moved back
through `cycleAssoc`. -/
noncomputable def particularBlock (l : ι) : HarmonicBlock CyclePoint :=
  StateReindex.block cycleAssoc ((p.particular l).updateBlock
    (ParticularWaveBounds.reindexStrip cycleAssoc.symm p.strip)
    (StateReindex.context cycleAssoc.symm c) (StateReindex.state cycleAssoc.symm u)
    (StateReindex.block cycleAssoc.symm (v.blocks l))
    (StateReindex.blockCoefficients cycleAssoc.symm (v.gaussian l))
    (StateReindex.blockCoefficients cycleAssoc.symm (v.aliasCoefficients l)) v.residualBand)

/-- The Gaussian part of the particular block of label `l`. -/
noncomputable def particularGaussianBlock (l : ι) : HarmonicBlock CyclePoint :=
  StateReindex.block cycleAssoc ((p.particular l).gaussianBlock
    (StateReindex.context cycleAssoc.symm c) (StateReindex.state cycleAssoc.symm u)
    (StateReindex.block cycleAssoc.symm (v.blocks l))
    (StateReindex.blockCoefficients cycleAssoc.symm (v.gaussian l))
    (StateReindex.blockCoefficients cycleAssoc.symm (v.aliasCoefficients l)) v.residualBand)

/-- The particular velocity, summed over the active labels. -/
noncomputable def particularVelocity : Oscillation CyclePoint :=
  LabelSumBounds.fieldSum v.labels (fun l ↦ (p.particularBlock v c u l).oscillation)

/-- The particular pressure, summed over the active labels. -/
noncomputable def particularPressure : OscillatoryScalar CyclePoint :=
  fun n x ↦ ∑ l ∈ v.labels n, (p.particularBlock v c u l).oscillatoryPressure n x

/-- The Gaussian error of the particular solve, summed over the active labels. -/
noncomputable def particularGaussian : Oscillation CyclePoint :=
  LabelSumBounds.fieldSum v.labels (fun l ↦ (p.particularGaussianBlock v c u l).oscillation)

/-- The state after the particular solve of step (i). The mean is unchanged. -/
noncomputable def afterParticular : State CyclePoint :=
  gaugeWaveStage p.gauge c u (p.particularVelocity v c u) (p.particularPressure v c u)
    ⟨0, p.particularGaussian v c u, 0⟩

/-- The signed request, computed from the state after the particular solve. -/
noncomputable def signedRequest : ℕ → CyclePoint × ℝ → Vec2 :=
  LocalSignedRequest.fullRequest p.strip p.patch p.coordinate c (p.afterParticular v c u)

/-- The signed wave block of label `l` for the recomputed request. -/
noncomputable def signedBlock (l : ι) : HarmonicBlock CyclePoint :=
  (p.signed l).exactBlock p.strip (p.signedRequest v c u)

/-- The Gaussian part of the signed wave block of label `l`. -/
noncomputable def signedGaussianBlock (l : ι) : HarmonicBlock CyclePoint :=
  (p.signed l).gaussianBlock p.strip (p.signedRequest v c u)

/-- The signed velocity, summed over the active labels. -/
noncomputable def signedVelocity : Oscillation CyclePoint :=
  LabelSumBounds.fieldSum v.labels (fun l ↦ (p.signedBlock v c u l).oscillation)

/-- The signed pressure, summed over the active labels. -/
noncomputable def signedPressure : OscillatoryScalar CyclePoint :=
  fun n x ↦ ∑ l ∈ v.labels n, (p.signedBlock v c u l).oscillatoryPressure n x

/-- The Gaussian error of the signed stage, summed over the active labels. -/
noncomputable def signedGaussian : Oscillation CyclePoint :=
  LabelSumBounds.fieldSum v.labels (fun l ↦ (p.signedGaussianBlock v c u l).oscillation)

/-- The state after the signed wave stage of step (ii). -/
noncomputable def afterSigned : State CyclePoint :=
  gaugeWaveStage p.gauge c (p.afterParticular v c u)
    (p.signedVelocity v c u) (p.signedPressure v c u) ⟨0, p.signedGaussian v c u, 0⟩

/-- The mean increment of the temporal mean inverse of step (iii). -/
noncomputable def temporalIncrement : Triple CyclePoint :=
  temporalIncrementState p.gauge p.timeExponent p.commonIndex p.axial c (p.afterSigned v c u)

/-- The state after the temporal mean stage. -/
noncomputable def afterTemporal : State CyclePoint :=
  temporalStageState p.gauge p.timeExponent p.commonIndex p.axial c (p.afterSigned v c u)

/-- The mean increment of the gauge rank stage, the last of the four updates. -/
noncomputable def rankIncrement : Triple CyclePoint :=
  rankIncrementState p.gauge p.rank p.axial c (p.afterTemporal v c u)

/-- The state after the gauge rank stage. -/
noncomputable def afterRank : State CyclePoint :=
  rankStageState p.gauge p.rank p.axial c (p.afterTemporal v c u)

/-- The state after one cycle: the four stages, followed by replacing the old radial pressure
alias by the current one. -/
noncomputable def next : State CyclePoint :=
  State.refreshAlias (pressureAliasState p.gauge c) u (p.afterRank v c u)

/-- The block of label `l` after the cycle: the current block plus the particular and
signed blocks. -/
noncomputable def finalBlock (l : ι) : HarmonicBlock CyclePoint :=
  HarmonicWaveInteraction.addBlock
    (HarmonicWaveInteraction.addBlock (v.blocks l) (p.particularBlock v c u l))
      (p.signedBlock v c u l)

/-- Each particular block has the residual band. -/
theorem particularBlock_band (l : ι) : (p.particularBlock v c u l).BandLimited v.residualBand :=
  StateReindex.block_bandLimited cycleAssoc ((p.particular l).updateBlock_band _ _ _ _ _ _ _)

/-- Each Gaussian particular block has the residual band. -/
theorem particularGaussianBlock_band (l : ι) :
    (p.particularGaussianBlock v c u l).BandLimited v.residualBand :=
  StateReindex.block_bandLimited cycleAssoc ((p.particular l).gaussianBlock_band _ _ _ _ _ _)

/-- The final blocks are band limited by the largest of the incoming band, the residual
band and 1. -/
theorem finalBlock_band {N : ℕ} (hb : ∀ l, (v.blocks l).BandLimited N) (l : ι) :
    (p.finalBlock v c u l).BandLimited (max (max N v.residualBand) 1) :=
  twoWaveUpdates_band (hb l) (p.particularBlock_band v c u l)
    ((p.signed l).exactBlock_band p.strip (p.signedRequest v c u))

/-- The cycle adds the particular and signed velocities to the oscillation. -/
theorem next_oscillation :
    (p.next v c u).oscillation =
        u.oscillation + p.particularVelocity v c u + p.signedVelocity v c u := by
  simp only [next, State.refreshAlias, afterRank, rankStageState, afterTemporal,
    temporalStageState, afterSigned, afterParticular, gaugeWaveStage, reconstructState,
    State.addIncrement, add_zero]

/-- The cycle adds the particular and signed pressures to the oscillatory pressure. -/
theorem next_oscillatoryPressure :
    (p.next v c u).oscillatoryPressure =
      u.oscillatoryPressure + p.particularPressure v c u + p.signedPressure v c u := by
  simp only [next, State.refreshAlias, afterRank, rankStageState, afterTemporal,
    temporalStageState, afterSigned, afterParticular, gaugeWaveStage, reconstructState,
    State.addIncrement, add_zero]

/-- The cycle mean is the current mean updated by the temporal and then the rank
increment. -/
theorem next_mean :
    (p.next v c u).mean =
        updated (updated u.mean (p.temporalIncrement v c u)) (p.rankIncrement v c u) := by
  change updated (updated (p.afterSigned v c u).mean (p.temporalIncrement v c u))
    (p.rankIncrement v c u) = _
  have he : (p.afterSigned v c u).mean = u.mean := by
    simp only [afterSigned, afterParticular, gaugeWaveStage, reconstructState, State.addIncrement,
      updated_zeroTriple]
  rw [he]

/-- The cycle leaves the base error unchanged. -/
theorem next_base_error : (p.next v c u).errors.base = u.errors.base := by
  simp only [next, State.refreshAlias, afterRank, rankStageState, afterTemporal,
    temporalStageState, afterSigned, afterParticular, gaugeWaveStage, reconstructState,
    State.addIncrement, ExcludedErrors.add, ExcludedErrors.zero, add_zero]

/-- The cycle adds the particular and signed Gaussian errors. -/
theorem next_gaussian_error :
    (p.next v c u).errors.gaussian =
      u.errors.gaussian + p.particularGaussian v c u + p.signedGaussian v c u := by
  simp only [next, State.refreshAlias, afterRank, rankStageState, afterTemporal,
    temporalStageState, afterSigned, afterParticular, gaugeWaveStage, reconstructState,
    State.addIncrement, ExcludedErrors.add, ExcludedErrors.zero, add_zero]

/-- The alias error gains the temporal alias and the change in the radial pressure
alias. -/
theorem next_alias_error :
    (p.next v c u).errors.aliasError = u.errors.aliasError +
      temporalAliasState p.gauge p.timeExponent p.commonIndex c (p.afterSigned v c u) +
      (pressureAliasState p.gauge c (p.afterRank v c u) - pressureAliasState p.gauge c u) := by
  change (p.afterRank v c u).errors.aliasError + _ = _
  have he : (p.afterRank v c u).errors.aliasError = u.errors.aliasError +
      temporalAliasState p.gauge p.timeExponent p.commonIndex c (p.afterSigned v c u) := by
    simp only [afterRank, rankStageState, afterTemporal, temporalStageState, afterSigned,
        afterParticular, gaugeWaveStage, reconstructState, State.addIncrement, ExcludedErrors.add,
        ExcludedErrors.zero, add_zero]
  rw [he]

/-- Reconstructing the pressure of the next state returns its stored pressure. -/
theorem next_reconstructed :
    (reconstructState p.gauge c (p.next v c u)).pressure = (p.next v c u).pressure := rfl

end CycleParameters
end Cycle

section ConstructedTemporalStage

open CorrectionState VariableGaugeMean LocalSignedRequest

variable {coord cL cR : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, g.length n = qLength coord)

include hd hell
local notation "stageStrip" =>
    movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL

/-- The temporal mean stage has increment and pressure change in the class `H`, keeps the
cumulative bounds, smoothness and gauge support of the mean, and leaves the residuals, the axial
one corrected by the temporal alias, in the class `β`. -/
theorem gaugeTemporalStage_constructed
    {h H κ β : ℝ} (hh : 0 ≤ h) (hscale : ∀ n, ChartScales.S n ≤ L n)
    (index : ℕ → ℕ) (gap : ℕ) (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + gap)
    (axial : Plane × Plane) (c : Context Point) (u : State Point)
    (heps : c.operators.epsilon = ε)
    (hv : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hfast : ∀ n, c.operators.fastCoefficient n =
        ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h))
    (hfixed : (reconstructState g c u).pressure = u.pressure)
    (hH : 9 / 10 ≤ H) (hκ : 2 * κ ≤ 9 / 10) (hβ : β ≤ H + 1 - 2 * κ)
    (ho : OperatorBounds stageStrip c.operators κ) (hb : BaseBounds stageStrip c.base)
    (hu : CorrectionState.CumulativeBounds stageStrip u)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hbase : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hm : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) u.mean)
    (hms : GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier u.mean)
    (hW : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) (u.covariance i j))
    (hWs : ∀ i j,
        GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier (u.covariance i j))
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpθ : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.thetaResidual c n))
    (hpz : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hsθ : GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier
        (u.thetaResidual c))
    (hsz : GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier
        (u.axialResidual c))
    (hcθ : MeanClass stageStrip H (u.thetaResidual c))
    (hcz : MeanClass stageStrip H (u.axialResidual c))
    (hbarθ : MeanClass stageStrip β (meanBar (u.thetaResidual c)))
    (hbarz : MeanClass stageStrip β (meanBar (u.axialResidual c))) :
    IncrementBounds stageStrip H (temporalIncrementState g h index axial c u) ∧
    MeanClass stageStrip H (gaugeTemporalPressureChange g h index axial c u) ∧
    CorrectionState.CumulativeBounds stageStrip (temporalStageState g h index axial c u) ∧
    SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier)
        (temporalStageState g h index axial c u).mean ∧
    GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
      (temporalStageState g h index axial c u).mean ∧
    MeanClass stageStrip β ((temporalStageState g h index axial c u).thetaResidual c) ∧
    MeanClass stageStrip β
        (fun n x ↦ (temporalStageState g h index axial c u).axialResidual c n x -
      temporalAliasState g h index c u n (x, 0) 2) := by
  obtain ⟨hR, hT, hZ⟩ := temporalIncrementState_classes U g ha hd hcL hcR ε L hε hεone hL hell
    hh hscale index gap hgap axial c u heps hθ hz hpθ hpz hsz hcθ hcz
  have hi : IncrementBounds stageStrip H (temporalIncrementState g h index axial c u) :=
      ⟨hR, hT, hZ⟩
  have him := gaugeTemporalIncrement_smooth U g ha hd hell h index axial c u hθ hz hpθ hpz hsz
  have his : GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
      (temporalIncrementState g h index axial c u) := by
    have hs n := temporalIncrementState_supportedGauge U g ha hd hell c u h index axial n
      (hz n) (hpz n) (hsz n) (hsθ n)
    exact ⟨fun n ↦ (hs n).1, fun n ↦ (hs n).2.1, fun n ↦ (hs n).2.2⟩
  have hp := reconstructedMeanStage_pressure_change_mem U g ha hd hcL hcR ε L hε hεone hL hell c u
    (u.addIncrement (temporalIncrementState g h index axial c u) 0 0 0
      ⟨0, 0, temporalAliasState g h index c u⟩)
    (temporalIncrementState g h index axial c u) rfl
    (by simp only [State.addIncrement, add_zero]; rfl)
    hfixed hH hκ ho hb hu hi hop hbase hm him hms his hW hWs
  have hgain :=
      gaugeTemporalStage_mean_gain (s := stageStrip) U.isOpen (fun _ hx ↦ hx.1) g h index axial c u
    hv hfast ho hb hu hi hp (fun i j n ↦ (hW i j n).mono (fun _ hx ↦ hx.1))
    hbarθ hbarz hθ hz hpθ hpz hH hβ
  exact ⟨hi, hp, hu.of_increment rfl hi hp hH hH,
    SignedMeanGain.smooth_updated hm him, hms.updated his, hgain⟩

end ConstructedTemporalStage
section ConstructedRankStage

open CorrectionState VariableGaugeMean LocalSignedRequest
variable {coord cL cR A B : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (r : RankData Plane)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, g.length n = qLength coord)

include hd hell
local notation "stageStrip" =>
    movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL

/-- If the measured debt lies in the class `H`, the rank stage has increment and pressure
change in the class `H`, keeps the cumulative bounds, smoothness and gauge support of the mean,
and keeps the residuals, the axial one minus `aliasField`, in the class `β`. -/
theorem gaugeRankStage_constructed
    (axial : Plane × Plane) (c : Context Point) (u : State Point)
    (hg : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hparam : RankStateBounds.NormalizedParameters coord A B r U.carrier) (hB : B ≠ 0)
    (hleft : g.radial.inner < r.inner) (hright : r.outer < g.radial.outer)
    {H κ β : ℝ} (hH : 9 / 10 ≤ H) (hκ : 2 * κ ≤ 9 / 10) (hβ : β ≤ H + 1 - 2 * κ)
    (hfast : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hfixed : (reconstructState g c u).pressure = u.pressure)
    (ho : OperatorBounds stageStrip c.operators κ) (hb : BaseBounds stageStrip c.base)
    (hu : CorrectionState.CumulativeBounds stageStrip u)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hbase : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hm : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) u.mean)
    (hms : GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier u.mean)
    (hW : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) (u.covariance i j))
    (hWs : ∀ i j,
        GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier (u.covariance i j))
    (hdebt : UnweightedClass
        (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL)
      H (debt c u))
    (aliasField : ScalarField Point)
    (hθ : MeanClass stageStrip β (u.thetaResidual c))
    (hz : MeanClass stageStrip β (u.axialResidual c - aliasField)) :
    IncrementBounds stageStrip H (rankIncrementState g r axial c u) ∧
    MeanClass stageStrip H (gaugeRankPressureChange g r axial c u) ∧
    CorrectionState.CumulativeBounds stageStrip (rankStageState g r axial c u) ∧
    SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) (rankStageState g r axial c u).mean ∧
    GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
      (rankStageState g r axial c u).mean ∧
    MeanClass stageStrip β ((rankStageState g r axial c u).thetaResidual c) ∧
    MeanClass stageStrip β ((rankStageState g r axial c u).axialResidual c - aliasField) := by
  have heps : BandBound stageStrip 1 c.operators.epsilon := by
    rw [ho.epsilon_eq]
    simpa only [Real.rpow_one] using bandBound_rpow stageStrip 1
  have hi := RankStateBounds.rankIncrementState_bounds U g r ha hcL hcR ε L hε hεone hL
    c u hg hparam hB hleft hright axial heps hdebt
  obtain ⟨a, b, L₀, ha₀, hab, _, _, hLo, hHi, _⟩ :=
      qLength_reference_bounds U ha g.radial.inner_lt_outer
  have hleft₀ (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : a ≤ r.length n x * r.inner := by
    rw [hparam.length n x hx]
    exact (hLo x hx).trans (mul_le_mul_of_nonneg_left hleft.le
      (U.qLength_pos x hx).le)
  have hright₀ (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : r.length n x * r.outer ≤ b := by
    rw [hparam.length n x hx]
    exact (mul_le_mul_of_nonneg_left hright.le
      (U.qLength_pos x hx).le).trans (hHi x hx)
  have hil := hg.increment_localTriple ha₀ hab U.isOpen hleft₀ hright₀ axial
  have his : GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
      (rankIncrementState g r axial c u) := by
    have hsup n := hg.increment_supportedGauge ha₀ hab U.isOpen hleft₀ hright₀ axial n
    have enlarge {f : Point → ℝ} (n : ℕ)
        (hf : SupportedGauge r.inner r.outer (r.length n) U.carrier f) :
        SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier f := by
      intro x hx hn
      have hs := hf x hx hn
      rw [hparam.length n x.2.1 hx] at hs
      have hq := (U.qLength_pos x.2.1 hx).le
      exact ⟨(mul_le_mul_of_nonneg_left hleft.le hq).trans hs.1,
        hs.2.trans (mul_le_mul_of_nonneg_left hright.le hq)⟩
    exact ⟨fun n ↦ enlarge n (hsup n).1, fun n ↦ enlarge n (hsup n).2.1,
      fun n ↦ enlarge n (hsup n).2.2⟩
  have hp := reconstructedMeanStage_pressure_change_mem U g ha hd hcL hcR ε L hε hεone hL hell c u
    (u.addIncrement (rankIncrementState g r axial c u) 0 0 0 ExcludedErrors.zero)
    (rankIncrementState g r axial c u) rfl
    (by simp only [State.addIncrement, add_zero]; rfl)
    hfixed hH hκ ho hb hu hi hop hbase hm hil.smooth hms his hW hWs
  have hgain :=
      gaugeRankStage_mean_gain (s := stageStrip) U.isOpen (fun _ hx ↦ hx.1) g r axial c u hg ha₀
        hab
    hleft₀ hright₀ (TorusInverse.vector .temporal) hfast ho hb hu hi hp
    (fun i j n ↦ (hW i j n).mono (fun _ hx ↦ hx.1)) aliasField hθ hz hH hβ
  exact ⟨hi, hp, hu.of_increment rfl hi hp hH hH,
    SignedMeanGain.smooth_updated hm hil.smooth, hms.updated his, hgain⟩

end ConstructedRankStage

section CycleMassPreservation

open Set WeightedClasses MeanIncrementBounds CorrectionState VariableGaugeMean LocalSignedRequest
open scoped ContDiff BigOperators

namespace CycleParameters
variable {ι : Type} (p : CycleParameters ι) (v : CycleCoefficients ι)
    (c : Context CyclePoint) (u : State CyclePoint)

/-- The particular stage leaves the mean unchanged. -/
theorem afterParticular_mean : (p.afterParticular v c u).mean = u.mean :=
  gaugeWaveStage_mean _ _ _ _ _ _

/-- The signed stage leaves the mean unchanged. -/
theorem afterSigned_mean : (p.afterSigned v c u).mean = u.mean :=
  (gaugeWaveStage_mean _ _ _ _ _ _).trans (p.afterParticular_mean v c u)

/-- On the local slow region, one cycle preserves the second radial moment of the angular mean
and the first radial moment of the axial mean. -/
theorem next_preserve_masses {coord : ℝ} (U : SlowRegion coord)
    (ha : 0 < p.gauge.radial.inner) (hd : 0 < p.gauge.radial.exponent)
    (hell : ∀ n, p.gauge.length n = qLength coord)
    (hm : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) u.mean)
    (hms : GaugeSupportedTriple p.gauge.radial.inner p.gauge.radial.outer (qLength coord) U.carrier
        u.mean)
    (hθ : ∀ n, ContDiffOn ℝ ∞ ((p.afterSigned v c u).thetaResidual c n)
      (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n, ContDiffOn ℝ ∞ ((p.afterSigned v c u).axialResidual c n)
      (PhysicalMeanDomain.slowDomain U.carrier))
    (hpθ : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier ((p.afterSigned v c u).thetaResidual c n))
    (hpz : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier ((p.afterSigned v c u).axialResidual c n))
    (hsθ : GaugeSupported p.gauge.radial.inner p.gauge.radial.outer (qLength coord) U.carrier
      ((p.afterSigned v c u).thetaResidual c))
    (hsz : GaugeSupported p.gauge.radial.inner p.gauge.radial.outer (qLength coord) U.carrier
      ((p.afterSigned v c u).axialResidual c))
    (hg : LocalRankDefect.RankGeometry p.gauge p.rank U.carrier c (p.afterTemporal v c u))
    (hrlength : ∀ n x, x ∈ U.carrier → p.rank.length n x = qLength coord x)
    (hleft : p.gauge.radial.inner ≤ p.rank.inner) (hright : p.rank.outer ≤ p.gauge.radial.outer)
    (n : ℕ) {x : Plane} (hx : x ∈ U.carrier) :
    radialMoment 2 (p.next v c u).mean.angular n x = radialMoment 2 u.mean.angular n x ∧
    radialMoment 1 (p.next v c u).mean.axial n x = radialMoment 1 u.mean.axial n x := by
  have hmid :
      SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) (p.afterSigned v c u).mean := by
    rw [p.afterSigned_mean v c u]
    exact hm
  have hi := gaugeTemporalIncrement_smooth U p.gauge ha hd hell p.timeExponent p.commonIndex p.axial
    c (p.afterSigned v c u) hθ hz hpθ hpz hsz
  have him : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) (p.afterTemporal v c u).mean :=
    SignedMeanGain.smooth_updated hmid hi
  have his :
      GaugeSupportedTriple p.gauge.radial.inner p.gauge.radial.outer (qLength coord) U.carrier
      (p.temporalIncrement v c u) := by
    have hs k := temporalIncrementState_supportedGauge U p.gauge ha hd hell c (p.afterSigned v c u)
      p.timeExponent p.commonIndex p.axial k (hz k) (hpz k) (hsz k) (hsθ k)
    exact ⟨fun k ↦ (hs k).1, fun k ↦ (hs k).2.1, fun k ↦ (hs k).2.2⟩
  have hmidd :
      GaugeSupportedTriple p.gauge.radial.inner p.gauge.radial.outer (qLength coord) U.carrier
      (p.afterSigned v c u).mean := by
    rw [p.afterSigned_mean v c u]
    exact hms
  have hmids :
      GaugeSupportedTriple p.gauge.radial.inner p.gauge.radial.outer (qLength coord) U.carrier
      (p.afterTemporal v c u).mean := hmidd.updated his
  have ht := GaugeMassPreservation.temporalStage_preserve_masses_on U p.gauge ha hd hell
    p.timeExponent p.commonIndex p.axial c (p.afterSigned v c u)
    (fun k ↦ (hmid.angular k).continuousOn) (fun k ↦ (hmid.axial k).continuousOn)
    hθ hz hpθ hpz hsz n hx
  change radialMoment 2 (p.afterTemporal v c u).mean.angular n x =
      radialMoment 2 (p.afterSigned v c u).mean.angular n x ∧
    radialMoment 1 (p.afterTemporal v c u).mean.axial n x =
      radialMoment 1 (p.afterSigned v c u).mean.axial n x at ht
  rw [p.afterSigned_mean v c u] at ht
  obtain ⟨a, b, L, ha₀, hab, _, _, hLo, hHi, _⟩ :=
      qLength_reference_bounds U ha p.gauge.radial.inner_lt_outer
  have hrl (k : ℕ) (y : Plane) (hy : y ∈ U.carrier) : a ≤ p.rank.length k y * p.rank.inner := by
    rw [hrlength k y hy]
    exact (hLo y hy).trans (mul_le_mul_of_nonneg_left hleft
      (U.qLength_pos y hy).le)
  have hrr (k : ℕ) (y : Plane) (hy : y ∈ U.carrier) : p.rank.length k y * p.rank.outer ≤ b := by
    rw [hrlength k y hy]
    exact (mul_le_mul_of_nonneg_left hright
      (U.qLength_pos y hy).le).trans (hHi y hy)
  have localize {f : ScalarField Point}
      (hf : GaugeSupported p.gauge.radial.inner p.gauge.radial.outer (qLength coord) U.carrier f) :
      ∀ k, PhysicalMeanDomain.SupportedOn a b U.carrier (f k) := by
    intro k y hy hn
    exact ⟨(hLo _ hy).trans (hf k y hy hn).1, (hf k y hy hn).2.trans (hHi _ hy)⟩
  have hml : LocalRankDefect.LocalTriple a b U.carrier (p.afterTemporal v c u).mean :=
    ⟨⟨him.radial, localize hmids.radial⟩, ⟨him.angular, localize hmids.angular⟩,
      ⟨him.axial, localize hmids.axial⟩⟩
  have hr := hg.preserve_masses ha₀ hab U.isOpen hrl hrr p.axial hml n hx
  exact ⟨hr.1.trans ht.1, hr.2.trans ht.2⟩

end CycleParameters

end CycleMassPreservation

section CycleMeanCompletion

open Set WeightedClasses MeanIncrementBounds CorrectionState VariableGaugeMean LocalSignedRequest
open scoped ContDiff BigOperators

namespace CycleParameters
variable {ι : Type} (p : CycleParameters ι) (v : CycleCoefficients ι)
    (c : Context CyclePoint) (u : State CyclePoint)
    {coord cL cR A B : ℝ} (U : SlowRegion coord)
    (ha : 0 < p.gauge.radial.inner) (hd : 0 < p.gauge.radial.exponent)
    (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, p.gauge.length n = qLength coord)

include hd hell
local notation "stageStrip" =>
    movingStripData U p.gauge.radial.inner p.gauge.radial.outer cL cR ha hcL hcR ε L hε hεone hL
local notation "slowStrip" =>
    PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL
local notation "signedState" => p.afterSigned v c u
local notation "temporalState" => p.afterTemporal v c u

end CycleParameters

end CycleMeanCompletion

section PeriodizedNativeBounds

open Set Filter WeightedClasses CorrectionState
open scoped ContDiff Topology

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

namespace PeriodizedSignedParameters

variable (p : PeriodizedSignedParameters D I) (s : StripData D)

variable {p s} {P : ℕ → D → ℝ} {κ β : ℝ}

/-- Where the mask of copy `i` vanishes, the raw amplitude and pressure vanish. -/
theorem raw_zero_of_mask (request : ℕ → D × ℝ → Vec2)
    (n : ℕ) (i : I) (x : D × ℝ) (hm : p.mask i n x = 0) :
    (p.copyData s request).amplitude n i x = 0 ∧ (p.copyData s request).pressure n i x = 0 := by
  simp [copyData, coefficients, SignedWaveUpdate.coefficients,
    SignedWaveUpdate.homogeneousCoefficients, SignedWaveUpdate.signedVector,
        SignedWaveUpdate.signedScalar,
    hm, ParticularWaveBounds.projectedPressure, TangentProjection.pressureCoefficient]

/-- Where the mask of copy `i` vanishes near `x`, the localized amplitude and pressure
vanish near `x`. -/
theorem localized_zero_of_mask (request : ℕ → D × ℝ → Vec2)
    {n : ℕ} {i : I} {x : D × ℝ} (hm : p.mask i n =ᶠ[𝓝 x] fun _ ↦ 0) :
    ((p.copyData s request).localized i).amplitude n =ᶠ[𝓝 x] (fun _ ↦ 0) ∧
    ((p.copyData s request).localized i).pressure n =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  constructor
  · filter_upwards [hm] with y hy
    change p.cutoff i n y • (p.copyData s request).amplitude n i y = 0
    rw [(raw_zero_of_mask request n i y hy).1, smul_zero]
  · filter_upwards [hm] with y hy
    change (p.cutoff i n y : ℂ) * (p.copyData s request).pressure n i y = 0
    rw [(raw_zero_of_mask request n i y hy).2, mul_zero]

end PeriodizedSignedParameters

namespace ParticularParameters

open CommonCoverSolve TorusInverse

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (p : ParticularParameters Q) (s : StripData (Q × Plane))
    (c : Context (Q × Plane)) (u : State (Q × Plane)) (b : HarmonicBlock (Q × Plane))
    (G A : HarmonicResidual.BlockCoefficients (Q × Plane)) (j : ℤ)

/-- The tangent data of band `j` on the native coordinates. -/
noncomputable def nativeTangent : ℕ → TangentData (Q × ℝ) ℝ^3 :=
  fun n ↦ ParticularWaveAssembly.angleTangent (p.tangent j n)

variable {p s c u b G A j} {W : ℕ → (Q × ℝ) × Plane → ℝ} {α κ : ℝ}

end ParticularParameters

end PeriodizedNativeBounds

end NavierStokes.CorrectionStep
