/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Particular.Coherence.StageControls
import NavierStokes.Original.Waves.Physical.ResidualNaturality
import NavierStokes.Original.Actual.Initial.Coherence
import NavierStokes.Waves.Particular.Wave.Bounds

/-!
# Native reference data from the common-cover state

The cycle state at the reference band is written in that band's common cover, while the
reference Volterra geometry uses the native cover. Wave coefficients and graph directions pull
back through an invertible linear map (`pullWave`, `pullDirections`), and the inverse cover
power `inverseCover` changes the fast coordinate. Copy solves depend on the source only through
one parameter fiber (`copyVelocity_source_congr`, `commonVelocity_source_congr`,
`commonPressure_source_congr`), so the band data of the cycle state can be compared with the
native reference through the state and block comparisons of the physical recurrence
(`StateComparison`, `BlockComparison`).

## Main definitions

* `inverseCover`: the inverse of the `k`-th cover power on the fast coordinate.
* `StateComparison`, `BlockComparison`: the band comparisons of the physical recurrence.
* `currentCoefficients`: the common wave coefficients of the current source.

## Main results

* `commonVelocity_source_congr`, `commonPressure_source_congr`: fiber locality of the common
  copy solve.
* `assembly_source`: the stage assembly reads the common residual source of the cycle state.
* `carrier_phase_rebase`: the algebraic identity behind the phase rebase.
-/

noncomputable section

namespace NavierStokes.SelectedReferenceRebase

open Set Function Filter WeightedClasses CorrectionState HarmonicFields HarmonicCalculus
open CommonCoverSolve TorusInverse PhysicalParticularWave
open scoped ContDiff Topology BigOperators ComplexConjugate

/-! ## Pullback of a state through an invertible linear map -/

section Pullback

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pullback of wave coefficients. -/
noncomputable def pullWave (e : D ≃L[ℝ] E) (a : LinearWaveBounds.WaveCoefficients E) :
    LinearWaveBounds.WaveCoefficients D where
  radius n x := a.radius n (e x)
  radialBase n x := a.radialBase n (e x)
  frequencyBase n x := a.frequencyBase n (e x)
  axialBase n x := a.axialBase n (e x)
  phase n x := a.phase n (e x)
  amplitude n x := a.amplitude n (e x)
  pressure n x := a.pressure n (e x)
  frequency := a.frequency

/-- Pullback of graph directions. -/
noncomputable def pullDirections (e : D ≃L[ℝ] E) (d : LinearWaveBounds.GraphDirections E) :
    LinearWaveBounds.GraphDirections D where
  radial := e.symm d.radial
  auxiliary := e.symm d.auxiliary
  axial := e.symm d.axial
  angular := e.symm d.angular
  slow := e.symm d.slow
  fast := e.symm d.fast
  radialScale := d.radialScale
  fastScale := d.fastScale
  radialProfile x := d.radialProfile (e x)

end Pullback

/-! ## The inverse cover power -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The inverse of the `k`-th cover power on the fast coordinate. -/
noncomputable def inverseCover (k : ℕ) : (P × Plane) ≃L[ℝ] (P × Plane) :=
  (ContinuousLinearEquiv.refl ℝ P).prodCongr (coverPower k).symm

/-- Evaluation of the inverse cover. -/
@[simp] theorem inverseCover_apply (k : ℕ) (x : P × Plane) :
    inverseCover k x = (x.1, (coverPower k).symm x.2) := rfl

/-- Evaluation of the inverse of the inverse cover. -/
@[simp] theorem inverseCover_symm_apply (k : ℕ) (x : P × Plane) :
    (inverseCover (P := P) k).symm x = (x.1, coverPower k x.2) := rfl

/-! ## Associated coordinates and the reference frame -/

open CorrectionInitialization CorrectionInitialization.SelectedPrimary

variable {B N0 : ℕ}

/-! The native reference has its own frame and phase. -/

/-- Evaluation of the inverse of `associatedToLift`. -/
@[simp] theorem associatedToLift_symm_apply (z : PhysicalResidualBridge.Lift) :
    PhysicalResidualNaturality.associatedToLift.symm z =
      ((z.1, (z.2.1.2, z.2.1.1)), z.2.2) := rfl

/-- Evaluation of `cycleAssoc`. -/
@[simp] theorem cycleAssoc_apply (z : CorrectionStep.CyclePoint) :
    CorrectionStep.cycleAssoc z = ((z.1, z.2.1), z.2.2) := rfl

/-- Evaluation of the inverse of `cycleAssoc`. -/
@[simp] theorem cycleAssoc_symm_apply (z : PhysicalResidualNaturality.Associated) :
    CorrectionStep.cycleAssoc.symm z = (z.1.1, (z.1.2, z.2)) := rfl

/-- The frame of the associated context is the associated frame of the band. -/
theorem associatedContext_frame (B n : ℕ) :
    HarmonicResidual.contextFrame (SelectedParticularStageControls.associatedContext (B := B)) n =
      PhysicalResidualNaturality.associatedFrame h (ChartScales.Q n) (CommonWindow.index h n) := by
  rw [SelectedParticularStageControls.associatedContext, StateReindex.contextFrame_pull]
  unfold StateReindex.frame StateReindex.vector ParticularWaveBounds.reindexVector
    PhysicalResidualNaturality.associatedFrame PhysicalResidualNaturality.commonFrame
  congr 1
  · funext x
    simp [HarmonicResidual.contextFrame, commonContext, CommonBaseContext.context,
      CommonBaseContext.operators, CorrectionState.graphOperators, CommonBaseContext.reconstruction,
      CommonBaseContext.radialFrequency, PhysicalResidualBridge.ScaledGraph.radial,
      PhysicalResidualBridge.commonGraph, GraphCalculus.radialSpeed, RadialPullback.radialJacobian,
        PhysicalGraphBounds.radialDirection, TorusInverse.vector, StateReindex.vector,
          ParticularWaveBounds.reindexVector,
      PhysicalResidualNaturality.associatedToLift_apply]
    rfl
  · funext x
    simp [HarmonicResidual.contextFrame, commonContext, CommonBaseContext.context,
      CommonBaseContext.operators, CorrectionState.graphOperators, ChartScales.epsilon,
      PhysicalResidualBridge.ScaledGraph.axial, PhysicalResidualBridge.commonGraph,
        StateReindex.vector, ParticularWaveBounds.reindexVector]
  · funext x
    simp [HarmonicResidual.contextFrame, commonContext, CommonBaseContext.context,
      CommonBaseContext.operators, CorrectionState.graphOperators,
        CommonBaseContext.fastCoefficient,
      PhysicalResidualBridge.ScaledGraph.temporal, PhysicalResidualBridge.commonGraph,
        StateReindex.vector, ParticularWaveBounds.reindexVector,
      PhysicalGraphBounds.timeDirection, TorusInverse.vector, ChartScales.epsilon]

/-! ## Dependence of a copy solve on one complete parameter fiber -/

section FiberLocality

open ParticularWaveBounds

variable {Q : Type}

/-- The real copy solve over `q` depends only on the source on the fiber over `q`. -/
private theorem real_copySolve_source_congr (t : TangentData Q ℝ^3)
    (f g : Q × Plane → ComplexVector) (G : Geometry) {a b : ℝ} (hab : a ≤ b)
    (q : Q) (hf : ∀ Y, f (q, Y) = g (q, Y)) (copy : Frequency) (Y : Plane) :
    (realData t f).linearData.copySolve G hab copy (q, Y) =
      (realData t g).linearData.copySolve G hab copy (q, Y) := by
  apply CopySolveCompatibility.anchoredSolve_eq_of_sameInputs
  refine ⟨fun _ ↦ rfl, ?_⟩
  intro z Z
  change t.linearData.forcingMap (q, z) (realPart (f (q, Z))) =
    t.linearData.forcingMap (q, z) (realPart (g (q, Z)))
  rw [hf Z]

/-- The imaginary copy solve over `q` depends only on the source on the fiber over `q`. -/
private theorem imag_copySolve_source_congr (t : TangentData Q ℝ^3)
    (f g : Q × Plane → ComplexVector) (G : Geometry) {a b : ℝ} (hab : a ≤ b)
    (q : Q) (hf : ∀ Y, f (q, Y) = g (q, Y)) (copy : Frequency) (Y : Plane) :
    (imagData t f).linearData.copySolve G hab copy (q, Y) =
      (imagData t g).linearData.copySolve G hab copy (q, Y) := by
  apply CopySolveCompatibility.anchoredSolve_eq_of_sameInputs
  refine ⟨fun _ ↦ rfl, ?_⟩
  intro z Z
  change t.linearData.forcingMap (q, z) (imagPart (f (q, Z))) =
    t.linearData.forcingMap (q, z) (imagPart (g (q, Z)))
  rw [hf Z]

/-- The complex copy velocity over `q` depends only on the source on the fiber over `q`. -/
theorem copyVelocity_source_congr (t : TangentData Q ℝ^3)
    (f g : Q × Plane → ComplexVector) (G : Geometry) {a b : ℝ} (hab : a ≤ b)
    (q : Q) (hf : ∀ Y, f (q, Y) = g (q, Y)) (copy : Frequency) (Y : Plane) :
    complexCopyVelocity t f G hab copy (q, Y) = complexCopyVelocity t g G hab copy (q, Y) := by
  simp only [complexCopyVelocity, copyVelocity, real_copySolve_source_congr t f g G hab q hf,
    imag_copySolve_source_congr t f g G hab q hf]

/-- The common velocity over `q` depends only on the source on the fiber over `q`. -/
theorem commonVelocity_source_congr (t : TangentData Q ℝ^3)
    (f g : Q × Plane → ComplexVector) (G : Geometry) {a b : ℝ} (hab : a ≤ b)
    (cutoff : Plane → ℝ) (q : Q) (hf : ∀ Y, f (q, Y) = g (q, Y)) (Y : Plane) :
    ParticularWaveBounds.commonVelocity t f G hab cutoff (q, Y) =
      ParticularWaveBounds.commonVelocity t g G hab cutoff (q, Y) := by
  exact tsum_congr fun copy ↦ congrArg (fun v ↦ cutoff (G.coordinates copy Y) • v)
    (copyVelocity_source_congr t f g G hab q hf copy Y)

/-- The common pressure over `q` depends only on the source on the fiber over `q`. -/
theorem commonPressure_source_congr (t : TangentData Q ℝ^3)
    (f g : Q × Plane → ComplexVector) (G : Geometry) {a b : ℝ} (hab : a ≤ b)
    (cutoff : Plane → ℝ) (K : ℝ) (q : Q) (hf : ∀ Y, f (q, Y) = g (q, Y)) (Y : Plane) :
    ParticularWaveBounds.commonPressure t f G hab cutoff K (q, Y) =
      ParticularWaveBounds.commonPressure t g G hab cutoff K (q, Y) := by
  refine tsum_congr fun copy ↦ congrArg (fun v ↦ cutoff (G.coordinates copy Y) • v) ?_
  simp only [complexCopyPressure, copyPressure, copyPressureReal,
    real_copySolve_source_congr t f g G hab q hf,
    imag_copySolve_source_congr t f g G hab q hf]
  simp only [realData, imagData, hf Y]

end FiberLocality

/-! ## Comparison with the common reference band -/

/-- The associated chart is the band chart of the cycle state. -/
theorem associatedChart_stateChart (n m k : ℕ) (z : PhysicalResidualNaturality.Associated) :
    CorrectionStep.cycleAssoc.symm
      (PhysicalResidualNaturality.associatedChart h (ChartScales.Q_pos n)
        (ChartScales.Q_pos m) k z) =
      GaugeStateCoherence.bandChartEquiv h n m k (CorrectionStep.cycleAssoc.symm z) := by
  simp only [PhysicalResidualNaturality.associatedChart_apply, cycleAssoc_symm_apply,
    GaugeStateCoherence.bandChartEquiv_apply, GaugeStateCoherence.bandSlowEquiv_apply,
    MeanChartCompatibility.coverMap_eq_coverPower, GaugeStateCoherence.bandScale_eq_ratioPower,
    parameterChange, ratioPower, Real.rpow_one,
    Real.div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le]

/-- The source of the stage assembly is the common residual source of the cycle state. -/
theorem assembly_source
    (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (l : SelectedParticularStageControls.Label B N0) (j : ℤ) (n : ℕ)
    (z : PhysicalResidualNaturality.Associated) :
    ParticularWaveAssembly.residualSource (SelectedParticularStageControls.assembly x l).context
      (SelectedParticularStageControls.assembly x l).state
        (SelectedParticularStageControls.assembly x l).carrierBlock
      (SelectedParticularStageControls.assembly x l).gaussianInput
        (SelectedParticularStageControls.assembly x l).aliasInput
      j n z = ParticularWaveAssembly.residualSource (commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)
        j n (CorrectionStep.cycleAssoc.symm z) := by
  funext i
  exact congrArg (fun b ↦ b.velocity n i j z)
    (StateReindex.residualBlock_pull CorrectionStep.cycleAssoc.symm (commonContext B) x.state
      (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))

/-- The state scales multiply to the source weight. -/
theorem state_sourceWeight (n m : ℕ) :
    GaugeStateCoherence.bandVelocityScale h n m * GaugeStateCoherence.bandVelocityScale h n m *
      GaugeStateCoherence.bandScale n m = sourceWeight h (ChartScales.Q n) (ChartScales.Q m) := by
  simpa only [GaugeStateCoherence.bandVelocityScale_eq_ratioPower,
    GaugeStateCoherence.bandScale_eq_ratioPower, velocityWeight] using
      PhysicalResidualNaturality.weight_source (ChartScales.Q_pos n) (ChartScales.Q_pos m) h

/-! The reference operator identities hold on the entire free lift. -/

/-- Embed an associated vector into the wave space with zero angle component. -/
noncomputable def angleEmbed (v : PhysicalResidualNaturality.Associated) : WaveSpace :=
  ((v.1, 0), v.2)

/-- The radial direction of the stage is the embedded radial frame vector. -/
theorem associatedDirections_radial (B n : ℕ) (z : WaveSpace) :
    (SelectedParticularStageControls.directions (B := B)).radialField n z =
      angleEmbed ((HarmonicResidual.contextFrame
        (SelectedParticularStageControls.associatedContext (B := B)) n).radial (z.1.1, z.2)) := by
  simp only [SelectedParticularStageControls.directions, ParticularWaveBounds.reindex_radialField,
    PrimaryResidualClass.directions_radial, SelectedParticularStageControls.associatedContext,
    StateReindex.contextFrame_pull, ParticularWaveBounds.reindexVector,
    HarmonicResidual.liftDirection, StateReindex.frame, StateReindex.vector]
  rfl

/-- The axial direction of the stage is the embedded axial frame vector. -/
theorem associatedDirections_axial (B n : ℕ) (z : WaveSpace) :
    (SelectedParticularStageControls.directions (B := B)).axialField
      (UniformBlockBounds.nativeStrip
        SelectedParticularStageControls.associatedStrip) n z =
      angleEmbed ((HarmonicResidual.contextFrame
        (SelectedParticularStageControls.associatedContext (B := B)) n).axial (z.1.1, z.2)) := by
  change (ChartScales.Q n ^ h) •
      (SelectedParticularStageControls.nativeToFull.symm ((commonContext B).operators.eZ, 0)) = _
  rw [← LinearIsometryEquiv.map_smul]
  simp only [Prod.smul_mk, smul_zero]
  rfl

/-! ## Band comparisons of the physical recurrence -/

/-- The state comparison between bands `n` and `m` of the physical recurrence. -/
abbrev StateComparison (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (V : Set Plane) (n m k : ℕ) : Prop :=
  PhysicalResidualNaturality.StateOn (PhysicalMeanDomain.slowDomain V)
    (GaugeStateCoherence.bandChartEquiv h n m k) (GaugeStateCoherence.bandVelocityScale h n m)
    (GaugeStateCoherence.bandScale n m) x.state x.state n m

/-- The block comparison between bands `n` and `m` of the physical recurrence. -/
abbrev BlockComparison (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (l : SelectedParticularStageControls.Label B N0) (V : Set Plane) (n m k : ℕ) : Prop :=
  PhysicalResidualNaturality.BlockFieldsOn (PhysicalMeanDomain.slowDomain V)
    (GaugeStateCoherence.bandChartEquiv h n m k) (GaugeStateCoherence.bandVelocityScale h n m)
    (GaugeStateCoherence.bandScale n m) (x.coefficients.blocks l) (x.coefficients.blocks l)
    (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)
    (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l) n m

/-! ## The target solve reads the native reference -/

/-- The common wave coefficients of the current source of label `l` and harmonic `j`. -/
noncomputable def currentCoefficients
    (x : CorrectionStep.CycleState (SelectedParticularStageControls.Label B N0))
    (l : SelectedParticularStageControls.Label B N0) (j : ℤ) :
      LinearWaveBounds.WaveCoefficients WaveSpace :=
  ((SelectedParticularStageControls.parameters x l).copyData
    (SelectedParticularStageControls.assembly x l).context
      (SelectedParticularStageControls.assembly x l).state
    (SelectedParticularStageControls.assembly x l).carrierBlock
    (SelectedParticularStageControls.assembly x l).gaussianInput
    (SelectedParticularStageControls.assembly x l).aliasInput j).common

/-! The full carrier uses the same rebase, including the angular integer. -/

/-- The algebraic identity behind the phase rebase. -/
theorem carrier_phase_rebase {K Kr J a theta phi psi : ℝ}
    (hK : K ≠ 0) (hKr : Kr ≠ 0) (hJ : J ≠ 0) (hphi : K * phi = Kr * psi) :
    (J * Kr) / (J * K) * (psi + a / Kr * theta) = phi + a / K * theta := by grind

end NavierStokes.SelectedReferenceRebase
