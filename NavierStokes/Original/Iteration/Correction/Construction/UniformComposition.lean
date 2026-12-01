/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Construction.CycleRecurrence

/-!
# Uniform gain of the composed cycle

In step (i) of Proposition 9.6 every band of the particular solve is transported from one
coherent reference wave, so its bounds hold uniformly in the labels. The temporal and rank
stages of steps (iii) and (iv) give mean residuals of exponent `1 + (σ + 1 / 10)`, as in (9.8).
Applying the combined mean increment once to the harmonic residual after the two wave stages
gives the wave residual order `1 / 2 + (σ + 1 / 10)` of the next state.

## Main definitions

* `ParticularParameters.fromReference`: particular parameters transported from a reference.

## Main results

* `meanStages_constructed`: the mean residual exponent after the temporal and rank stages.
* `CycleParameters.finalBlock_uniform_cumulative`: the final blocks keep the cumulative bound.
* `CycleParameters.meanStages_residual_gain`: the wave residual order of the next state.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.6: the residual orders (9.8) at the next stage, after the four corrections of one
  cycle.
-/

noncomputable section

namespace NavierStokes.CorrectionStep

open UniformBlockBounds (nativeStrip)
open MovingMomentBounds (GaugeSupported GaugeSupportedTriple)

open Set WeightedClasses MeanIncrementBounds
open scoped ContDiff BigOperators

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

section CoherentReferenceParticular

open Set Filter Function CorrectionState WeightedClasses ParticularWaveAssembly ParticularWaveBounds
open scoped ContDiff Topology BigOperators
namespace ParticularParameters
open TorusInverse
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The common amplitude of band `j` is the angle lift of the common velocity of the
particular solve. -/
theorem common_amplitude (p : ParticularParameters P)
    (c : Context (P × Plane)) (u : State (P × Plane)) (b : HarmonicBlock (P × Plane))
    (G A : HarmonicResidual.BlockCoefficients (P × Plane)) (j : ℤ) (n : ℕ) :
    (p.copyData c u b G A j).common.amplitude n =
      angleLift (ParticularWaveBounds.commonVelocity (p.tangent j n)
        (residualSource c u b G A j n) (p.geometry n) (p.length_pos n).le (p.cutoff n)) := by rfl

/-- The common pressure of band `j` is the angle lift of the common pressure of the
particular solve. -/
theorem common_pressure (p : ParticularParameters P)
    (c : Context (P × Plane)) (u : State (P × Plane)) (b : HarmonicBlock (P × Plane))
    (G A : HarmonicResidual.BlockCoefficients (P × Plane)) (j : ℤ) (n : ℕ) :
    (p.copyData c u b G A j).common.pressure n =
      angleLift (ParticularWaveBounds.commonPressure (p.tangent j n)
        (residualSource c u b G A j n) (p.geometry n) (p.length_pos n).le (p.cutoff n)
          ((j:ℝ)*b.frequency n)) := by
  funext z
  rcases z with ⟨⟨x, θ⟩, Y⟩
  apply tsum_congr
  intro k
  exact congrArg (fun w ↦ p.cutoff n ((p.geometry n).coordinates k Y) • w)
    (complexCopyPressure_angle (p.tangent j n) (residualSource c u b G A j n)
      (p.geometry n) (p.length_pos n).le k x θ Y)

/-- Particular parameters whose tangent, geometry, clock interval and cutoff in every band are
transported from the same reference wave. -/
noncomputable def fromReference
    (D : AssemblyData PhysicalParticularWave.Parameter) (h : ℝ) (gap : ℕ → ℕ) :
    ParticularParameters PhysicalParticularWave.Parameter where
  tangent j n := ScaledTangentTransport.transportTangent (D.reference.tangent j)
    (PhysicalParticularWave.parameterChange h (ChartScales.Q n) (ChartScales.Q D.reference.band))
        (gap n) 0
    (PhysicalParticularWave.clockWeight h (ChartScales.Q n) (ChartScales.Q D.reference.band))
    (PhysicalParticularWave.velocityWeight h (ChartScales.Q n) (ChartScales.Q D.reference.band))
    (PhysicalParticularWave.normalWeight (ChartScales.Q n) (ChartScales.Q D.reference.band)
      ((j:ℝ)*D.carrierBlock.frequency n) (PhysicalParticularWave.referenceFrequency D j))
  geometry n := CopySolveCompatibility.transportGeometry D.reference.geometry (gap n) 0
    (PhysicalParticularWave.clockWeight h (ChartScales.Q n) (ChartScales.Q D.reference.band))
    (PhysicalParticularWave.ratioPower_pos (ChartScales.Q_pos n)
        (ChartScales.Q_pos D.reference.band)
      (CoordinateAlgebra.A h+1/2)).ne'
  length n := D.reference.length /
    PhysicalParticularWave.clockWeight h (ChartScales.Q n) (ChartScales.Q D.reference.band)
  length_pos n := div_pos D.reference.length_pos
    (PhysicalParticularWave.ratioPower_pos (ChartScales.Q_pos n)
        (ChartScales.Q_pos D.reference.band)
      (CoordinateAlgebra.A h+1/2))
  cutoff n := D.reference.cutoff ∘ CopySolveCompatibility.nativeTimeMap 0
    (PhysicalParticularWave.clockWeight h (ChartScales.Q n) (ChartScales.Q D.reference.band))
  background := D.background
  directions := D.directions

end ParticularParameters

end CoherentReferenceParticular

section ConstructedMeanStages

open Set WeightedClasses MeanIncrementBounds CorrectionState VariableGaugeMean LocalSignedRequest
open scoped ContDiff BigOperators
section
variable (g : GaugeData Plane) (r : RankData Plane)
    (h : ℝ) (index : ℕ → ℕ) (axial : Plane × Plane)
    (c : Context Point) (u : State Point)
    {coord cL cR A B : ℝ} (U : SlowRegion coord)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, g.length n = qLength coord)
include hd hell
local notation "stageStrip" =>
    movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL
local notation "slowStrip" =>
    PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL
local notation "signedState" => u
local notation "temporalState" => temporalStageState g h index axial c u
/-- The temporal and rank stages built from the constructed fields leave angular and
axial mean residuals of exponent `1 + (σ + 1/10)`, as in (9.8). -/
theorem meanStages_constructed {σ κ : ℝ}
    (hfixed : (reconstructState g c u).pressure = u.pressure)
    (hσ : 1 / 5 ≤ σ) (hκsmall : κ ≤ 1 / 200)
    (hh : 0 ≤ h) (hscale : ∀ n, ChartScales.S n ≤ L n)
    (gap : ℕ) (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + gap)
    (hv : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hfast : ∀ n, c.operators.fastCoefficient n =
      ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h))
    (ho : OperatorBounds stageStrip c.operators κ) (hb : BaseBounds stageStrip c.base)
    (hsigned : CorrectionState.CumulativeBounds stageStrip signedState)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hbase : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hV : LocalRankDefect.IsSlowOn U.carrier c.base.angular)
    (hG : LocalRankDefect.IsSlowOn U.carrier c.base.axial)
    (hm : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) (signedState).mean)
    (hms : GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
        (signedState).mean)
    (hW : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) ((signedState).covariance i j))
    (hWs : ∀ i j,
        GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier
        ((signedState).covariance i j))
    (hθ : ∀ n,
        ContDiffOn ℝ ∞ ((signedState).thetaResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n,
        ContDiffOn ℝ ∞ ((signedState).axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpθ : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier ((signedState).thetaResidual c n))
    (hpz : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier ((signedState).axialResidual c n))
    (hsθ : GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier
        ((signedState).thetaResidual c))
    (hsz : GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier
        ((signedState).axialResidual c))
    (hcθ : MeanClass stageStrip (1 + σ - 2 * κ) ((signedState).thetaResidual c))
    (hcz : MeanClass stageStrip (1 + σ - 2 * κ) ((signedState).axialResidual c))
    (hbarθ : MeanClass stageStrip (1 + σ + 17 / 100) (meanBar ((signedState).thetaResidual c)))
    (hbarz : MeanClass stageStrip (1 + σ + 17 / 100) (meanBar ((signedState).axialResidual c)))
    (hdebt : ∀ i : Fin 3, UnweightedClass slowStrip (1 + σ - 2 * κ)
      (fun n x ↦ debt c signedState n x i))
    (hg : LocalRankDefect.RankGeometry g r U.carrier c temporalState)
    (hparam : RankStateBounds.NormalizedParameters coord A B r U.carrier) (hB : B ≠ 0)
    (hleft : g.radial.inner < r.inner) (hright : r.outer < g.radial.outer) :
    IncrementBounds stageStrip (1 + σ - 2 * κ) (temporalIncrementState g h index axial c u) ∧
    IncrementBounds stageStrip (1 + σ - 2 * κ) (rankIncrementState g r axial c temporalState) ∧
    MeanClass stageStrip (1 + σ - 2 * κ)
        ((rankStageState g r axial c temporalState).pressure - u.pressure) ∧
    CorrectionState.CumulativeBounds stageStrip (rankStageState g r axial c temporalState) ∧
    DefectBounds slowStrip (σ + 1 / 10) c (rankStageState g r axial c temporalState) ∧
    MeanClass stageStrip (1 + (σ + 1 / 10))
        ((rankStageState g r axial c temporalState).thetaResidual c) ∧
    MeanClass stageStrip (1 + (σ + 1 / 10))
      ((rankStageState g r axial c temporalState).axialResidual c -
        fun n x ↦ temporalAliasState g h index c signedState n (x, 0) 2) := by
  have hH : 9 / 10 ≤ 1 + σ - 2 * κ := by linarith
  have hκ : 2 * κ ≤ 9 / 10 := by linarith
  have hβ : 1 + (σ + 1 / 10) ≤ (1 + σ - 2 * κ) + 1 - 2 * κ := by linarith
  obtain ⟨hi, hp, htCum, htSmooth, htSupport, htTheta, htAxial⟩ :=
    gaugeTemporalStage_constructed U g ha hd hcL hcR ε L hε hεone hL hell
      hh hscale index gap hgap axial c signedState ho.epsilon_eq hv hfast hfixed
      hH hκ hβ ho hb hsigned hop hbase hm hms hW hWs hθ hz hpθ hpz hsθ hsz hcθ hcz
      (hbarθ.mono_exponent (by linarith)) (hbarz.mono_exponent (by linarith))
  have hiSmooth := gaugeTemporalIncrement_smooth U g ha hd hell h index axial
    c signedState hθ hz hpθ hpz hsz
  have hiSupport : GaugeSupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
      (temporalIncrementState g h index axial c u) := by
    have hs n := temporalIncrementState_supportedGauge U g ha hd hell c signedState
      h index axial n (hz n) (hpz n) (hsz n) (hsθ n)
    exact ⟨fun n ↦ (hs n).1, fun n ↦ (hs n).2.1, fun n ↦ (hs n).2.2⟩
  have hmReg :
      GaugeDebtIncrement.RegularTriple U g.radial.inner g.radial.outer (signedState).mean :=
    ⟨⟨hm.radial, hms.radial⟩, ⟨hm.angular, hms.angular⟩, ⟨hm.axial, hms.axial⟩⟩
  have hiReg : GaugeDebtIncrement.RegularTriple U g.radial.inner g.radial.outer
      (temporalIncrementState g h index axial c u) :=
    ⟨⟨hiSmooth.radial, hiSupport.radial⟩, ⟨hiSmooth.angular, hiSupport.angular⟩,
      ⟨hiSmooth.axial, hiSupport.axial⟩⟩
  have htDebt := GaugeDebtIncrement.temporalStage_debt_mem U ha g.radial.inner_lt_outer
    hcL hcR ε L hε hεone hL g h index axial c signedState
    hop hbase hmReg hiReg (fun i j ↦ ⟨hW i j, hWs i j⟩) ho hb hsigned.velocity hi hH hκ le_rfl
        hdebt
  have hcov : (temporalState).covariance = (signedState).covariance :=
    gaugeTemporalStage_covariance g h index axial c signedState
  have htW :
      ∀ i j,
      SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) ((temporalState).covariance i j) := by
    simpa only [hcov] using hW
  have htWs : ∀ i j, GaugeSupported g.radial.inner g.radial.outer (qLength coord) U.carrier
      ((temporalState).covariance i j) := by simpa only [hcov] using hWs
  let aliasField : ScalarField Point := fun n x ↦
    temporalAliasState g h index c signedState n (x, 0) 2
  obtain ⟨hrInc, hrPressure, hrCum, _, _, hrTheta, hrAxial⟩ :=
    gaugeRankStage_constructed U g r ha hd hcL hcR ε L hε hεone hL hell
      axial c temporalState hg hparam hB hleft hright hH hκ hβ hv rfl
      ho hb htCum hop hbase htSmooth htSupport htW htWs
      (RankStateBounds.debtClass_of_components _ htDebt) aliasField htTheta htAxial
  have hrDebt := MovingMomentBounds.rankStage_defectBounds U g r ha hcL hcR
    ε L hε hεone hL hell axial c temporalState hg hop hbase htSmooth
    ⟨htSupport.radial, htSupport.angular, htSupport.axial⟩ htW htWs hV hG
    ho hb htCum.velocity hrInc hH
        (show 1 + (σ + 1 / 10) ≤ (1 + σ - 2 * κ) + 9 / 10 - 2 * κ by linarith)
  have hpressure : MeanClass stageStrip (1 + σ - 2 * κ)
      ((rankStageState g r axial c temporalState).pressure - u.pressure) := by
    apply class_congr (hp.add hrPressure)
    intro n x _
    change (rankStageState g r axial c temporalState).pressure n x - u.pressure n x =
      ((temporalState).pressure n x - u.pressure n x) +
        ((rankStageState g r axial c temporalState).pressure n x - (temporalState).pressure n x)
    ring
  exact ⟨hi, hrInc, hpressure, hrCum, hrDebt, hrTheta, hrAxial⟩

end

end ConstructedMeanStages

section UniformParticularGain

open Set Filter Function WeightedClasses CorrectionState ParticularWaveAssembly ParticularWaveBounds
open scoped ContDiff Topology BigOperators
namespace ParticularParameters
open TorusInverse
variable {Q ι : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (p : ι → ParticularParameters Q) (s : StripData (Q × Plane))
    (c : Context (Q × Plane)) (u : State (Q × Plane))
    (b : ι → HarmonicBlock (Q × Plane)) (G A : ι → HarmonicResidual.BlockCoefficients (Q × Plane))
    (N : ℕ)

/-- Uniform bounds on the band waves give uniform bounds on the assembled update block,
its pressure and its good part. -/
theorem uniform_assembled_bounds {W : ι → ℕ → (Q × ℝ) × Plane → ℝ} {α κ : ℝ}
    (hW : ∀ l n x, x ∈ (nativeStrip s).domain → 0 ≤ W l n x)
    (ha : ∀ j ∈ modes N, LabelSumBounds.UniformWaveClass (nativeStrip s) W α
      (fun l ↦ ((p l).wave s c u (b l) (G l) (A l) j).amplitude))
    (hp : ∀ j ∈ modes N, LabelSumBounds.UniformWaveClass (nativeStrip s) W (α + 1 / 2)
      (fun l ↦ ((p l).wave s c u (b l) (G l) (A l) j).pressure))
    (hg : ∀ j ∈ modes N, LabelSumBounds.UniformWaveClass (nativeStrip s) W (α + 1 / 2 - 3 * κ)
      (fun l ↦
          ((p l).copyData c u (b l) (G l) (A l) j).globalGood (nativeStrip s) (p l).directions)) :
    (∀ i j, LabelSumBounds.UniformWaveClass s (fun l n x ↦ W l n (angleShuffle (x, 0))) α
      (fun l n x ↦ ((p l).updateBlock s c u (b l) (G l) (A l) N).velocity n i j x)) ∧
    (∀ j, LabelSumBounds.UniformWaveClass s (fun l n x ↦ W l n (angleShuffle (x, 0))) (α+1/2)
      (fun l n x ↦ ((p l).updateBlock s c u (b l) (G l) (A l) N).pressure n j x)) ∧
    (∀ i j, LabelSumBounds.UniformWaveClass s (fun l n x ↦ W l n (angleShuffle (x, 0))) (α+1/2-3*κ)
      (fun l n x ↦ ((p l).goodBlock s c u (b l) (G l) (A l) N).velocity n i j x)) := by
  have hw l n x hx := mul_nonneg (Real.sqrt_nonneg ((nativeStrip s).zeta x)) (hW l n x hx)
  have hupdate := UniformBlockBounds.native_assembledBlock_original_uniform (s := s)
    N (fun l ↦ (b l).frequency) (fun l ↦ (b l).phase) (fun l ↦ (b l).angularFrequency) hw ha hp
  have hgood := UniformBlockBounds.native_assembledBlock_original_uniform (s := s)
    N (fun l ↦ (b l).frequency) (fun l ↦ (b l).phase) (fun l ↦ (b l).angularFrequency) hw hg
    (fun _ _ ↦ LabelSumBounds.UniformClass.zero (E := ℂ) (α := (0:ℝ)) hw)
  exact ⟨hupdate.1, hupdate.2, hgood.1⟩

end ParticularParameters

end UniformParticularGain

section CycleUniformComposition

open Set Filter WeightedClasses MeanIncrementBounds CorrectionState
open scoped ContDiff Topology BigOperators

/-- Increment bounds of the same exponent are closed under `updated`. -/
private theorem incrementBounds_updated {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s : StripData D} {H : ℝ} {a b : Triple D}
    (ha : IncrementBounds s H a) (hb : IncrementBounds s H b) :
    IncrementBounds s H (updated a b) :=
  ⟨ha.radial.add hb.radial, ha.angular.add hb.angular, ha.axial.add hb.axial⟩

/-- Updating is associative. -/
private theorem updated_assoc {D : Type} (a b c : Triple D) :
    updated (updated a b) c = updated a (updated b c) := by
  apply triple_ext <;> exact add_assoc _ _ _

namespace CycleParameters
variable {ι : Type} (p : CycleParameters ι) (v : CycleCoefficients ι)
    (c : Context CyclePoint) (u : State CyclePoint)

/-- After the two wave increments, the final block velocities stay in the uniform class `1 / 2`
and their difference from the primary family stays in the class `17 / 25`. -/
theorem finalBlock_uniform_cumulative
    (primary : ι → HarmonicBlock CyclePoint) {P : ι → ℕ → CyclePoint → ℝ} {σ κ : ℝ}
    (hσ : 1 / 5 ≤ σ) (hκsmall : κ ≤ 1 / 200)
    (hold : ∀ i j, LabelSumBounds.UniformWaveClass p.strip P (1 / 2)
      (fun l n x ↦ (v.blocks l).velocity n i j x))
    (hdiff : ∀ i j, LabelSumBounds.UniformWaveClass p.strip P (17 / 25)
      (fun l n x ↦ (v.blocks l).velocity n i j x - (primary l).velocity n i j x))
    (hpart : ∀ i j, LabelSumBounds.UniformWaveClass p.strip P (1 / 2 + σ)
      (fun l n x ↦ (p.particularBlock v c u l).velocity n i j x))
    (hsigned : ∀ i j, LabelSumBounds.UniformWaveClass p.strip P (1 / 2 + σ - κ)
      (fun l n x ↦ (p.signedBlock v c u l).velocity n i j x)) :
    (∀ i j, LabelSumBounds.UniformWaveClass p.strip P (1/2)
      (fun l n x ↦ (p.finalBlock v c u l).velocity n i j x)) ∧
    (∀ i j, LabelSumBounds.UniformWaveClass p.strip P (17/25)
      (fun l n x ↦ (p.finalBlock v c u l).velocity n i j x - (primary l).velocity n i j x)) := by
  constructor
  · intro i j
    exact ((hold i j).add ((hpart i j).mono_exponent (by linarith))).add
      ((hsigned i j).mono_exponent (by linarith))
  · intro i j
    apply (((hdiff i j).add ((hpart i j).mono_exponent (by linarith))).add
      ((hsigned i j).mono_exponent (by linarith))).congr
    intro l n x _
    change (v.blocks l).velocity n i j x - (primary l).velocity n i j x +
      (p.particularBlock v c u l).velocity n i j x + (p.signedBlock v c u l).velocity n i j x =
      (v.blocks l).velocity n i j x + (p.particularBlock v c u l).velocity n i j x +
      (p.signedBlock v c u l).velocity n i j x - (primary l).velocity n i j x
    ring

/-- Applying the temporal and rank increments once to the harmonic residual after both wave
stages gives residual blocks of the next state of order `1 / 2 + (σ + 1 / 10)`. -/
theorem meanStages_residual_gain {P : ι → ℕ → CyclePoint → ℝ} {σ κ : ℝ}
    (hκsmall : κ ≤ 1 / 200)
    (ho : OperatorBounds p.strip c.operators κ)
    (hR : ∀ x ∈ p.strip.domain, 0 < c.operators.radius x)
    (hb : SmoothTriple p.strip.domain c.base)
    (hm : SmoothTriple p.strip.domain u.mean)
    (hTemporal : IncrementBounds p.strip (1 + σ - 2 * κ) (p.temporalIncrement v c u))
    (hRank : IncrementBounds p.strip (1 + σ - 2 * κ) (p.rankIncrement v c u))
    (hvelocity : UniformHarmonicInteraction.UniformVelocity p.strip P (1 / 2) (p.finalBlock v c u))
    {C : ℕ → ι → Set CyclePoint}
    (hNormal : ∀ i, LocalizedWaveBounds.LocalUnweighted p.strip C 0
      (fun n l x ↦ HarmonicMeanInteraction.slowNormal c ho hR (v.blocks l).phase n x i))
    (hFreq : LocalizedWaveBounds.LocalUnweighted p.strip C (-(1 / 2))
        (fun n l _ ↦ (v.blocks l).frequency n))
    (hAng : LocalizedWaveBounds.LocalUnweighted p.strip C (-(1 / 2))
      (fun n l _ ↦ ((v.blocks l).angularFrequency n : ℝ)))
    (hz : ∀ n l x, x ∈ p.strip.domain → x ∉ C n l → ∀ i j, j ≠ 0 →
      (p.finalBlock v c u l).velocity n i j =ᶠ[𝓝 x] fun _ ↦ 0)
    (hold : UniformHarmonicInteraction.UniformVelocity p.strip P (1 / 2 + σ + 1 / 10)
      (fun l ↦ HarmonicResidual.residualBlock c (p.afterSigned v c u) (p.finalBlock v c u l)
        ((p.nextCoefficients v c u).gaussian l) (v.aliasCoefficients l))) :
    UniformHarmonicInteraction.UniformVelocity p.strip P (1/2+(σ+1/10))
      (fun l ↦
          HarmonicResidual.residualBlock c (p.next v c u) ((p.nextCoefficients v c u).blocks l)
        ((p.nextCoefficients v c u).gaussian l)
            ((p.nextCoefficients v c u).aliasCoefficients l)) := by
  have hh := incrementBounds_updated hTemporal hRank
  have he : (p.next v c u).mean = updated (p.afterSigned v c u).mean
      (updated (p.temporalIncrement v c u) (p.rankIncrement v c u)) := by
    rw [p.next_mean v c u, p.afterSigned_mean v c u, updated_assoc]
  have hms : SmoothTriple p.strip.domain (p.afterSigned v c u).mean := by
    simpa only [p.afterSigned_mean v c u] using hm
  have hout := meanStage_residual_uniform c ho (by linarith) hR (p.afterSigned v c u) (p.next v c u)
    (updated (p.temporalIncrement v c u) (p.rankIncrement v c u)) he hb hms hh (p.finalBlock v c u)
    hvelocity hNormal hFreq hAng hz ((p.nextCoefficients v c u).gaussian) v.aliasCoefficients
        v.aliasCoefficients
    (fun _ _ _ ↦ by rw [sub_self]; exact HarmonicResidual.band_zero _) hold (by linarith)
  simp only [add_assoc] at hout ⊢
  exact hout

end CycleParameters

end CycleUniformComposition

end NavierStokes.CorrectionStep
