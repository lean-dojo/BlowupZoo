/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Torus.Labels.SupportPreservation
import NavierStokes.Torus.Harmonics.Support.StructurePreservation
import NavierStokes.Mean.Local.Grouping
import NavierStokes.Torus.Harmonics.Residual.Grouping
import NavierStokes.Iteration.Uniform.BoundsReindex
import NavierStokes.Original.Mean.Stage.Regularity
import NavierStokes.Original.Mean.Stage.CovarianceRegularity
import NavierStokes.Original.Mean.Stage.StateRegularity
import NavierStokes.Original.Waves.Physical.ResidualNaturality
import NavierStokes.Iteration.Uniform.BlockBounds
import NavierStokes.Iteration.Uniform.HarmonicInteraction
import NavierStokes.Iteration.Localization.CurlRealization
import NavierStokes.Iteration.Localization.MeanInteraction
import NavierStokes.Waves.Periodic.SourceSupport
import NavierStokes.Waves.Native.PrincipalEquations
import NavierStokes.Waves.Particular.CopyBounds
import NavierStokes.Waves.Signed.CopyBounds
import NavierStokes.Iteration.Localization.Bounds
import NavierStokes.Original.Mean.Moments.MovingBounds
import NavierStokes.Original.Mean.Gauge.Balance.DebtIncrement
import NavierStokes.Original.Mean.Gauge.Balance.MassPreservation
import NavierStokes.Original.Iteration.Cycle.Rank.StateBounds
import NavierStokes.Original.Mean.Gauge.Balance.MeanGain
import NavierStokes.Waves.Periodic.PeriodizedWaveBounds
import NavierStokes.Mean.Bounds.IncrementBounds
import NavierStokes.Torus.Harmonics.Fields.Basic
import NavierStokes.Iteration.Cycle.ExponentLedger
import NavierStokes.Iteration.Correction.State
import NavierStokes.Torus.Harmonics.Residual.Linear
import NavierStokes.Iteration.Cycle.DefectIncrementBounds
import NavierStokes.Torus.Harmonics.Residual.Basic
import NavierStokes.Mean.Local.LiftedResidual
import NavierStokes.Original.Mean.Stage.ChartCompatibility
import NavierStokes.Waves.Bounds.Covariance
import NavierStokes.Torus.Harmonics.Interaction.MeanInteraction
import NavierStokes.Mean.Physical.Domain
import NavierStokes.Waves.Signed.Physical.WaveUpdate
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean
import NavierStokes.Original.Torus.Residual.Bridge
import NavierStokes.Waves.Physical.LabelSums
import NavierStokes.Torus.Harmonics.Interaction.WaveInteraction
import NavierStokes.Original.Waves.Signed.Request
import NavierStokes.Waves.Particular.Wave.Assembly
import NavierStokes.Original.Mean.Local.RankDefect
import NavierStokes.Iteration.Cycle.State.Reindex

/-!
# Residual fields of a correction stage

The residuals are those of the fields (9.7) of the finite correction state in Definition 9.4, taken
before angular averaging: the nonlinear residual, its angular mean and nonconstant part, the good
residual, and the mean divergence. Explicit formulas give the change of these fields when a mean
velocity, a wave covariance or a temporal gauge stage is updated, which are the stage updates of
Propositions 9.5 and 9.6. Every cross term between the old and new fields is kept in the
differences.

## Main definitions

* `meanDivergence`, `fullDivergence`: the divergence of a mean triple and of a full state.
* `gaugeTemporalPressureChange`, `gaugeRankPressureChange`, `gaugeWavePressureChange`: the
  pressure changes made by the three gauge stages.
* `gaugeWaveStage`: the gauge wave stage.

## Main results

* `fullDivergence_update`: the divergence of an updated state.
* `gaugeTemporalStage_mean_gain`: the differentiated mean remainder of the variable-gauge
  temporal update.
* `gaugeWaveStage_cumulative`: the gauge wave stage keeps the cumulative bounds (9.9).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 9.3: the fields (9.7) of a correction state; Propositions 9.5 and 9.6: the changes of the
  residuals under the stage updates.
-/

noncomputable section

namespace NavierStokes.CorrectionStep

open LabelSumBounds (AngularContinuous)

open Set WeightedClasses MeanIncrementBounds
open scoped ContDiff BigOperators

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

export CorrectionState (ScalarField Tensor)

/-! ## The full differential residual, before angular averaging -/

-- The residual fields are the lifted mean-residual ones.
export LiftedMeanResidual (radialDirection axialDirection timeDirection
  complexBase complexPerturbation complexPressure virtualDivergence
  fullResidual fullGoodResidual angularMeanVector)
export HarmonicResidual (angularDirection)
export HarmonicResidual.Pointwise (nonlinearResidual)

section TemporalComposition

open CorrectionState

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- The auxiliary torus average `⟨f⟩_Y` of a mean field. -/
noncomputable def meanBar (f : ScalarField (PressureStream.Lift S)) :
    ScalarField (PressureStream.Lift S) :=
  fun n x ↦ PressureStream.torusAverage (f n) (x.1, x.2.1)

end TemporalComposition

section ExcludedMeanErrors

open CorrectionState MeasureTheory

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The componentwise angular average is additive on angularly continuous oscillations. -/
theorem angularMeanVector_add {f g : Oscillation D}
    (hf : AngularContinuous f) (hg : AngularContinuous g) :
    angularMeanVector (f + g) = angularMeanVector f + angularMeanVector g := by
  funext n x i
  change (∫ θ in (0 : ℝ)..2 * Real.pi, f n (x, θ) i + g n (x, θ) i) / (2 * Real.pi) = _
  rw [intervalIntegral.integral_add ((hf n x i).intervalIntegrable _ _)
    ((hg n x i).intervalIntegrable _ _), add_div]
  rfl

/-- The angular mean of the good residual is the reduced mean residual minus the angular means
of the Gaussian and alias errors. The cancellation uses angular continuity only on the selected
fiber. -/
theorem meanGoodResidual_at (c : Context D) (u : State D) (n : ℕ) (x : D) (i : Fin 3)
    (hb : Continuous (fun θ : ℝ ↦ u.errors.base n (x, θ) i))
    (hg : Continuous (fun θ : ℝ ↦ u.errors.gaussian n (x, θ) i))
    (ha : Continuous (fun θ : ℝ ↦ u.errors.aliasError n (x, θ) i)) :
    u.meanGoodResidual c n x i = u.reducedMeanResidual c n x i -
      angularMeanVector u.errors.gaussian n x i - angularMeanVector u.errors.aliasError n x i := by
  change u.reducedMeanResidual c n x i +
    HarmonicResidual.realAngularMean (fun θ ↦ u.errors.base n (x, θ) i) -
    HarmonicResidual.realAngularMean (fun θ ↦
      u.errors.base n (x, θ) i + u.errors.gaussian n (x, θ) i +
        u.errors.aliasError n (x, θ) i) = _
  rw [HarmonicResidual.realAngularMean_add (hb.fun_add hg) ha,
    HarmonicResidual.realAngularMean_add hb hg]
  dsimp only [angularMeanVector, angularAverage, HarmonicResidual.realAngularMean,
    HarmonicFields.period]
  ring

end ExcludedMeanErrors

section MeanAndDivergence

open CorrectionState

/-- A mean triple as an angle-independent oscillation. -/
noncomputable def meanLift (m : Triple D) : Oscillation D :=
  fun n x ↦ LiftedMeanResidual.tripleVector m n x.1

/-- Divergence `D_r β + β / R + D_z γ` of a mean triple. -/
noncomputable def meanDivergence (c : Context D) (m : Triple D) : ScalarField D :=
  fun n x ↦ c.operators.dr m.radial n x + m.radial n x / c.operators.radius x +
    c.operators.dz m.axial n x

/-- Divergence of the full velocity of the state, computed along the chart directions. -/
noncomputable def fullDivergence (c : Context D) (u : State D) : OscillatoryScalar D :=
  fun n ↦ LiftedMeanResidual.realDivergence (fun x ↦ c.operators.radius x.1)
    (radialDirection c n) angularDirection (axialDirection c n) (u.totalVelocity c n)

/-- The divergence of a lifted smooth mean triple is its mean divergence. -/
private theorem meanLift_divergence {U : Set D} (hU : IsOpen U)
    (c : Context D) (m : Triple D) (hm : SmoothTriple U m)
    (n : ℕ) {x : D} (hx : x ∈ U) (θ : ℝ) :
    LiftedMeanResidual.realDivergence (fun y ↦ c.operators.radius y.1)
      (radialDirection c n) angularDirection (axialDirection c n) (meanLift m n) (x, θ) =
      meanDivergence c m n x := by
  have hr := ((hm.radial n).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have ht := ((hm.angular n).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hz := ((hm.axial n).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  change HarmonicCalculus.along (HarmonicResidual.liftDirection
      (fun y ↦ c.operators.eR + (c.operators.radialFrequency n * c.operators.radialProfile y) •
        c.operators.vR)) (LiftedMeanResidual.liftScalar (m.radial n)) (x, θ) +
    m.radial n x / c.operators.radius x +
    HarmonicCalculus.along HarmonicResidual.angularDirection
      (LiftedMeanResidual.liftScalar (m.angular n)) (x, θ) / c.operators.radius x +
    HarmonicCalculus.along (HarmonicResidual.liftDirection
      (fun _ ↦ c.operators.epsilon n • c.operators.eZ))
      (LiftedMeanResidual.liftScalar (m.axial n)) (x, θ) = _
  rw [LiftedMeanResidual.along_lift hr, LiftedMeanResidual.theta_lift_zero ht,
    LiftedMeanResidual.along_lift hz]
  simp only [HarmonicCalculus.along, meanDivergence, Operators.dr, graphDerivative,
    Operators.dz, map_add, map_smul, smul_eq_mul, zero_div, add_zero]
  ring

/-- Addition preserves cylindrical divergence by the derivative
sum rule. The correction's divergence is a separate explicit summand. -/
theorem fullDivergence_update (c : Context D) (u : State D)
    (m : Triple D) (p : ScalarField D) (w : Oscillation D) (q : OscillatoryScalar D)
    (e : ExcludedErrors D) (n : ℕ) (x : D × ℝ)
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u.totalVelocity c n y i) x)
    (hi : ∀ i, DifferentiableAt ℝ (fun y ↦ meanLift m n y i + w n y i) x) :
    fullDivergence c (u.addIncrement m p w q e) n x = fullDivergence c u n x +
      LiftedMeanResidual.realDivergence (fun y ↦ c.operators.radius y.1)
        (radialDirection c n) angularDirection (axialDirection c n)
        (fun y ↦ meanLift m n y + w n y) x := by
  have hv : (u.addIncrement m p w q e).totalVelocity c n =
      fun y ↦ u.totalVelocity c n y + (meanLift m n y + w n y) := by
    funext y i
    have ht := congrFun (congrFun (congrFun
      (State.totalVelocity_addIncrement u c m p w q e) n) y) i
    simpa only [Pi.add_apply, meanLift, LiftedMeanResidual.tripleVector, add_assoc] using ht
  unfold fullDivergence
  rw [hv]
  exact LiftedMeanResidual.realDivergence_add _ _ _ _ hu hi

end MeanAndDivergence

section MeanDivergencePreservation

open CorrectionState

/-- Adding a smooth mean increment adds its mean divergence to the full divergence. -/
theorem meanAddition_fullDivergence {U : Set D} (hU : IsOpen U)
    (c : Context D) (u : State D) (m : Triple D) (p : ScalarField D)
    (q : OscillatoryScalar D) (e : ExcludedErrors D) (hm : SmoothTriple U m)
    (n : ℕ) {x : D} (hx : x ∈ U) (θ : ℝ)
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u.totalVelocity c n y i) (x, θ)) :
    fullDivergence c (u.addIncrement m p 0 q e) n (x, θ) =
      fullDivergence c u n (x, θ) + meanDivergence c m n x := by
  have hi (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ meanLift m n y i) (x, θ) := by
    have hs := LiftedMeanResidual.liftScalar_smooth
      (LiftedMeanResidual.tripleVector_smooth hm n i)
    exact (hs.contDiffAt ((HarmonicResidual.liftDomain_open hU).mem_nhds
      ⟨hx, mem_univ θ⟩)).differentiableAt (by simp)
  have he := fullDivergence_update c u m p 0 q e n (x, θ) hu
    (fun i ↦ by simpa only [Pi.zero_apply, add_zero] using hi i)
  simp only [Pi.zero_apply, add_zero] at he
  rw [meanLift_divergence hU c m hm n hx θ] at he
  exact he

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- For graph operators, the mean divergence is the graph divergence of the radial and axial
components. -/
theorem meanDivergence_eq_graph (p : ReconstructionData)
    (epsilon fast : ℕ → ℝ) (axial slowTime : S × Plane)
    (temporal : Plane) (c : Context (PressureStream.Lift S))
    (hcompat : c.operators = graphOperators p epsilon fast axial slowTime temporal)
    (m : Triple (PressureStream.Lift S)) (n : ℕ) (x : PressureStream.Lift S) :
    meanDivergence c m n x =
      PressureStream.graphDivergence (PressureStream.physicalSpeed p.exponent (p.frequency n))
        (0, p.radialDirection) (epsilon n • axial) (m.radial n) (m.axial n) x := by
  unfold meanDivergence
  rw [hcompat, graphOperators_dr, graphOperators_dz]
  rfl

variable [FiniteDimensional ℝ S]

end MeanDivergencePreservation

section CommonTemporalConstruction

open CorrectionState

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- With the common fast coefficient `Tg^index · Q^(1+h)`, the fast time derivative is the
chart derivative at that torus index. -/
private theorem common_fastTime (h : ℝ) (index : ℕ → ℕ) (c : Context (PressureStream.Lift S))
    (hv : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hf : ∀ n, c.operators.fastCoefficient n =
      ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h))
    (f : ScalarField (PressureStream.Lift S)) (n : ℕ) (x : PressureStream.Lift S) :
    c.operators.fastTime f n x = MeanChartCompatibility.fastAtIndex h n (index n) (f n) x := by
  simp only [Operators.fastTime, hv, hf, MeanChartCompatibility.fastAtIndex, PressureStream.graphDz]

end CommonTemporalConstruction

section CommonTemporalScale

open CorrectionState

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Extensionality for mean triples. -/
theorem triple_ext {a b : Triple D} (hr : a.radial = b.radial)
    (ht : a.angular = b.angular) (hz : a.axial = b.axial) : a = b := by
  cases a
  cases b
  simp only [Triple.mk.injEq] at *
  exact ⟨hr, ht, hz⟩

variable [FiniteDimensional ℝ S]

end CommonTemporalScale

section HarmonicStateUpdates

open CorrectionState

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The pressure of a sum of two blocks with the same carrier is the sum of their pressures. -/
theorem addBlock_pressure (a b : HarmonicBlock D) (h : LabelSumBounds.SameCarrier a b) :
    (HarmonicWaveInteraction.addBlock a b).oscillatoryPressure =
        a.oscillatoryPressure + b.oscillatoryPressure := by
  funext n x
  simp only [HarmonicWaveInteraction.addBlock, HarmonicBlock.oscillatoryPressure,
      HarmonicFields.field, HarmonicFields.evaluate_add, Complex.add_re, Pi.add_apply,
      h.frequency, h.phase, h.angular]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Adding blocks takes the union of their Fourier supports. The larger
input bandwidth therefore controls the sum. The coefficient addition uses
the first block's carrier; matching carriers is needed only when identifying
its oscillation with the sum of the two physical fields. -/
theorem addBlock_band {a b : HarmonicBlock D} {N M : ℕ}
    (ha : a.BandLimited N) (hb : b.BandLimited M) :
    (HarmonicWaveInteraction.addBlock a b).BandLimited (max N M) :=
  LabelSumBounds.addBlock_band (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _))

/-- If the zero harmonic vanishes, the wave bounds of a block hold for every harmonic. -/
theorem block_waveBounds_all {s : StripData D} {P : ℕ → D → ℝ} {α : ℝ}
    (b : HarmonicBlock D) (hb : b.WaveBounds s P α)
    (hzero : ∀ n i, b.velocity n i 0 = 0)
    (hP : ∀ n x, x ∈ s.domain → 0 ≤ P n x) :
    ∀ i j, WaveClass s P α (fun n x ↦ b.velocity n i j x) := by
  intro i j
  by_cases hj : j = 0
  · subst j
    have hz : WaveClass s P α (0 : ℕ → D → ℂ) := MemClass.zero (fun n x hx ↦
      mul_nonneg (Real.sqrt_nonneg (s.zeta x)) (hP n x hx))
    apply MemClass.congr hz
    intro n x _
    simp only [hzero, Pi.zero_apply]
  · exact hb i j hj

end HarmonicStateUpdates

section SignedTensorRemainder

open CorrectionState MeasureTheory

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The difference of two band-limited blocks is band-limited by the larger bandwidth. -/
theorem subBlock_band {a b : HarmonicBlock D} {N M : ℕ}
    (ha : a.BandLimited N) (hb : b.BandLimited M) :
    (LabelSumBounds.subBlock a b).BandLimited (max N M) :=
  LabelSumBounds.subBlock_band (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _))

end SignedTensorRemainder

section CumulativeWaveUpdates

open CorrectionState

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Old, particular and signed wave blocks together are band-limited by the largest of the
three bandwidths. -/
theorem twoWaveUpdates_band {old particular signed : HarmonicBlock D} {N M K : ℕ}
    (ho : old.BandLimited N) (hp : particular.BandLimited M) (hs : signed.BandLimited K) :
    (HarmonicWaveInteraction.addBlock (HarmonicWaveInteraction.addBlock old particular)
      signed).BandLimited (max (max N M) K) :=
  addBlock_band (addBlock_band ho hp) hs

end CumulativeWaveUpdates

section LocalCommonClock

open CorrectionState PhysicalMeanDomain

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- The common clock cancels the local residual. Localization is
used only to prove a germ identity for the same torus inverse. -/
private theorem temporalAtIndex_local_fast (h : ℝ) (n i : ℕ) {V : Set S} (hV : IsOpen V)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (slowDomain V))
    (hp : PeriodicOn V f) {x : PressureStream.Lift S} (hx : x.2.1 ∈ V) :
    MeanChartCompatibility.fastAtIndex h n i (MeanChartCompatibility.temporalAtIndex h n i f) x =
      -TemporalMeanUpdate.centered f x := by
  obtain ⟨cutoff, _, hsupport, hglobal, he⟩ := exists_fiber_localization hV hx hf
  have hd := ((desiredIncrement_fiberLocal h n).germ he).eventuallyEq x.1 x.2.2
  have hc := ((centered_fiberLocal.germ he).eventuallyEq x.1 x.2.2).self_of_nhds
  have hi : MeanChartCompatibility.temporalAtIndex h n i (localize cutoff f) =ᶠ[nhds x]
      MeanChartCompatibility.temporalAtIndex h n i f := by
    rw [MeanChartCompatibility.temporalAtIndex_eq_native,
      MeanChartCompatibility.temporalAtIndex_eq_native]
    exact hd.mono fun y hy ↦ congrArg (MeanChartCompatibility.commonRatio h n i * ·) hy
  have hsolve := MeanChartCompatibility.temporalAtIndex_fast_cancellation h n i hglobal
    (localize_periodic hsupport hp) x
  simpa only [MeanChartCompatibility.fastAtIndex, PressureStream.graphDz, hi.fderiv_eq, hc] using
      hsolve

end LocalCommonClock

section GaugeMeanBookkeeping

open CorrectionState VariableGaugeMean

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Pressure change made by the gauge temporal stage. -/
noncomputable def gaugeTemporalPressureChange (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × Plane) (c : Context (PressureStream.Lift S))
    (u : State (PressureStream.Lift S)) : ScalarField (PressureStream.Lift S) :=
  (temporalStageState g h index axial c u).pressure - u.pressure

/-- Pressure change made by the gauge rank stage. -/
noncomputable def gaugeRankPressureChange (g : GaugeData S) (r : RankData S)
    (axial : S × Plane) (c : Context (PressureStream.Lift S))
    (u : State (PressureStream.Lift S)) : ScalarField (PressureStream.Lift S) :=
  (rankStageState g r axial c u).pressure - u.pressure

/-- The gauge temporal stage does not change the wave covariance. -/
theorem gaugeTemporalStage_covariance (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × Plane) (c : Context (PressureStream.Lift S))
    (u : State (PressureStream.Lift S)) :
    (temporalStageState g h index axial c u).covariance = u.covariance := by
  simp only [temporalStageState, reconstructState, State.addIncrement, add_zero]
  rfl

/-- The gauge rank stage does not change the wave covariance. -/
theorem gaugeRankStage_covariance (g : GaugeData S) (r : RankData S)
    (axial : S × Plane) (c : Context (PressureStream.Lift S))
    (u : State (PressureStream.Lift S)) :
    (rankStageState g r axial c u).covariance = u.covariance := by
  simp only [rankStageState, reconstructState, State.addIncrement, add_zero]
  rfl

end GaugeMeanBookkeeping

section GaugeTemporalResidual

open CorrectionState VariableGaugeMean PhysicalMeanDomain

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- The gauge stream may differ from the desired axial inverse;
its entire fast derivative is retained as the named axial alias. -/
private theorem gaugeTemporal_fastCancellation {U : Set (PressureStream.Lift S)} (hU : IsOpen U)
    {V : Set S} (hV : IsOpen V) (hUV : ∀ x ∈ U, x.2.1 ∈ V)
    (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ) (axial : S × Plane)
    (c : Context (PressureStream.Lift S)) (u : State (PressureStream.Lift S))
    (hv : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hfast : ∀ n, c.operators.fastCoefficient n =
      ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h))
    (hi : SmoothTriple U (temporalIncrementState g h index axial c u))
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (slowDomain V))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (slowDomain V))
    (hpθ : ∀ n, PeriodicOn V (u.thetaResidual c n))
    (hpz : ∀ n, PeriodicOn V (u.axialResidual c n))
    (n : ℕ) {x : PressureStream.Lift S} (hx : x ∈ U) :
    c.operators.fastTime (temporalIncrementState g h index axial c u).angular n x +
        (u.thetaResidual c n x - meanBar (u.thetaResidual c) n x) = 0 ∧
      c.operators.fastTime (temporalIncrementState g h index axial c u).axial n x +
        (u.axialResidual c n x - meanBar (u.axialResidual c) n x) =
          temporalAliasState g h index c u n (x, 0) 2 := by
  have hθf := temporalAtIndex_local_fast h n (index n) hV (hθ n) (hpθ n) (hUV x hx)
  have hzf := temporalAtIndex_local_fast h n (index n) hV (hz n) (hpz n) (hUV x hx)
  let desired : ScalarField (PressureStream.Lift S) := fun m ↦
    MeanChartCompatibility.temporalAtIndex h m (index m) (u.axialResidual c m)
  have hdes : DifferentiableAt ℝ (desired n) x :=
    ((VariableGaugeMean.temporalAtIndex_contDiffOn h n (index n) hV (hz n) (hpz n)).contDiffAt
      ((slowDomain_open hV).mem_nhds (hUV x hx))).differentiableAt (by simp)
  have hinc : DifferentiableAt ℝ ((temporalIncrementState g h index axial c u).axial n) x :=
    ((hi.axial n).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hd : HasFDerivAt (temporalAxialDifference g h index c u n)
      (fderiv ℝ (desired n) x -
        fderiv ℝ ((temporalIncrementState g h index axial c u).axial n) x) x :=
    hdes.hasFDerivAt.sub hinc.hasFDerivAt
  have he : c.operators.fastTime (temporalAxialDifference g h index c u) n x =
      c.operators.fastTime desired n x -
        c.operators.fastTime (temporalIncrementState g h index axial c u).axial n x := by
    simp only [Operators.fastTime, hd.fderiv, _root_.sub_apply, mul_sub]
  constructor
  · rw [common_fastTime h index c hv hfast]
    change MeanChartCompatibility.fastAtIndex h n (index n)
      (MeanChartCompatibility.temporalAtIndex h n (index n) (u.thetaResidual c n)) x + _ = 0
    rw [hθf]
    simp only [TemporalMeanUpdate.centered, meanBar]
    ring
  · have hdesired : c.operators.fastTime desired n x =
        -(u.axialResidual c n x - meanBar (u.axialResidual c) n x) := by
      rw [common_fastTime h index c hv hfast]
      exact hzf
    change _ = -c.operators.fastTime (temporalAxialDifference g h index c u) n x
    rw [he, hdesired]
    ring

/-- After the gauge temporal stage, the azimuthal residual is its torus average plus the
remainder from the mean increment: step (iii) of Proposition 9.6 removes the part with
zero auxiliary average. -/
private theorem gaugeTemporalStage_theta_exact {U : Set (PressureStream.Lift S)} (hU : IsOpen U)
    {V : Set S} (hV : IsOpen V) (hUV : ∀ x ∈ U, x.2.1 ∈ V)
    (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ) (axial : S × Plane)
    (c : Context (PressureStream.Lift S)) (u : State (PressureStream.Lift S))
    (hv : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hfast : ∀ n, c.operators.fastCoefficient n =
      ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h))
    (hprofile : ContDiffOn ℝ ∞ c.operators.radialProfile U)
    (hb : SmoothTriple U c.base) (hm : SmoothTriple U u.mean)
    (hi : SmoothTriple U (temporalIncrementState g h index axial c u))
    (hW : ∀ i j, SmoothOn U (u.covariance i j))
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (slowDomain V))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (slowDomain V))
    (hpθ : ∀ n, PeriodicOn V (u.thetaResidual c n))
    (hpz : ∀ n, PeriodicOn V (u.axialResidual c n)) :
    Agree U ((temporalStageState g h index axial c u).thetaResidual c)
      (meanBar (u.thetaResidual c) + thetaRemainder c.operators c.base u.mean
        (temporalIncrementState g h index axial c u)) := by
  have he := thetaResidual_change hU c.operators hprofile hb hm hi u.covariance hW c.virtualTheta
  have hnew : (temporalStageState g h index axial c u).thetaResidual c =
      MeanIncrementBounds.thetaResidual c.operators c.base
        (updated u.mean (temporalIncrementState g h index axial c u)) u.covariance
            c.virtualTheta := by
    simp [State.thetaResidual, temporalStageState,
      reconstructState, State.addIncrement]
    rfl
  intro n x hx
  have hc := (gaugeTemporal_fastCancellation hU hV hUV g h index axial c u hv hfast
    hi hθ hz hpθ hpz n hx).1
  have he' := he n hx
  rw [hnew]
  simp only [Pi.add_apply, Pi.sub_apply] at he' ⊢
  change _ - u.thetaResidual c n x = _ at he'
  linarith

/-- After the gauge temporal stage, the axial residual minus the temporal alias is its torus
average plus the remainder from the mean and pressure increments. -/
private theorem gaugeTemporalStage_axial_exact {U : Set (PressureStream.Lift S)} (hU : IsOpen U)
    {V : Set S} (hV : IsOpen V) (hUV : ∀ x ∈ U, x.2.1 ∈ V)
    (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ) (axial : S × Plane)
    (c : Context (PressureStream.Lift S)) (u : State (PressureStream.Lift S))
    (hv : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hfast : ∀ n, c.operators.fastCoefficient n =
      ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h))
    (hprofile : ContDiffOn ℝ ∞ c.operators.radialProfile U)
    (hb : SmoothTriple U c.base) (hm : SmoothTriple U u.mean)
    (hi : SmoothTriple U (temporalIncrementState g h index axial c u))
    (hW : ∀ i j, SmoothOn U (u.covariance i j))
    (hp : SmoothOn U u.pressure)
    (hnp : SmoothOn U (temporalStageState g h index axial c u).pressure)
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (slowDomain V))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (slowDomain V))
    (hpθ : ∀ n, PeriodicOn V (u.thetaResidual c n))
    (hpz : ∀ n, PeriodicOn V (u.axialResidual c n)) :
    Agree U (fun n x ↦ (temporalStageState g h index axial c u).axialResidual c n x -
      temporalAliasState g h index c u n (x, 0) 2)
      (meanBar (u.axialResidual c) + axialRemainder c.operators c.base u.mean
        (temporalIncrementState g h index axial c u)
            (gaugeTemporalPressureChange g h index axial c u)) := by
  have he := axialResidual_change hU c.operators hprofile hb hm hi u.covariance hW u.pressure
    (gaugeTemporalPressureChange g h index axial c u) c.virtualAxial hp (hnp.sub hp)
  have hpressure : u.pressure + gaugeTemporalPressureChange g h index axial c u =
      (temporalStageState g h index axial c u).pressure := by cas
  have hnew : (temporalStageState g h index axial c u).axialResidual c =
      MeanIncrementBounds.axialResidual c.operators c.base
        (updated u.mean (temporalIncrementState g h index axial c u)) u.covariance
        (u.pressure + gaugeTemporalPressureChange g h index axial c u) c.virtualAxial := by
    rw [hpressure]
    simp [State.axialResidual, temporalStageState,
      reconstructState, State.addIncrement]
    rfl
  intro n x hx
  have hc := (gaugeTemporal_fastCancellation hU hV hUV g h index axial c u hv hfast
    hi hθ hz hpθ hpz n hx).2
  have he' := he n hx
  rw [hnew]
  simp only [Pi.add_apply, Pi.sub_apply] at he' ⊢
  change _ - u.axialResidual c n x = _ at he'
  linarith

end GaugeTemporalResidual

section GaugeTemporalGain

open CorrectionState VariableGaugeMean PhysicalMeanDomain

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- The variable-gauge temporal update has the same differentiated
mean remainder as the fixed-gauge update. Its axial alias remains explicit. -/
theorem gaugeTemporalStage_mean_gain {s : StripData (PressureStream.Lift S)}
    {V : Set S} (hV : IsOpen V) (hUV : ∀ x ∈ s.domain, x.2.1 ∈ V)
    (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ) (axial : S × Plane)
    (c : Context (PressureStream.Lift S)) (u : State (PressureStream.Lift S)) {H κ β : ℝ}
    (hv : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hfast : ∀ n, c.operators.fastCoefficient n =
      ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h))
    (ho : OperatorBounds s c.operators κ) (hb : BaseBounds s c.base)
    (hu : CorrectionState.CumulativeBounds s u)
    (hi : IncrementBounds s H (temporalIncrementState g h index axial c u))
    (hdp : MeanClass s H (gaugeTemporalPressureChange g h index axial c u))
    (hW : ∀ i j, SmoothOn s.domain (u.covariance i j))
    (hbarθ : MeanClass s β (meanBar (u.thetaResidual c)))
    (hbarz : MeanClass s β (meanBar (u.axialResidual c)))
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (slowDomain V))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (slowDomain V))
    (hpθ : ∀ n, PeriodicOn V (u.thetaResidual c n))
    (hpz : ∀ n, PeriodicOn V (u.axialResidual c n))
    (hH : 9 / 10 ≤ H) (hβ : β ≤ H + 1 - 2 * κ) :
    MeanClass s β ((temporalStageState g h index axial c u).thetaResidual c) ∧
      MeanClass s β (fun n x ↦ (temporalStageState g h index axial c u).axialResidual c n x -
        temporalAliasState g h index c u n (x, 0) 2) := by
  have hnp : SmoothOn s.domain (temporalStageState g h index axial c u).pressure := by
    have he : (temporalStageState g h index axial c u).pressure =
        u.pressure + gaugeTemporalPressureChange g h index axial c u := by cas
    rw [he]
    exact fun n ↦ (hu.pressure.smooth n).add (hdp.smooth n)
  constructor
  · apply class_congr (hbarθ.add ((thetaRemainder_mem ho hb hu.velocity hi hH).mono_exponent hβ))
    exact gaugeTemporalStage_theta_exact s.isOpen_domain hV hUV g h index axial c u hv hfast
      (ho.radialProfile.smooth 0) hb.smooth hu.velocity.smooth hi.smooth hW hθ hz hpθ hpz
  · apply class_congr
      (hbarz.add ((axialRemainder_mem ho hb hu.velocity hi hH hdp).mono_exponent hβ))
    exact gaugeTemporalStage_axial_exact s.isOpen_domain hV hUV g h index axial c u hv hfast
      (ho.radialProfile.smooth 0) hb.smooth hu.velocity.smooth hi.smooth hW hu.pressure.smooth hnp
      hθ hz hpθ hpz

end GaugeTemporalGain

section WaveMeanResidual

open CorrectionState VariableGaugeMean

/-- The zero mean triple. -/
noncomputable def zeroTriple : Triple D := ⟨0, 0, 0⟩

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Updating by the zero triple changes nothing. -/
theorem updated_zeroTriple (m : Triple D) : updated m zeroTriple = m := by
  apply triple_ext <;> simp only [updated, zeroTriple, add_zero]

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Insert the oscillation and its excluded error, then
reconstruct pressure from the resulting covariance. -/
noncomputable def gaugeWaveStage (g : GaugeData S) (c : Context (PressureStream.Lift S))
    (u : State (PressureStream.Lift S)) (w : Oscillation (PressureStream.Lift S))
    (q : OscillatoryScalar (PressureStream.Lift S)) (e : ExcludedErrors (PressureStream.Lift S)) :
    State (PressureStream.Lift S) :=
  reconstructState g c (u.addIncrement zeroTriple 0 w q e)

/-- Pressure change made by the gauge wave stage. -/
noncomputable def gaugeWavePressureChange (g : GaugeData S) (c : Context (PressureStream.Lift S))
    (u : State (PressureStream.Lift S)) (w : Oscillation (PressureStream.Lift S))
    (q : OscillatoryScalar (PressureStream.Lift S)) (e : ExcludedErrors (PressureStream.Lift S)) :
    ScalarField (PressureStream.Lift S) := (gaugeWaveStage g c u w q e).pressure - u.pressure

/-- The gauge wave stage leaves the mean velocity unchanged. -/
theorem gaugeWaveStage_mean (g : GaugeData S) (c : Context (PressureStream.Lift S))
    (u : State (PressureStream.Lift S)) (w : Oscillation (PressureStream.Lift S))
    (q : OscillatoryScalar (PressureStream.Lift S)) (e : ExcludedErrors (PressureStream.Lift S)) :
    (gaugeWaveStage g c u w q e).mean = u.mean := updated_zeroTriple u.mean

/-- The gauge wave stage keeps the cumulative bounds (9.9) when its pressure change has order
at least `9/10`. -/
theorem gaugeWaveStage_cumulative {s : StripData (PressureStream.Lift S)} {α : ℝ}
    (g : GaugeData S) (c : Context (PressureStream.Lift S))
    (u : State (PressureStream.Lift S)) (w : Oscillation (PressureStream.Lift S))
    (q : OscillatoryScalar (PressureStream.Lift S)) (e : ExcludedErrors (PressureStream.Lift S))
    (hm : CorrectionState.CumulativeBounds s u)
    (hδp : MeanClass s α (gaugeWavePressureChange g c u w q e)) (hα : 9 / 10 ≤ α) :
    CorrectionState.CumulativeBounds s (gaugeWaveStage g c u w q e) := by
  constructor
  · rw [gaugeWaveStage_mean]
    exact hm.velocity
  · have he : (gaugeWaveStage g c u w q e).pressure =
        u.pressure + gaugeWavePressureChange g c u w q e := by unfold gaugeWavePressureChange; abel
    rw [he]
    exact hm.pressure.add (hδp.mono_exponent hα)

end WaveMeanResidual

end NavierStokes.CorrectionStep
