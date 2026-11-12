/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Correction.State
import NavierStokes.Waves
import NavierStokes.Waves.Bounds.Linear
import NavierStokes.Mean.Updates.TemporalMeanUpdate
import NavierStokes.Mean.Updates.RankUpdate
import NavierStokes.Original.Iteration.Correction.Construction
import NavierStokes.Mean.Updates.IntegratedMeanBalances
import NavierStokes.Iteration.Cycle.DefectIncrementBounds
import NavierStokes.Waves.Bounds.Interaction
import NavierStokes.Waves.Bounds.Covariance
import NavierStokes.Torus.Harmonics.Interaction.ErrorHarmonics
import NavierStokes.Waves.Primary.Assembly.FieldAssembly
import NavierStokes.Waves.Particular.Wave.Bounds
import NavierStokes.Mean.Moments.StateMomentBalances
import NavierStokes.Waves.Signed.Physical.WaveUpdate
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean
import NavierStokes.Waves.Primary.Bounds.MaterialDefect
import NavierStokes.Waves.Primary.Bounds.ResidualClass
import NavierStokes.Waves.Physical.LabelSums
import NavierStokes.Original.Mean.Local.RankDefect
import NavierStokes.Waves.Primary.UniformWeights
import NavierStokes.Original.Iteration.Cycle.Rank.StateBounds
import NavierStokes.Original.Mean.Moments.MovingBounds
import NavierStokes.Original.Mean.Gauge.Balance.MassPreservation
import NavierStokes.Original.Waves.Primary.Bounds.TargetBounds
import NavierStokes.Original.Iteration.Context.ContextAssembly
import NavierStokes.Original.Iteration.Context.CommonBaseContext
import NavierStokes.Original.Waves.Periodic.PhaseAssembly
import NavierStokes.Original.Iteration.Context.RankPatch
import NavierStokes.Original.Waves.Native.Extension.BandExtension

/-!
# Primary pieces of the initial correction

A primary piece is one wave of the primary family, given by its wave coefficients and cutoff on a
strip, together with its corrected coefficients, velocity, tangential velocity and pressure. These
pieces start the initialization of Proposition 9.5. Each piece has support inclusions, an excluded
error of vanishing angular mean and a harmonic block representation. The pieces sum to the state
`bandSeed`, and the gauge stages applied to it give the initialized state. With zero mean velocity
the mean residuals reduce to the stress divergence, which gives the starting mean classes.

## Main definitions

* `PrimaryPiece`: the data of one primary label.
* `PrimaryPiece.velocity`, `PrimaryPiece.pressure`: the velocity and pressure of a piece.
* `bandSeed`: the state made of the summed primary pieces with zero mean.
* `GaugeInitialization.initializedBands`: the initialized state of Proposition 9.5.

## Main results

* `PrimaryPiece.excluded_mean_zero`: the excluded error of a piece has zero angular mean.
* `PrimaryPiece.harmonicBlock_represents`: the harmonic block represents the velocity and
  pressure of a piece.
* `zeroMean_gr_mem`, `zeroMean_theta_mem`, `zeroMean_axial_mem`: with zero mean, the mean
  residuals lie in the mean class of exponent `1 - κ`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.5: the primary waves, and the mean residuals (9.11) before the mean
  velocities are added.
-/

noncomputable section

namespace NavierStokes.CorrectionInitialization

open Set Filter MeasureTheory CorrectionState MovingMomentBounds
open scoped BigOperators ContDiff Topology InnerProductSpace

section Primary

open WeightedClasses LinearWaveBounds HarmonicCalculus

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The primitive data of one primary label. Its velocity `PrimaryPiece.velocity` is the curl of
the cutoff wave, and its pressure is the cutoff pressure mode. -/
structure PrimaryPiece (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The strip carrying the piece: its domain, small parameters and weights. -/
  strip : StripData X
  /-- The radial, auxiliary and axial chart directions. -/
  directions : GraphDirections X
  /-- The wave coefficients of the piece before the cutoff. -/
  coefficients : WaveCoefficients X
  /-- The cutoff function on each band. -/
  cutoff : ℕ → X → ℝ

namespace PrimaryPiece

/-- The corrected coefficients of the piece, after the curl correction of the cutoff. -/
noncomputable def exactCoefficients (p : PrimaryPiece X) : WaveCoefficients X :=
  p.coefficients.corrected p.strip p.directions p.cutoff

/-- The primary velocity: the real part of the vector mode of the corrected amplitude. -/
noncomputable def velocity (p : PrimaryPiece X) : ℕ → X → Fin 3 → ℝ :=
  fun n x i ↦ (vectorMode (p.coefficients.frequency n) (p.coefficients.phase n)
    (p.exactCoefficients.amplitude n) x i).re

/-- The tangent velocity: the real part of the vector mode of the cutoff amplitude,
before the curl correction. -/
noncomputable def tangentVelocity (p : PrimaryPiece X) : ℕ → X → Fin 3 → ℝ :=
  fun n x i ↦ (vectorMode (p.coefficients.frequency n) (p.coefficients.phase n)
    ((p.coefficients.withCutoff p.cutoff).amplitude n) x i).re

/-- The primary pressure: the real part of the pressure mode of the corrected
coefficients. -/
noncomputable def pressure (p : PrimaryPiece X) : ℕ → X → ℝ :=
  fun n x ↦ (mode (p.coefficients.frequency n) (p.coefficients.phase n)
    (p.exactCoefficients.pressure n) x).re

/-- The excluded slot error of the piece as a real field. -/
noncomputable def excluded (p : PrimaryPiece X) : ℕ → X → Fin 3 → ℝ :=
  fun n x i ↦ (vectorMode (p.coefficients.frequency n) (p.coefficients.phase n)
    (excludedSlotError p.directions p.cutoff p.coefficients.amplitude 0 n) x i).re

/-- The good part of the linear residual of the piece. -/
noncomputable def linearGood (p : PrimaryPiece X) : ℕ → X → ComplexVector :=
  p.coefficients.constructedGood p.strip p.directions p.cutoff

/-- The good part of the linear residual as a real field. -/
noncomputable def linearGoodField (p : PrimaryPiece X) : ℕ → X → Fin 3 → ℝ :=
  fun n x i ↦ (vectorMode (p.coefficients.frequency n) (p.coefficients.phase n)
    (p.linearGood n) x i).re

/-- The linear residual of the corrected coefficients as a real field. -/
noncomputable def linearResidual (p : PrimaryPiece X) : ℕ → X → Fin 3 → ℝ :=
  fun n x i ↦ (p.exactCoefficients.harmonicResidual p.strip p.directions n x i).re

end PrimaryPiece

end Primary

section PrimarySupport

open LinearWaveBounds HarmonicCalculus

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace PrimaryPiece

/-- The primary velocity is supported inside the support of the cutoff amplitude. -/
theorem velocity_tsupport_subset_tangent (p : PrimaryPiece X) (n : ℕ) :
    tsupport (p.velocity n) ⊆ tsupport ((p.coefficients.withCutoff p.cutoff).amplitude n) := by
  have hc : tsupport (p.exactCoefficients.amplitude n) ⊆
      tsupport ((p.coefficients.withCutoff p.cutoff).amplitude n) := by
    refine (tsupport_add _ _).trans (union_subset subset_rfl ?_)
    unfold WaveCoefficients.curlCorrection CurlClassBounds.curlRemainder
    exact (tsupport_smul_subset_right _ _).trans
      ((tsupport_smul_subset_right _ _).trans
        ((CurlClassBounds.cylindricalCurl_tsupport_subset _ _ _ _ _).trans
          (CurlClassBounds.coefficient_tsupport_subset _ _ _ _ _ _)))
  apply Set.Subset.trans _ hc
  apply closure_mono
  intro x hx ha
  apply hx
  funext i
  simp [velocity, vectorMode, mode, ha]

/-- The tangent velocity is supported inside the support of the cutoff amplitude. -/
theorem tangentVelocity_tsupport_subset (p : PrimaryPiece X) (n : ℕ) :
    tsupport (p.tangentVelocity n) ⊆
        tsupport ((p.coefficients.withCutoff p.cutoff).amplitude n) := by
  apply closure_mono
  intro x hx ha
  apply hx
  funext i
  simp [tangentVelocity, vectorMode, mode, ha]

end PrimaryPiece

end PrimarySupport

section PrimaryExcluded

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

namespace PrimaryPiece

/-- The harmonic block of the excluded slot error. -/
noncomputable def excludedBlock (p : PrimaryPiece (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) : HarmonicBlock D :=
  ErrorHarmonics.gaussianBlock p.directions p.cutoff p.coefficients.amplitude 0 1
    p.coefficients.frequency Φ kp

/-- The excluded block represents the excluded field. -/
theorem excludedBlock_represents (p : PrimaryPiece (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (hcut : ∀ n, ContDiff ℝ ∞ (p.cutoff n))
    (hcutAngle : ErrorHarmonics.AngleIndependent p.cutoff)
    (ha : ErrorHarmonics.AngleIndependent p.coefficients.amplitude)
    (hphase : ∀ n x θ, p.coefficients.frequency n * p.coefficients.phase n (x, θ) =
      p.coefficients.frequency n * Φ n x + (kp n : ℝ) * θ) :
    (p.excludedBlock Φ kp).oscillation = p.excluded := by
  have he := ErrorHarmonics.gaussianBlock_represents p.directions 1 p.coefficients.frequency Φ
      p.coefficients.phase kp (source := (0 : ℕ → D × ℝ → HarmonicCalculus.ComplexVector))
      hcut hcutAngle ha (fun _ _ _ ↦ rfl) hphase
  funext n x i
  simpa only [excludedBlock, ErrorHarmonics.gaussianField, Int.cast_one, mul_one, excluded] using
    congrArg (fun f : Oscillation D ↦ f n x i) he

/-- The excluded field is angularly continuous. -/
theorem excluded_angularContinuous (p : PrimaryPiece (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (hcut : ∀ n, ContDiff ℝ ∞ (p.cutoff n))
    (hcutAngle : ErrorHarmonics.AngleIndependent p.cutoff)
    (ha : ErrorHarmonics.AngleIndependent p.coefficients.amplitude)
    (hphase : ∀ n x θ, p.coefficients.frequency n * p.coefficients.phase n (x, θ) =
      p.coefficients.frequency n * Φ n x + (kp n : ℝ) * θ) :
    LabelSumBounds.AngularContinuous p.excluded := by
  rw [← excludedBlock_represents p Φ kp hcut hcutAngle ha hphase]
  intro n x i
  exact Complex.continuous_re.comp (HarmonicFields.field_angular_continuous _ _ _ _ _)

/-- The retained primary Gaussian error is a nonzero angular
harmonic, so its angular mean vanishes exactly. -/
theorem excluded_mean_zero (p : PrimaryPiece (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) (hkp : ∀ n, kp n ≠ 0)
    (hcut : ∀ n, ContDiff ℝ ∞ (p.cutoff n))
    (hcutAngle : ErrorHarmonics.AngleIndependent p.cutoff)
    (ha : ErrorHarmonics.AngleIndependent p.coefficients.amplitude)
    (hphase : ∀ n x θ, p.coefficients.frequency n * p.coefficients.phase n (x, θ) =
      p.coefficients.frequency n * Φ n x + (kp n : ℝ) * θ) :
    CorrectionStep.angularMeanVector p.excluded = 0 := by
  rw [← excludedBlock_represents p Φ kp hcut hcutAngle ha hphase]
  funext n x i
  change HarmonicResidual.realAngularMean (fun θ ↦
    (HarmonicFields.field ((p.excludedBlock Φ kp).velocity n i)
      (p.coefficients.frequency n) (Φ n) (kp n) (x, θ)).re) = 0
  rw [HarmonicResidual.realAngularMean_field _ _ _ (hkp n) x]
  let a : D → ℂ := fun y ↦ LinearWaveBounds.excludedSlotError p.directions p.cutoff
    p.coefficients.amplitude 0 n (y, 0) i / 2
  change ((Finsupp.single (1 : ℤ) a 0 x) +
    star (Finsupp.single (1 : ℤ) a (-0) x)).re = 0
  simp

end PrimaryPiece

end PrimaryExcluded

section Construction

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {ι : Type}

/-- The state whose oscillation, pressure and excluded error are the sums of the primary
pieces over the active labels of each band, with zero mean. The active labels may depend on the
band, and no bound on their number enters the construction. -/
noncomputable def bandSeed (labels : ℕ → Finset ι) (pieces : ι → PrimaryPiece (D × ℝ))
    (baseError : Oscillation D) : State D where
  mean := ⟨0, 0, 0⟩
  pressure := 0
  oscillation := LabelSumBounds.fieldSum labels (fun l ↦ (pieces l).velocity)
  oscillatoryPressure := fun n p ↦ ∑ l ∈ labels n, (pieces l).pressure n p
  errors := ⟨baseError, LabelSumBounds.fieldSum labels (fun l ↦ (pieces l).excluded), 0⟩

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

end Construction

namespace GaugeInitialization

open VariableGaugeMean

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {ι : Type}

/-- Record the radial pressure alias of the state in its alias error. -/
noncomputable def retainPressureAlias (g : GaugeData S) (c : Context (PressureStream.Lift S))
    (u : State (PressureStream.Lift S)) : State (PressureStream.Lift S) :=
  { u with errors := ⟨u.errors.base, u.errors.gaussian,
      u.errors.aliasError + pressureAliasState g c u⟩ }

end GaugeInitialization

namespace GaugeInitialization

open VariableGaugeMean

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {ι : Type}

/-- The reconstructed state of the summed primary bands. -/
noncomputable def primaryBands (g : GaugeData S) (c : Context (PressureStream.Lift S))
    (labels : ℕ → Finset ι) (pieces : ι → PrimaryPiece (PressureStream.Lift S × ℝ))
    (baseError : Oscillation (PressureStream.Lift S)) : State (PressureStream.Lift S) :=
  reconstructState g c (bandSeed labels pieces baseError)

/-- The primary bands after the temporal mean stage. -/
noncomputable def temporalBands (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × Plane) (c : Context (PressureStream.Lift S))
    (labels : ℕ → Finset ι) (pieces : ι → PrimaryPiece (PressureStream.Lift S × ℝ))
    (baseError : Oscillation (PressureStream.Lift S)) : State (PressureStream.Lift S) :=
  temporalStageState g h index axial c (primaryBands g c labels pieces baseError)

/-- The primary bands after the temporal and rank stages. -/
noncomputable def rankBands (g : GaugeData S) (r : RankData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × Plane) (c : Context (PressureStream.Lift S))
    (labels : ℕ → Finset ι) (pieces : ι → PrimaryPiece (PressureStream.Lift S × ℝ))
    (baseError : Oscillation (PressureStream.Lift S)) : State (PressureStream.Lift S) :=
  rankStageState g r axial c (temporalBands g h index axial c labels pieces baseError)

/-- The initialized state of Proposition 9.5: the primary bands after both mean stages,
with the radial pressure alias recorded. -/
noncomputable def initializedBands (g : GaugeData S) (r : RankData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × Plane) (c : Context (PressureStream.Lift S))
    (labels : ℕ → Finset ι) (pieces : ι → PrimaryPiece (PressureStream.Lift S × ℝ))
    (baseError : Oscillation (PressureStream.Lift S)) : State (PressureStream.Lift S) :=
  retainPressureAlias g c (rankBands g r h index axial c labels pieces baseError)

/-- The initialized oscillation is the sum of the primary velocities. -/
theorem initializedBands_oscillation (g : GaugeData S) (r : RankData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × Plane) (c : Context (PressureStream.Lift S))
    (labels : ℕ → Finset ι) (pieces : ι → PrimaryPiece (PressureStream.Lift S × ℝ))
    (baseError : Oscillation (PressureStream.Lift S)) :
    (initializedBands g r h index axial c labels pieces baseError).oscillation =
      LabelSumBounds.fieldSum labels (fun l ↦ (pieces l).velocity) := by
  simp [initializedBands, retainPressureAlias, rankBands, temporalBands, primaryBands, bandSeed,
    rankStageState, temporalStageState, reconstructState, State.addIncrement]

/-- The alias error of the initialized state collects the temporal alias and the radial
pressure alias. -/
theorem initializedBands_error_components (g : GaugeData S) (r : RankData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × Plane) (c : Context (PressureStream.Lift S))
    (labels : ℕ → Finset ι) (pieces : ι → PrimaryPiece (PressureStream.Lift S × ℝ))
    (baseError : Oscillation (PressureStream.Lift S)) :
    (initializedBands g r h index axial c labels pieces baseError).errors.base = baseError ∧
    (initializedBands g r h index axial c labels pieces baseError).errors.gaussian =
      LabelSumBounds.fieldSum labels (fun l ↦ (pieces l).excluded) ∧
    (initializedBands g r h index axial c labels pieces baseError).errors.aliasError =
      temporalAliasState g h index c (primaryBands g c labels pieces baseError) +
        pressureAliasState g c (rankBands g r h index axial c labels pieces baseError) := by
  simp [initializedBands, retainPressureAlias, rankBands, temporalBands, primaryBands, bandSeed,
    rankStageState, temporalStageState, reconstructState, State.addIncrement,
    ExcludedErrors.add, ExcludedErrors.zero]

end GaugeInitialization

section BandExcludedMean

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {ι : Type}

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- For angularly continuous summands, the angular mean of a labeled sum is the sum of
the angular means. -/
theorem angularMeanVector_fieldSum (labels : ℕ → Finset ι) (f : ι → Oscillation D)
    (hc : ∀ n l, l ∈ labels n → ∀ x i, Continuous (fun θ : ℝ ↦ f l n (x, θ) i)) :
    CorrectionStep.angularMeanVector (LabelSumBounds.fieldSum labels f) =
      fun n x i ↦ ∑ l ∈ labels n, CorrectionStep.angularMeanVector (f l) n x i := by
  funext n x i
  simpa only [CorrectionStep.angularMeanVector, angularAverage,
    HarmonicResidual.realAngularMean, HarmonicFields.period, LabelSumBounds.fieldSum] using
    HarmonicResidual.realAngularMean_sum (labels n) (fun l θ ↦ f l n (x, θ) i)
      (fun l hl ↦ hc n l hl x i)

end BandExcludedMean

namespace PrimaryHarmonics

open WeightedClasses HarmonicFields

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A primary mode and its pressure, with the conjugate negative mode. -/
noncomputable def block (a : LinearWaveBounds.WaveCoefficients (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) : HarmonicBlock D where
  velocity n i := ErrorHarmonics.conjugatePair 1 (fun x ↦ a.amplitude n (x, 0) i)
  pressure n := ErrorHarmonics.conjugatePair 1 (fun x ↦ a.pressure n (x, 0))
  frequency := a.frequency
  phase := Φ
  angularFrequency := kp

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A primary block has band 1. -/
theorem block_band (a : LinearWaveBounds.WaveCoefficients (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) : (block a Φ kp).BandLimited 1 :=
  ⟨fun _ _ ↦ ErrorHarmonics.band_conjugatePair 1 _,
    fun _ ↦ ErrorHarmonics.band_conjugatePair 1 _⟩

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The velocity of a primary block is the real vector mode of its amplitude. -/
theorem block_velocity_represents (a : LinearWaveBounds.WaveCoefficients (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (ha : ErrorHarmonics.AngleIndependent a.amplitude)
    (hphase : ∀ n x θ, a.frequency n * a.phase n (x, θ) =
      a.frequency n * Φ n x + (kp n : ℝ) * θ) (n : ℕ) (x : D × ℝ) (i : Fin 3) :
    (block a Φ kp).oscillation n x i =
      (HarmonicCalculus.vectorMode (a.frequency n) (a.phase n) (a.amplitude n) x i).re := by
  rw [HarmonicBlock.oscillation, block, ErrorHarmonics.field_conjugatePair, Complex.ofReal_re]
  change (a.amplitude n (x.1, 0) i * character 1
    (a.frequency n * Φ n x.1 + (kp n : ℝ) * x.2)).re = _
  have hc := character_eq_carrier 1 (a.frequency n) (a.phase n) x
  simp only [Int.cast_one, mul_one] at hc
  simp only [HarmonicCalculus.vectorMode, HarmonicCalculus.mode]
  rw [← hc, hphase n x.1 x.2, ha n x.1 x.2]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The pressure of a primary block is the real mode of its pressure. -/
private theorem block_pressure_represents (a : LinearWaveBounds.WaveCoefficients (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (ha : ErrorHarmonics.AngleIndependent a.pressure)
    (hphase : ∀ n x θ, a.frequency n * a.phase n (x, θ) =
      a.frequency n * Φ n x + (kp n : ℝ) * θ) (n : ℕ) (x : D × ℝ) :
    (block a Φ kp).oscillatoryPressure n x =
      (HarmonicCalculus.mode (a.frequency n) (a.phase n) (a.pressure n) x).re := by
  rw [HarmonicBlock.oscillatoryPressure, block, ErrorHarmonics.field_conjugatePair,
      Complex.ofReal_re]
  change (a.pressure n (x.1, 0) * character 1
    (a.frequency n * Φ n x.1 + (kp n : ℝ) * x.2)).re = _
  have hc := character_eq_carrier 1 (a.frequency n) (a.phase n) x
  simp only [Int.cast_one, mul_one] at hc
  simp only [HarmonicCalculus.mode]
  rw [← hc, hphase n x.1 x.2, ha n x.1 x.2]

end PrimaryHarmonics

section PrimaryBlocks

open WeightedClasses LinearWaveBounds HarmonicCalculus

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

namespace PrimaryPiece

/-- The harmonic block of the corrected coefficients. -/
noncomputable def harmonicBlock (p : PrimaryPiece (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) : HarmonicBlock D :=
  PrimaryHarmonics.block p.exactCoefficients Φ kp

/-- The harmonic block of the cutoff coefficients, before the curl correction. -/
noncomputable def tangentBlock (p : PrimaryPiece (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) : HarmonicBlock D :=
  PrimaryHarmonics.block (p.coefficients.withCutoff p.cutoff) Φ kp

/-- The difference between the corrected and cutoff amplitudes, with zero pressure. -/
noncomputable def differenceCoefficients (p : PrimaryPiece (D × ℝ)) : WaveCoefficients (D × ℝ) :=
  { p.coefficients with
    amplitude := fun n x ↦ p.exactCoefficients.amplitude n x -
      (p.coefficients.withCutoff p.cutoff).amplitude n x
    pressure := 0 }

/-- The harmonic block of the curl correction. -/
noncomputable def differenceBlock (p : PrimaryPiece (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) : HarmonicBlock D :=
  PrimaryHarmonics.block p.differenceCoefficients Φ kp

/-- The harmonic block represents the primary velocity and pressure. -/
theorem harmonicBlock_represents (p : PrimaryPiece (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (ha : ErrorHarmonics.AngleIndependent p.exactCoefficients.amplitude)
    (hp : ErrorHarmonics.AngleIndependent p.exactCoefficients.pressure)
    (hphase : ∀ n x θ, p.coefficients.frequency n * p.coefficients.phase n (x, θ) =
      p.coefficients.frequency n * Φ n x + (kp n : ℝ) * θ) :
    (p.harmonicBlock Φ kp).oscillation = p.velocity ∧
      (p.harmonicBlock Φ kp).oscillatoryPressure = p.pressure := by
  constructor
  · funext n x i
    exact PrimaryHarmonics.block_velocity_represents p.exactCoefficients Φ kp ha hphase n x i
  · funext n x
    exact PrimaryHarmonics.block_pressure_represents p.exactCoefficients Φ kp hp hphase n x

/-- The difference block represents the difference of the primary and tangent
velocities. -/
theorem differenceBlock_represents (p : PrimaryPiece (D × ℝ))
    (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (ha : ErrorHarmonics.AngleIndependent p.exactCoefficients.amplitude)
    (ht : ErrorHarmonics.AngleIndependent (p.coefficients.withCutoff p.cutoff).amplitude)
    (hphase : ∀ n x θ, p.coefficients.frequency n * p.coefficients.phase n (x, θ) =
      p.coefficients.frequency n * Φ n x + (kp n : ℝ) * θ) :
    (p.differenceBlock Φ kp).oscillation = p.velocity - p.tangentVelocity := by
  have hd : ErrorHarmonics.AngleIndependent p.differenceCoefficients.amplitude := by
    intro n x θ
    exact congrArg₂ (fun a b : ComplexVector ↦ a - b) (ha n x θ) (ht n x θ)
  funext n x i
  rw [show (p.differenceBlock Φ kp).oscillation n x i = _ from
    PrimaryHarmonics.block_velocity_represents p.differenceCoefficients Φ kp hd hphase n x i]
  simp [differenceCoefficients, velocity, tangentVelocity, vectorMode, mode, sub_mul]

end PrimaryPiece

end PrimaryBlocks


section ZeroMean

open MeanIncrementBounds WeightedClasses

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The radial derivative of zero is zero. -/
private theorem dr_zero (o : Operators D) : o.dr (0 : ScalarField D) = 0 := by
  funext n x
  simp [Operators.dr, graphDerivative]

/-- The axial derivative of zero is zero. -/
private theorem dz_zero (o : Operators D) : o.dz (0 : ScalarField D) = 0 := by
  funext n x
  simp [Operators.dz]

/-- The time derivative of zero is zero. -/
private theorem time_zero (o : Operators D) : o.time (0 : ScalarField D) = 0 := by
  funext n x
  simp [Operators.time, Operators.slowTime, Operators.fastTime]

/-- The viscous operator maps zero to zero. -/
private theorem viscosity_zero (o : Operators D) (k : ℝ) :
    o.viscosity k (0 : ScalarField D) = 0 := by
  funext n x
  simp [Operators.viscosity, dr_zero, dz_zero]

/-- With zero mean, `g_r` of (8.3) is the stress part alone. -/
theorem zeroMean_gr (c : Context D) (u : State D) (hm : u.mean = ⟨0, 0, 0⟩) :
    u.gr c = -(c.operators.radialDiv 1 (u.covariance 0 0) +
      c.operators.dz (u.covariance 2 0) - c.operators.invRadius * u.covariance 1 1) := by
  funext n x
  simp [State.gr, MeanIncrementBounds.gr, hm, radialRadial, axialRadial, radialAngular,
    time_zero, viscosity_zero]

/-- With zero mean, the angular mean residual is the stress divergence alone. -/
theorem zeroMean_theta (c : Context D) (u : State D) (hm : u.mean = ⟨0, 0, 0⟩) :
    u.thetaResidual c = c.operators.radialDiv 2 (u.covariance 0 1) +
      c.operators.dz (u.covariance 2 1) - c.operators.radialDiv 2 c.virtualTheta := by
  funext n x
  simp [State.thetaResidual, MeanIncrementBounds.thetaResidual, hm, thetaRadial, thetaAxial,
    time_zero, viscosity_zero]

/-- With zero mean, the axial mean residual is the stress divergence alone. -/
theorem zeroMean_axial (c : Context D) (u : State D) (hm : u.mean = ⟨0, 0, 0⟩) :
    u.axialResidual c = c.operators.radialDiv 1 (u.covariance 0 2) +
      c.operators.dz (u.covariance 2 2 + u.pressure) - c.operators.radialDiv 1 c.virtualAxial := by
  funext n x
  simp [State.axialResidual, MeanIncrementBounds.axialResidual, hm, axialRadial, axialAxial,
    time_zero, viscosity_zero]

/-- With zero mean and unit-exponent covariances, `g_r` lies in the mean class of
exponent `1 - κ`. -/
theorem zeroMean_gr_mem {s : StripData D} {κ : ℝ} (c : Context D) (u : State D)
    (ho : OperatorBounds s c.operators κ) (hm : u.mean = ⟨0, 0, 0⟩)
    (hW : ∀ i j, MeanClass s 1 (u.covariance i j)) :
    MeanClass s (1 - κ) (u.gr c) := by
  rw [zeroMean_gr c u hm]
  exact Class.neg (Class.sub ((ho.radialDiv (hW 0 0) 1).add
    ((ho.dz (hW 2 0)).mono_exponent (by linarith [ho.kappa_nonneg])))
    ((ho.inv_mul (hW 1 1)).mono_exponent (by linarith [ho.kappa_nonneg])))

/-- With zero mean and unit-exponent covariances, the angular mean residual lies in the
mean class of exponent `1 - κ`. -/
theorem zeroMean_theta_mem {s : StripData D} {κ : ℝ} (c : Context D) (u : State D)
    (ho : OperatorBounds s c.operators κ) (hm : u.mean = ⟨0, 0, 0⟩)
    (hW : ∀ i j, MeanClass s 1 (u.covariance i j))
    (hT : MeanClass s 1 c.virtualTheta) : MeanClass s (1 - κ) (u.thetaResidual c) := by
  rw [zeroMean_theta c u hm]
  exact Class.sub ((ho.radialDiv (hW 0 1) 2).add
    ((ho.dz (hW 2 1)).mono_exponent (by linarith [ho.kappa_nonneg])))
    (ho.radialDiv hT 2)

/-- With zero mean and unit-exponent covariances, the axial mean residual lies in the
mean class of exponent `1 - κ`. -/
theorem zeroMean_axial_mem {s : StripData D} {κ : ℝ} (c : Context D) (u : State D)
    (ho : OperatorBounds s c.operators κ) (hm : u.mean = ⟨0, 0, 0⟩)
    (hW : ∀ i j, MeanClass s 1 (u.covariance i j))
    (hT : MeanClass s 1 c.virtualAxial) (hp : MeanClass s (1 - κ) u.pressure) :
    MeanClass s (1 - κ) (u.axialResidual c) := by
  rw [zeroMean_axial c u hm]
  have hflux := ((hW 2 2).mono_exponent (show 1 - κ ≤ 1 by linarith [ho.kappa_nonneg])).add hp
  exact Class.sub ((ho.radialDiv (hW 0 2) 1).add
    ((ho.dz hflux).mono_exponent (by linarith))) (ho.radialDiv hT 1)

end ZeroMean

end NavierStokes.CorrectionInitialization
