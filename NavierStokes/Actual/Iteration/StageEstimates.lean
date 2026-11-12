/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Iteration.Physical.StageBounds
import NavierStokes.Actual.Cycle.ResidualBounds
import NavierStokes.Actual
import NavierStokes.Actual.Iteration.IntermediateDebtBounds
import NavierStokes.Iteration.Mixed.CandidateAssembly

/-!
# The run data of the correction iteration

`RunData B N0` bundles, for every cycle `j`, the analytic invariant of the state after `j`
cycles at accuracy `sigma j`, the step data of cycle `j` and the inputs of its particular stage.
From it one gets the step result of each cycle (`RunData.result`) and the slow class
`1 + σⱼ - 2κ` of the debt before the rank correction (`RunData.rank_class`). These feed the four
mean inputs of cycle `j`: temporal, rank, angular and pressure. The native exponents
`1 + σⱼ - 2κ`, `1/2 + σⱼ - κ` and `1 + σⱼ - κ` are the ledger exponents of stage `j + 1`, and
`backgroundLoss` is the loss of the initialized background.

## Main definitions

* `RunData`: the data of a full run of the correction iteration.
* `temporalInput`, `rankInput`, `angularInput`, `pressureInput`: the mean inputs of a cycle.
-/

noncomputable section

namespace NavierStokes.SelectedStageEstimates

open Set Function Filter ProblemStatement CorrectionState CorrectionStep
open CorrectionInitialization CorrectionInitialization.SelectedPrimary
open SelectedPhysicalStageBounds
open scoped ContDiff Topology BigOperators


/-! ## One fixed native iteration -/

/-- The analytic step data of cycle `j`, for the fixed parameters and the state after
`j` cycles. -/
noncomputable def StepData (B N0 j : ℕ)
    (H : SelectedCyclePreservation.Invariant (SelectedIterationLedger.sigma j)
      (SelectedCyclePreservation.state B N0 j)) : Type :=
  CorrectionAnalyticStep.StepData SelectedInitialization.geometry h (CommonWindow.index h)
    SelectedInitialization.axial
    (fun l ↦ SelectedParticularStageControls.canonicalParameters
        (SelectedCycleParameters.swap B N0 l))
    SelectedSignedStageControls.parameters rankData (commonContext B)
    (SelectedCyclePreservation.state B N0 j) SelectedInitialization.tangentBlock
    SelectedInitialization.envelope SelectedCoreSupport.refinedCarrier
    (SelectedCyclePreservation.staticData B) H (SelectedIterationLedger.sigma_admissible j)

/-- The data of a full run of the iteration: at every cycle `j`, the invariant of the
state at accuracy `sigma j`, the step data of the cycle and the particular stage
inputs. All refer to the same fixed parameters and initial state. -/
structure RunData (B N0 : ℕ) where
  /-- The analytic invariant of the state after `j` cycles. -/
  invariant : ∀ j, SelectedCyclePreservation.Invariant (SelectedIterationLedger.sigma j)
    (SelectedCyclePreservation.state B N0 j)
  /-- The step data of cycle `j`. -/
  step : ∀ j, StepData B N0 j (invariant j)
  /-- The inputs of the particular stage of cycle `j`. -/
  particular : ∀ j, SelectedParticularMeanGain.Inputs (SelectedCyclePreservation.state B N0 j)
    (SelectedIterationLedger.sigma j)

/-- The step result of cycle `j`, with the cycle loss κ. -/
private theorem RunData.result {B N0 : ℕ} (R : RunData B N0) (j : ℕ) :
    CorrectionAnalyticStep.StepResult SelectedInitialization.geometry h (CommonWindow.index h)
      SelectedInitialization.axial
      (fun l ↦ SelectedParticularStageControls.canonicalParameters
        (SelectedCycleParameters.swap B N0 l))
      SelectedSignedStageControls.parameters rankData (commonContext B)
      (SelectedCyclePreservation.state B N0 j) SelectedInitialization.tangentBlock
      SelectedInitialization.envelope SelectedCoreSupport.refinedCarrier
      (σ := SelectedIterationLedger.sigma j) (κ := ChartScales.kappa) :=
  CorrectionAnalyticStep.step _ _ _ _ _ _ _ _ _ _ _ _
    (SelectedCyclePreservation.staticData B) (R.invariant j)
        (SelectedIterationLedger.sigma_admissible j)
    ChartScales.kappa_small (R.step j)

/-- The debt after the temporal update of cycle `j` lies in the slow class
`1 + sigma j - 2κ`. -/
private theorem RunData.rank_class {B N0 : ℕ} (R : RunData B N0) (j : ℕ) :
    WeightedClasses.UnweightedClass SelectedInitialMean.slowStrip
      (1 + SelectedIterationLedger.sigma j - 2 * ChartScales.kappa)
      (CorrectionState.debt (commonContext B)
        (SelectedIntermediateDebtBounds.postTemporal (SelectedCyclePreservation.state B N0 j))) :=
  SelectedIntermediateDebtBounds.afterTemporal_debt_of_stepData
    (SelectedCyclePreservation.staticData B) (R.invariant j)
        (SelectedIterationLedger.sigma_admissible j)
    (R.particular j) (R.step j)

/-- The mean class of cycle `j` is the ledger mean exponent of stage `j + 1`. -/
theorem nativeMean_eq_ledger (j : ℕ) :
    1 + SelectedIterationLedger.sigma j - 2 * ChartScales.kappa =
      SelectedIterationLedger.meanNative ChartScales.kappa (j + 1) := by rfl

/-- The wave potential class of cycle `j` is the ledger exponent of stage `j + 1`. -/
theorem nativePotential_eq_ledger (j : ℕ) :
    1 / 2 + SelectedIterationLedger.sigma j - ChartScales.kappa =
      SelectedIterationLedger.waveNative ChartScales.kappa (j + 1) := by rfl

/-- The wave pressure class of cycle `j` is the ledger exponent of stage `j + 1`. -/
theorem nativePressure_eq_ledger (j : ℕ) :
    1 + SelectedIterationLedger.sigma j - ChartScales.kappa =
      SelectedIterationLedger.wavePressureNative ChartScales.kappa (j + 1) := by
  simp only [SelectedIterationLedger.wavePressureNative, ← nativePotential_eq_ledger]
  ring

variable {B N0 N : ℕ}

/-- The temporal mean input of cycle `j`, from the axial part of its signed stage. -/
noncomputable def temporalInput (R : RunData B N0)
    (M : SelectedMeanPhysicalData.InitialCycleInput B N0 N
      (fun _ ↦ SelectedCycleParameters.fixedParameters B N0))
    (hN : 4 ≤ N) (j : ℕ) : MeanInput h (CoordinateAlgebra.A h - 1 / 2) :=
  MeanInput.ofMoving standardRegion
      rfl ((SelectedMeanPhysicalData.initialCycleData M).temporalFamily j) hN
    SelectedMeanPhysicalData.initialGeometry.inner_pos
    ((SelectedMeanPhysicalData.initialCycleData M).temporal_moving j)
        (SelectedMeanPhysicalData.cycleTemporal_nativeJets M j (by omega)
        (R.result j).afterSignedAxial)

/-- The rank mean input of cycle `j`, from the class of the debt before the rank
correction. -/
noncomputable def rankInput (R : RunData B N0)
    (M : SelectedMeanPhysicalData.InitialCycleInput B N0 N
      (fun _ ↦ SelectedCycleParameters.fixedParameters B N0))
    (hN : 4 ≤ N) (j : ℕ) : MeanInput h (CoordinateAlgebra.A h - 1 / 2) :=
  MeanInput.ofMoving standardRegion
      rfl ((SelectedMeanPhysicalData.initialCycleData M).rankFamily j) hN
    SelectedMeanPhysicalData.initialGeometry.inner_pos
    ((SelectedMeanPhysicalData.initialCycleData M).rank_moving j)
        (SelectedMeanPhysicalData.cycleRank_nativeJets M j (by omega) (R.rank_class j))

/-- The angular mean input of cycle `j`, from its temporal and rank results. -/
noncomputable def angularInput (R : RunData B N0)
    (M : SelectedMeanPhysicalData.InitialCycleInput B N0 N
      (fun _ ↦ SelectedCycleParameters.fixedParameters B N0))
    (hN : 4 ≤ N) (j : ℕ) : MeanInput h (CoordinateAlgebra.A h) :=
  MeanInput.ofMoving standardRegion
      rfl ((SelectedMeanPhysicalData.initialCycleData M).angularIncrementFamily j) hN
    SelectedMeanPhysicalData.initialGeometry.inner_pos
    ((SelectedMeanPhysicalData.initialCycleData M).angularIncrement_moving j)
        (SelectedMeanPhysicalData.angularIncrement_nativeJets M j (by omega)
      (R.result j).temporal (R.result j).rank)

/-- The mean pressure input of cycle `j`. -/
noncomputable def pressureInput (R : RunData B N0)
    (M : SelectedMeanPhysicalData.InitialCycleInput B N0 N
      (fun _ ↦ SelectedCycleParameters.fixedParameters B N0))
    (hN : 4 ≤ N) (j : ℕ) : MeanInput h (2 * CoordinateAlgebra.A h) :=
  MeanInput.ofMoving standardRegion
      rfl ((SelectedMeanPhysicalData.initialCycleData M).pressureIncrementFamily j) hN
    SelectedMeanPhysicalData.initialGeometry.inner_pos
    ((SelectedMeanPhysicalData.initialCycleData M).pressureIncrement_moving
      (by rw [SelectedMeanPhysicalData.initialGeometry_gauge]; rfl) j)
    (SelectedMeanPhysicalData.pressureIncrement_nativeJets M j (by omega) (R.result j).pressure)

/-! ## The background loss -/

/-- Loss of the initialized background for a wave of exponent `waveAlpha` and shift
`waveShift`; it does not depend on the number of cycles. -/
noncomputable def backgroundLoss (waveAlpha waveShift : ℝ) : ℕ → ℝ :=
  MixedFiniteBackground.initialBackgroundLoss
    (InitializedPhysicalBackground.initialLoss h waveAlpha waveShift
      (1 - ChartScales.kappa) (9 / 10))
    (PhysicalStageBounds.potentialLoss h h 0) (PhysicalStageBounds.directLoss h 0)

end NavierStokes.SelectedStageEstimates
