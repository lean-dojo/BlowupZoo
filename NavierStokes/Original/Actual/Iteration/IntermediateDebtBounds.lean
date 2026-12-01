/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Particular.MeanGain
import NavierStokes.Original.Iteration.Correction.Analytic

/-!
# Debt of the intermediate states of one cycle

One correction cycle passes through the state after the signed waves and the
state after the temporal mean update before the rank correction. Both debts are
computed from the cycle state: the signed stage costs one loss κ on top of the
covariance class `1 + σ - κ`, and the temporal stage keeps the class
`1 + σ - 2κ` of its mean increment. `afterTemporal_debt_of_stepData` derives the
covariance and temporal increment bounds from the step data of the cycle and gives the
debt after the temporal update as the slow source of the rank repair.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Steps 2 and 3: the defects `(P, Jθ, Jz) ∈ S_H`, `H = C∗ − 2κs`,
  after the signed correction in (9.14) and again after the temporal update.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.SelectedIntermediateDebtBounds

open Set Function WeightedClasses MeanIncrementBounds CorrectionState CorrectionStep
open CorrectionInitialization VariableGaugeMean
open scoped ContDiff Topology BigOperators

/-- Velocity of the signed wave block of the cycle state. -/
noncomputable abbrev signedVelocity {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).signedVelocity x.coefficients
    (SelectedPrimary.commonContext B) x.state

/-- Pressure of the signed wave block of the cycle state. -/
noncomputable abbrev signedPressure {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).signedPressure x.coefficients
    (SelectedPrimary.commonContext B) x.state

/-- Gaussian part of the signed wave block of the cycle state. -/
noncomputable abbrev signedGaussian {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).signedGaussian x.coefficients
    (SelectedPrimary.commonContext B) x.state

/-- The state after the signed waves are added. -/
private noncomputable abbrev postSigned {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).afterSigned x.coefficients
    (SelectedPrimary.commonContext B) x.state

/-- The temporal mean increment applied after the signed waves. -/
private noncomputable abbrev temporalIncrement {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).temporalIncrement x.coefficients
    (SelectedPrimary.commonContext B) x.state

/-- The state after the temporal mean update, the input of the rank correction. -/
noncomputable abbrev postTemporal {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).afterTemporal x.coefficients
    (SelectedPrimary.commonContext B) x.state

section FromStepData

variable {B N0 : ℕ} {x : CycleState (Index B N0)} {σ : ℝ}
    {S : Index B N0 → ℕ → Set Point}
    (D : CorrectionAnalyticStep.StaticData SelectedInitialization.geometry SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h) SelectedInitialization.axial SelectedPrimary.rankData
      (SelectedPrimary.commonContext B) ChartScales.kappa)
    (H : CycleAnalyticInvariant SelectedInitialization.geometry (SelectedPrimary.commonContext B)
      SelectedInitialization.tangentBlock SelectedInitialization.envelope S σ x)
    (hσ : 1 / 5 ≤ σ) (particular : SelectedParticularMeanGain.Inputs x σ)
    (d : CorrectionAnalyticStep.StepData SelectedInitialization.geometry SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h) SelectedInitialization.axial
      (fun l ↦
        SelectedParticularStageControls.canonicalParameters (SelectedCycleParameters.swap B N0 l))
      SelectedSignedStageControls.parameters SelectedPrimary.rankData
      (SelectedPrimary.commonContext B)
      x SelectedInitialization.tangentBlock SelectedInitialization.envelope S D H hσ)

include D H hσ particular d

/-- The debt after the temporal update lies in the slow class `1 + σ - 2κ`, as one
three-component slow source for the rank repair. The covariance and temporal estimates come
from the step data and the debt after the particular stage from the particular inputs; the
signed stage then loses one κ against the covariance class `1 + σ - κ`, and the temporal
stage keeps the class of its mean increment. -/
theorem afterTemporal_debt_of_stepData :
    UnweightedClass SelectedInitialMean.slowStrip (1+σ-2*ChartScales.kappa)
      (debt (SelectedPrimary.commonContext B) (postTemporal x)) := by
  let p := SelectedCycleParameters.fixedParameters B N0
  let c := SelectedPrimary.commonContext B
  let W := d.waves
  let F := p.signedFamily x.coefficients c x.state SelectedInitialization.tangentBlock
    SelectedInitialization.envelope hσ d.primaryBand d.primary_band H.bands H.carrier W.carrier
    H.wave H.difference W.particular W.tangent W.curl d.envelope_nonneg d.envelope_le_one H.angular
  let a : SignedMeanGain.Assembly F := d.assembly
  have hlabels : a.labels = x.coefficients.labels := d.labels
  have hOld : (SelectedParticularMeanGain.postParticular x).oscillation =
      SignedMeanGain.oldField F a := by
    simpa only [SignedMeanGain.oldField, F, CycleParameters.signedFamily, hlabels] using
      p.beforeSignedBlock_represents x.coefficients c x.state H.representation
  have hWave : SignedMeanGain.tangentField F a + SignedMeanGain.curlField F a =
      signedVelocity x := by
    simpa only [SignedMeanGain.tangentField, SignedMeanGain.curlField, F,
      CycleParameters.signedFamily, hlabels] using
        (p.signedVelocity_split x.coefficients c x.state).symm
  have hCov : SignedMeanGain.TensorClass SelectedInitialMean.strip (1+σ-ChartScales.kappa)
      (SignedMeanGain.covarianceIncrement (SelectedParticularMeanGain.postParticular x).oscillation
        (signedVelocity x)) := by
    have hh := (SignedMeanGain.signed_tensor_bounds hσ ChartScales.kappa_small F a).1
    rwa [SignedMeanGain.incrementTensor, ← hOld, hWave] at hh
  have hX := (W.covariance_moving H.oscillationSmooth H.oscillationPeriodic).2
  have hStep := CorrectionAnalyticStep.step SelectedInitialization.geometry SelectedPrimary.h
    (CommonWindow.index SelectedPrimary.h) SelectedInitialization.axial
    (fun l ↦
      SelectedParticularStageControls.canonicalParameters (SelectedCycleParameters.swap B N0 l))
    SelectedSignedStageControls.parameters SelectedPrimary.rankData
    (SelectedPrimary.commonContext B)
    x SelectedInitialization.tangentBlock SelectedInitialization.envelope S D H hσ
    ChartScales.kappa_small d
  have first := SelectedParticularMeanGain.postParticular_gain H particular hσ
  have hTemporal := hStep.temporal
  let G := SelectedInitialization.geometry
  have hSigned := GaugeDebtIncrement.waveStage_debt_mem G.region G.patch.a_pos G.patch.a_lt_b
    G.left_pos G.right_pos G.epsilon G.slow G.epsilon_pos G.epsilon_le_one G.slow_ge_one
    G.gauge (SelectedPrimary.commonContext B) (SelectedParticularMeanGain.postParticular x)
    (signedVelocity x) (signedPressure x) (signedGaussian x)
    first.primitive.operators.regular first.primitive.base.smooth first.primitive.mean.regular
    (fun i j ↦ MeanStateRegularity.MovingField.regular (first.primitive.covariance i j))
    (fun i j ↦ MeanStateRegularity.MovingField.regular (hX i j))
    (SelectedInitialization.operatorBounds_commonContext B) hCov
    (show (1+σ-ChartScales.kappa)-ChartScales.kappa ≤ 1+(σ-ChartScales.kappa) by
      norm_num [ChartScales.kappa]; linarith) first.debt
  have hS : ∀ i : Fin 3, UnweightedClass SelectedInitialMean.slowStrip (1+σ-2*ChartScales.kappa)
      (fun n z ↦ debt (SelectedPrimary.commonContext B) (postSigned x) n z i) := by
    simp only [show (1+σ-ChartScales.kappa)-ChartScales.kappa = 1+σ-2*ChartScales.kappa by ring]
      at hSigned
    exact hSigned
  have HP : MeanStateRegularity.PrimitiveData G.region G.patch.a G.patch.b
      (SelectedPrimary.commonContext B) (postSigned x) :=
    first.primitive.waveStage G.gauge (signedVelocity x) (signedPressure x) (signedGaussian x) hX
  have HPg : MeanStateRegularity.PrimitiveData G.region G.gauge.radial.inner G.gauge.radial.outer
      (SelectedPrimary.commonContext B) (postSigned x) := by
    simpa only [G.inner_eq, G.outer_eq] using HP
  have hMoving := MeanStageRegularity.temporalIncrement_moving HPg G.inner_pos G.exponent_pos
    G.length_eq rfl SelectedPrimary.h (CommonWindow.index SelectedPrimary.h)
    SelectedInitialization.axial
  have hRegular : GaugeDebtIncrement.RegularTriple G.region G.patch.a G.patch.b
      (temporalIncrement x) := by
    have hr := hMoving.regular
    simp only [G.inner_eq, G.outer_eq] at hr ⊢
    exact hr
  have hm : MeanIncrementBounds.CumulativeBounds G.strip (postSigned x).mean := by
    rw [(SelectedCycleParameters.fixedParameters B N0).afterSigned_mean]
    exact H.cumulative.velocity
  have hT := GaugeDebtIncrement.temporalStage_debt_mem G.region G.patch.a_pos G.patch.a_lt_b
    G.left_pos G.right_pos G.epsilon G.slow G.epsilon_pos G.epsilon_le_one G.slow_ge_one
    G.gauge SelectedPrimary.h (CommonWindow.index SelectedPrimary.h) SelectedInitialization.axial
    (SelectedPrimary.commonContext B) (postSigned x) HP.operators.regular HP.base.smooth
    HP.mean.regular
    hRegular (fun i j ↦ MeanStateRegularity.MovingField.regular (HP.covariance i j))
    (SelectedInitialization.operatorBounds_commonContext B) (SelectedInitialization.base_bounds B)
        hm hTemporal
    (show 9/10 ≤ 1+σ-2*ChartScales.kappa by norm_num [ChartScales.kappa]; linarith)
    (show 2*ChartScales.kappa ≤ 9/10 by norm_num [ChartScales.kappa]) le_rfl hS
  exact RankStateBounds.debtClass_of_components SelectedInitialMean.slowStrip hT

end FromStepData

end NavierStokes.SelectedIntermediateDebtBounds
