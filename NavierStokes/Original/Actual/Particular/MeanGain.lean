/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Cycle.Parameters

/-!
# Mean data after the particular update

Step (i) of Proposition 9.6 adds the particular wave to the incoming cycle state; the signed
request of step (ii) is read from the mean of the resulting state. The particular wave alone
suffices to prepare that request: given the order `1/2 + σ` of the particular coefficients and
their supports in the selected slots, the covariance increment has order `1 + σ`
(Corollary 7.3 with the slot assembly of Section 6.3), and the mean update of Section 8 gives
the residual and defect bounds collected in `Result`. Nothing here depends on the signed family
or on a signed output estimate.

## Main results

* `covariance_class`: the covariance increment of the particular update has order `1 + σ`.
* `postParticular_gain`: the state `postParticular x` satisfies every field of `Result`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 1: mean covariance changes of exponent at least `B + 1/2 = C∗`,
  with `Eθ, Ez ∈ M_{C∗−κs}` and `(P, Jθ, Jz) ∈ S_{C∗−κs}`.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.SelectedParticularMeanGain

open Set Function Filter WeightedClasses MeanIncrementBounds CorrectionState CorrectionStep
open CorrectionInitialization VariableGaugeMean
open scoped ContDiff Topology BigOperators

/-- The particular harmonic blocks of the fixed cycle parameters at a cycle state. -/
noncomputable abbrev particularBlocks {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).particularBlock x.coefficients
    (SelectedPrimary.commonContext B) x.state

/-- The particular velocity of the fixed cycle parameters at a cycle state. -/
noncomputable abbrev particularVelocity {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).particularVelocity x.coefficients
    (SelectedPrimary.commonContext B) x.state

/-- The particular pressure of the fixed cycle parameters at a cycle state. -/
noncomputable abbrev particularPressure {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).particularPressure x.coefficients
    (SelectedPrimary.commonContext B) x.state

/-- The particular Gaussian error of the fixed cycle parameters at a cycle state. -/
noncomputable abbrev particularGaussian {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).particularGaussian x.coefficients
    (SelectedPrimary.commonContext B) x.state

/-- The state after adding the particular wave. -/
noncomputable abbrev postParticular {B N0 : ℕ} (x : CycleState (Index B N0)) :=
  (SelectedCycleParameters.fixedParameters B N0).afterParticular x.coefficients
    (SelectedPrimary.commonContext B) x.state

/-- The slot label of an initialized label. -/
noncomputable abbrev label {B N0 : ℕ} (_n : ℕ) (l : Index B N0) : SlotColoring.Label :=
  SelectedPrimaryCovariance.signedLabelOf l

/-- The estimates on the particular wave used before the signed wave is built: the order `1/2 + σ`
of its coefficients, smoothness, periodicity and support, and the supports of the incoming and
particular oscillations in the selected slots and physical window. -/
structure Inputs {B N0 : ℕ} (x : CycleState (Index B N0)) (σ : ℝ) : Prop where
  /-- The particular coefficients lie uniformly in the wave class of order `1/2 + σ`. -/
  amplitude : ∀ i j, LabelSumBounds.UniformWaveClass SelectedInitialMean.strip
    SelectedInitialization.envelope (1/2+σ)
    (fun l n z ↦ (particularBlocks x l).velocity n i j z)
  /-- The particular velocity is smooth in all variables including the angle. -/
  smooth : WaveStateRegularity.AngularSmooth SelectedInitialization.geometry.domain
    (particularVelocity x)
  /-- The particular velocity is periodic on the carrier. -/
  periodic : OscillationPeriodic SelectedPrimary.standardRegion.carrier (particularVelocity x)
  /-- The particular velocity is supported in the active annulus. -/
  supported : WaveStateRegularity.WaveSupport SelectedPrimary.standardRegion
    SelectedInitialization.patch.a SelectedInitialization.patch.b (particularVelocity x)
  /-- The incoming oscillations are supported in their selected slots. -/
  old_support : LabelSumBounds.SupportedOscillations SelectedPrimary.slots label
    SelectedPrimaryCovariance.physicalWindow SelectedPrimaryCovariance.absoluteAuxiliary
    SelectedInitialMean.strip.domain (fun l ↦ (x.coefficients.blocks l).oscillation)
  /-- The particular oscillations are supported in their selected slots. -/
  particular_support : LabelSumBounds.SupportedOscillations SelectedPrimary.slots label
    SelectedPrimaryCovariance.physicalWindow SelectedPrimaryCovariance.absoluteAuxiliary
    SelectedInitialMean.strip.domain (fun l ↦ (particularBlocks x l).oscillation)

/-- The data needed before the signed wave is built: the primitive data and gauge reconstruction
of the new state, and its residual and defect bounds. -/
structure Result {B N0 : ℕ} (x : CycleState (Index B N0)) (σ : ℝ) : Prop where
  /-- The state after the particular update has primitive data. -/
  primitive : MeanStateRegularity.PrimitiveData SelectedPrimary.standardRegion
    SelectedInitialization.patch.a SelectedInitialization.patch.b (SelectedPrimary.commonContext B)
    (postParticular x)
  /-- The state after the particular update is fixed by gauge reconstruction. -/
  reconstructed : reconstructState SelectedPrimary.commonGauge (SelectedPrimary.commonContext B)
    (postParticular x) = postParticular x
  /-- The angular mean residual has order `1 + σ - κ`. -/
  theta : MeanClass SelectedInitialMean.strip (1+σ-ChartScales.kappa)
    ((postParticular x).thetaResidual (SelectedPrimary.commonContext B))
  /-- The axial mean residual has order `1 + σ - κ`. -/
  axial : MeanClass SelectedInitialMean.strip (1+σ-ChartScales.kappa)
    ((postParticular x).axialResidual (SelectedPrimary.commonContext B))
  /-- The defect has order `σ - κ` on the slow strip. -/
  debt : DefectBounds SelectedInitialMean.slowStrip (σ-ChartScales.kappa)
    (SelectedPrimary.commonContext B) (postParticular x)

section Gain

variable {B N0 : ℕ} {x : CycleState (Index B N0)} {σ : ℝ}
    {S : Index B N0 → ℕ → Set Point}
    (H : CycleAnalyticInvariant SelectedInitialization.geometry (SelectedPrimary.commonContext B)
      SelectedInitialization.tangentBlock SelectedInitialization.envelope S σ x)
    (d : Inputs x σ)

include H d

/-- The covariance increment of the particular update has order `1 + σ`, with constants from the
fixed slot assembly. -/
private theorem covariance_class (hσ : 1 / 5 ≤ σ) :
    SignedMeanGain.TensorClass SelectedInitialMean.strip (1+σ)
      (SignedMeanGain.covarianceIncrement x.state.oscillation (particularVelocity x)) := by
  have hinj n : Set.InjOn (label (B := B) (N0 := N0) n)
      (x.coefficients.labels n : Set (Index B N0)) :=
    SelectedPrimaryCovariance.signedLabelOf_injective.injOn
  have hlevel n (l : Index B N0) (_hl : l ∈ x.coefficients.labels n) : 1 ≤ (label n l).1 :=
    l.1.val.property.1
  have hrep : x.state.oscillation = LabelSumBounds.fieldSum x.coefficients.labels
      (fun l ↦ (x.coefficients.blocks l).oscillation) := by
    funext n z i
    exact H.representation.velocity n z i
  have hcov := assembledCovarianceIncrement_mem (show (1:ℝ)/2 ≤ 1/2+σ by linarith)
    x.coefficients.labels label hinj hlevel SelectedPrimaryCovariance.physicalWindow
    SelectedPrimaryCovariance.physicalWindow_continuousOn
    SelectedPrimaryCovariance.absoluteAuxiliary
    x.coefficients.blocks (particularBlocks x) x.coefficients.residualBand H.bands.velocityPressure
    ((SelectedCycleParameters.fixedParameters B N0).particularBlock_band x.coefficients
      (SelectedPrimary.commonContext B) x.state) (fun _ ↦ ⟨rfl,rfl,rfl⟩)
    (fun i j _ ↦ H.wave i j) (fun i j _ ↦ d.amplitude i j) H.zeroVelocity
    ((SelectedCycleParameters.fixedParameters B N0).particularBlock_zero x.coefficients
      (SelectedPrimary.commonContext B) x.state)
    (fun l n z _ ↦ SelectedInitialization.envelope_nonneg l n z)
    (fun l n z _ ↦ SelectedInitialization.envelope_le_one l n z)
    H.angular d.old_support d.particular_support x.state hrep
  rwa [show (1:ℝ)/2+(1/2+σ) = 1+σ by ring] at hcov

/-- Every field of `Result` holds, without any signed-wave estimate. -/
theorem postParticular_gain (hσ : 1 / 5 ≤ σ) : Result x σ := by
  have hCov := covariance_class H d hσ
  have hMove := covarianceIncrement_moving SelectedPrimary.standardRegion H.oscillationSmooth
    d.smooth d.supported H.oscillationPeriodic d.periodic
  have hPr := H.primitives.waveStage SelectedPrimary.commonGauge (particularVelocity x)
    (particularPressure x) (particularGaussian x) hMove
  have hRec : reconstructState SelectedPrimary.commonGauge (SelectedPrimary.commonContext B)
      (postParticular x) = postParticular x :=
    GaugeMomentBalances.reconstructState_idempotent _ _ _
  have hFixed : (reconstructState SelectedPrimary.commonGauge (SelectedPrimary.commonContext B)
      x.state).pressure = x.state.pressure :=
    congrArg (fun u : State Point ↦ u.pressure) H.reconstructed
  obtain ⟨hθ, hz⟩ := H.raw_mean_bounds
  obtain ⟨_, _, htheta, haxial, hdebt, _⟩ := waveStage_mean_gain SelectedInitialization.geometry
    (SelectedPrimary.commonContext B) x.state (particularVelocity x) (particularPressure x)
    (particularGaussian x) hσ (SelectedInitialization.operatorBounds_commonContext B).kappa_nonneg
    ChartScales.kappa_small H.primitives (SelectedInitialization.operatorBounds_commonContext B)
    (SelectedInitialization.base_bounds B) H.cumulative hFixed hθ hz H.debt hMove hCov
  exact ⟨hPr, hRec, htheta, haxial, hdebt⟩

end Gain

end NavierStokes.SelectedParticularMeanGain
