/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Initial.Mean.Equation
import NavierStokes.Original.Actual.Primary.Dynamics
import NavierStokes.Original.Actual.Initial.Excluded
import NavierStokes.Original.Actual.Initial.Coherence
import NavierStokes.Original.Actual.Initial.Mean.Basic
import NavierStokes.Original.Iteration.Cycle.Rank.RadialResidual
import NavierStokes.Original.Iteration.Correction.Initialization
import NavierStokes.Original.Actual.Base.Residual
import NavierStokes.Original.Actual.Primary.Bounds

/-!
# The initialized correction state

The state `u_0` of Proposition 9.5 is built with its harmonic data and satisfies the cycle invariant
`CorrectionStep.CycleAnalyticInvariant` that starts the correction cycle of Section 9. The primary
family is the one fixed in `CorrectionInitialization.SelectedPrimary`. Each label carries its
exactly divergence-free pulse of Section 7.4, its pressure and its Gaussian error. The seed is the
band sum of these pieces over the fixed base error. The temporal update (8.20) and the rank
correction (8.25) are applied with the axial vector `(0, 1)`, and the state retains the pressure
alias, the cutoff remainder left by the compact primitive of the pressure source. The harmonic
blocks represent the primary velocity, its tangent part, the curl difference and the Gaussian error
as conjugate pairs of angular mode `±1`. Phase, angular bookkeeping, base error and strips are
shared with `SelectedInitialMean`.

## Main definitions

* `initialState`: the initialized state `u_0`, the rank state with its pressure alias.
* `initialCycleState`: `u_0` with its harmonic coefficients and its axisymmetric alias.
* `primaryBlock`, `tangentBlock`, `gaussianBlock`: the harmonic blocks of one label.

## Main results

* `initial_invariant`: the cycle invariant holds for every label carrier supporting the inputs.
  Its proof bounds the primary block uniformly with velocity order `1/2`, and the linear good
  block and the residual block of `u_0` uniformly with order `7/10`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.5: after the temporal update (8.20) and the correction (8.25), the fields form a
  state at stage 0 in the sense of Definition 9.4.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

open NavierStokes.SelectedInitialMean
  (phase angularMode angularMode_ne_zero cutoff_smooth baseError strip slowStrip)

namespace NavierStokes.SelectedInitialization

open Set Function Filter WeightedClasses CorrectionState CorrectionInitialization
open HarmonicCalculus HarmonicMeanInteraction HarmonicResidual HarmonicWaveInteraction
open UniformHarmonicInteraction
open scoped ContDiff Topology

/-- Labels of the initialized family: a primary label together with one of its two sign choices. -/
abbrev Index (B N0 : ℕ) := SelectedPrimary.Label B N0 × Fin 2

variable {B N0 : ℕ}

/-- The primary piece of Proposition 7.2 attached to a label, on the standard region. -/
noncomputable def primaryPiece (l : Index B N0) : PrimaryPiece (Point × ℝ) :=
  SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1

/-- The harmonic block of the corrected primary velocity and pressure. -/
noncomputable def primaryBlock (l : Index B N0) : HarmonicBlock Point :=
  (primaryPiece l).harmonicBlock (phase l) (angularMode l)

/-- The harmonic block of the tangent part of the primary velocity. -/
noncomputable def tangentBlock (l : Index B N0) : HarmonicBlock Point :=
  (primaryPiece l).tangentBlock (phase l) (angularMode l)

/-- The harmonic block of the retained Gaussian error. -/
noncomputable def gaussianBlock (l : Index B N0) : HarmonicBlock Point :=
  (primaryPiece l).excludedBlock (phase l) (angularMode l)

/-- The exact pressure coefficient is independent of the angular variable. -/
private theorem exact_pressure_angle (l : Index B N0) :
    ErrorHarmonics.AngleIndependent (primaryPiece l).exactCoefficients.pressure :=
  fun n x theta ↦ CopyAngularInvariance.invariant_eq_zeroSlice
    ((SelectedPrimary.chartCoefficients_angular l.2 l.1).corrected_pressure
      (BaseContextAssembly.nativeStrip SelectedPrimary.nominal SelectedPrimary.standardRegion)
        (SelectedPrimary.commonContext B) n) x theta

/-- The primary block represents both the corrected velocity and its pressure. -/
theorem primaryBlock_represents (l : Index B N0) :
    (primaryBlock l).oscillation = (primaryPiece l).velocity ∧
      (primaryBlock l).oscillatoryPressure = (primaryPiece l).pressure :=
  (primaryPiece l).harmonicBlock_represents (phase l) (angularMode l)
    (SelectedInitialMean.exact_amplitude_angle l) (exact_pressure_angle l)
    (SelectedInitialMean.phase_split l)

/-- The tangent block represents the tangent primary velocity. -/
theorem tangentBlock_represents (l : Index B N0) :
    (tangentBlock l).oscillation = (primaryPiece l).tangentVelocity := by
  funext n x i
  exact PrimaryHarmonics.block_velocity_represents
    ((primaryPiece l).coefficients.withCutoff (primaryPiece l).cutoff)
    (phase l) (angularMode l) (SelectedInitialMean.tangent_amplitude_angle l)
    (SelectedInitialMean.phase_split l) n x i

/-- The Gaussian block represents the retained Gaussian error of the piece. -/
theorem gaussianBlock_represents (l : Index B N0) :
    (gaussianBlock l).oscillation = (primaryPiece l).excluded :=
  (primaryPiece l).excludedBlock_represents (phase l) (angularMode l)
    (cutoff_smooth l) (SelectedInitialMean.cutoff_angle l) (SelectedInitialMean.amplitude_angle l)
    (SelectedInitialMean.phase_split l)

/-- The primary block contains only harmonics `|j| ≤ 1`. -/
private theorem primaryBlock_band (l : Index B N0) : (primaryBlock l).BandLimited 1 :=
  PrimaryHarmonics.block_band _ _ _

/-- The Gaussian block contains only harmonics `|j| ≤ 1`. -/
private theorem gaussianBlock_band (l : Index B N0) : (gaussianBlock l).BandLimited 1 :=
  ErrorHarmonics.gaussianBlock_band _ _ _ _ 1 _ _ _

/-- The cycle coefficients of the initialized state: the active labels, their primary blocks, their
Gaussian coefficients, no alias coefficients and residual band `2`. -/
noncomputable def coefficients (B N0 : ℕ) : CorrectionStep.CycleCoefficients (Index B N0) where
  labels := SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0
  blocks := primaryBlock
  gaussian l := (gaussianBlock l).velocity
  aliasCoefficients _ := 0
  residualBand := 2

/-- The cycle coefficients satisfy their band limits. -/
private theorem coefficients_band (B N0 : ℕ) :
    CorrectionStep.CoefficientBands (coefficients B N0) := by
  constructor
  · intro l
    exact ⟨fun n i ↦ ((primaryBlock_band l).1 n i).mono (by norm_num [coefficients]),
      fun n ↦ ((primaryBlock_band l).2 n).mono (by norm_num [coefficients])⟩
  · exact fun l n i ↦ ((gaussianBlock_band l).1 n i).mono (by norm_num [coefficients])
  · intro l n i j hj
    simp [coefficients] at hj

/-- The seed state: the band sum of the primary pieces over the base error, with zero mean. -/
noncomputable def sourceState (B N0 : ℕ) : State Point :=
  bandSeed (coefficients B N0).labels primaryPiece (baseError B)

/-- The seed state after reconstruction in the common gauge. -/
noncomputable def primaryState (B N0 : ℕ) : State Point :=
  VariableGaugeMean.reconstructState SelectedPrimary.commonGauge (SelectedPrimary.commonContext B)
    (sourceState B N0)

/-- The axial vector `(0, 1)` used by the temporal and rank stages. -/
noncomputable def axial : Plane × Plane := ((0, 1), 0)

/-- The state after the temporal mean update (8.20). -/
noncomputable def temporalState (B N0 : ℕ) : State Point :=
  VariableGaugeMean.temporalStageState SelectedPrimary.commonGauge SelectedPrimary.h
    (CommonWindow.index SelectedPrimary.h) axial (SelectedPrimary.commonContext B)
      (primaryState B N0)

/-- The state after the five-equation rank correction (8.25). -/
noncomputable def rankState (B N0 : ℕ) : State Point :=
  VariableGaugeMean.rankStageState SelectedPrimary.commonGauge SelectedPrimary.rankData axial
    (SelectedPrimary.commonContext B) (temporalState B N0)

/-- The initialized state `u_0` of Proposition 9.5: the rank state with its pressure alias
retained. -/
noncomputable def initialState (B N0 : ℕ) : State Point :=
  GaugeInitialization.retainPressureAlias SelectedPrimary.commonGauge
    (SelectedPrimary.commonContext B)
    (rankState B N0)

/-- The axisymmetric alias of the initialized state: the temporal alias of the primary state plus
the pressure alias of the rank state, on the slice `θ = 0`. -/
noncomputable def initialAlias (B N0 : ℕ) : CorrectionStep.AxisymmetricAlias :=
  fun n x i ↦ VariableGaugeMean.temporalAliasState SelectedPrimary.commonGauge SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h) (SelectedPrimary.commonContext B) (primaryState B N0) n
        (x,0) i +
    VariableGaugeMean.pressureAliasState SelectedPrimary.commonGauge
      (SelectedPrimary.commonContext B)
      (rankState B N0) n (x,0) i

/-- The initialized cycle state: the state `u_0` together with its harmonic coefficients and its
axisymmetric alias. -/
noncomputable def initialCycleState (B N0 : ℕ) : CorrectionStep.CycleState (Index B N0) where
  state := initialState B N0
  coefficients := coefficients B N0
  axisymmetricAlias := initialAlias B N0

/-- The state of the initialized cycle state is `u_0`. -/
@[simp] private theorem initialCycleState_state (B N0 : ℕ) :
    (initialCycleState B N0).state = initialState B N0 := rfl

/-- The excluded errors of `u_0` are the base error, the band sum of the Gaussian errors, and the
axisymmetric alias. -/
theorem initialState_error_components (B N0 : ℕ) :
    (initialState B N0).errors.base = baseError B ∧
    (initialState B N0).errors.gaussian =
      LabelSumBounds.fieldSum (coefficients B N0).labels (fun l ↦ (primaryPiece l).excluded) ∧
    (initialState B N0).errors.aliasError = fun n x i ↦ initialAlias B N0 n x.1 i := by
  have he := GaugeInitialization.initializedBands_error_components SelectedPrimary.commonGauge
    SelectedPrimary.rankData SelectedPrimary.h (CommonWindow.index SelectedPrimary.h) axial
    (SelectedPrimary.commonContext B) (coefficients B N0).labels primaryPiece (baseError B)
  refine ⟨he.1, he.2.1, ?_⟩
  have he := he.2.2
  simp only [initialAlias, VariableGaugeMean.temporalAliasState,
    VariableGaugeMean.pressureAliasState] at he ⊢
  exact he

/-- The mean updates do not change the oscillation: `u_0` has the oscillation of the seed. -/
theorem initialState_oscillation (B N0 : ℕ) :
    (initialState B N0).oscillation = (sourceState B N0).oscillation :=
  GaugeInitialization.initializedBands_oscillation SelectedPrimary.commonGauge
    SelectedPrimary.rankData
    SelectedPrimary.h (CommonWindow.index SelectedPrimary.h) axial (SelectedPrimary.commonContext B)
    (coefficients B N0).labels primaryPiece (baseError B)

/-- The oscillatory pressure of `u_0` is the band sum of the primary pressures. -/
private theorem initialState_oscillatoryPressure (B N0 n : ℕ) :
    (initialState B N0).oscillatoryPressure n =
      fun x ↦ ∑ l ∈ (coefficients B N0).labels n, (primaryPiece l).pressure n x := by
  funext x
  simp [initialState, rankState, temporalState, primaryState, sourceState, bandSeed,
    GaugeInitialization.retainPressureAlias, VariableGaugeMean.rankStageState,
    VariableGaugeMean.temporalStageState, VariableGaugeMean.reconstructState, State.addIncrement]

/-- The harmonic coefficients represent the oscillation, pressure and errors of `u_0`. -/
theorem initialCycleState_represents (B N0 : ℕ) :
    CorrectionStep.CycleRepresentation (initialCycleState B N0).coefficients
      (initialCycleState B N0).state (initialCycleState B N0).axisymmetricAlias := by
  have gaussian_coefficientField (l : Index B N0) :
      CorrectionStep.coefficientField (primaryBlock l) (gaussianBlock l).velocity =
        (primaryPiece l).excluded := by
    rw [← gaussianBlock_represents]
    rfl
  constructor
  · intro n x i
    change (initialState B N0).oscillation n x i = _
    rw [initialState_oscillation]
    change (∑ l ∈ (coefficients B N0).labels n, (primaryPiece l).velocity n x i) = _
    exact Finset.sum_congr rfl fun l _ ↦
      congrArg (fun f : Oscillation Point ↦ f n x i) (primaryBlock_represents l).1.symm
  · intro n x
    change (initialState B N0).oscillatoryPressure n x = _
    rw [initialState_oscillatoryPressure]
    exact Finset.sum_congr rfl fun l _ ↦ congrArg (fun f ↦ f n x)
      (primaryBlock_represents l).2.symm
  · intro n x i
    change (initialState B N0).errors.gaussian n x i = _
    rw [(initialState_error_components B N0).2.1]
    change (∑ l ∈ (coefficients B N0).labels n, (primaryPiece l).excluded n x i) = _
    exact Finset.sum_congr rfl fun l _ ↦
      congrArg (fun f : Oscillation Point ↦ f n x i) (gaussian_coefficientField l).symm
  · intro n x i
    change (initialState B N0).errors.aliasError n x i = _
    rw [(initialState_error_components B N0).2.2]
    simp [initialCycleState, coefficients, CorrectionStep.coefficientField, HarmonicFields.field]

/-- The primary block has no zero harmonic. -/
private theorem primaryBlock_zeroMode (l : Index B N0) : ZeroMode (primaryBlock l) :=
  (SignedWaveUpdate.coefficientBlock_zero_coefficient
    (primaryPiece l).coefficients.frequency (phase l) (angularMode l)
    (fun n x ↦ (primaryPiece l).exactCoefficients.amplitude n (x,0))
    (fun n x ↦ (primaryPiece l).exactCoefficients.pressure n (x,0))).1

/-- The covariance of `u_0` is the covariance of the seed. -/
private theorem initialState_covariance (B N0 : ℕ) :
    (initialState B N0).covariance = (sourceState B N0).covariance := by
  unfold State.covariance
  rw [initialState_oscillation]

/-- The nonconstant residual coefficients of `u_0` supplied to the first particular solve. The
axisymmetric alias is removed by the angular nonconstant projection. -/
noncomputable def initialResidualBlock (l : Index B N0) : HarmonicBlock Point :=
  residualBlock (SelectedPrimary.commonContext B) (initialState B N0)
    (primaryBlock l) (gaussianBlock l).velocity 0

/-- The initial residual block contains only harmonics `|j| ≤ 2`. -/
private theorem initialResidualBlock_band (l : Index B N0) :
    (initialResidualBlock l).BandLimited 2 := by
  have hG : ∀ n i, HarmonicFields.BandLimited ((gaussianBlock l).velocity n i) 1 :=
    (gaussianBlock_band l).1
  have hA : ∀ n i, HarmonicFields.BandLimited
      ((0 : BlockCoefficients Point) n i) 1 :=
    fun _ _ ↦ band_zero 1
  exact residualBlock_band (SelectedPrimary.commonContext B) (initialState B N0)
    (primaryBlock l) (gaussianBlock l).velocity 0 (primaryBlock_band l) hG hA

/-- For a mean-zero state, the nonlinear residual coefficient is the linear coefficient plus the
solenoidal self-transport, and it inherits the uniform order of the linear part. The constants are
chosen before the spatial label. -/
private theorem zeroMean_residual_uniform
    {D : Type} {ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s : StripData D} {P : ι → ℕ → D → ℝ} {κ α γ : ℝ}
    (c : Context D) (ho : MeanIncrementBounds.OperatorBounds s c.operators κ)
    (hR : ∀ x ∈ s.domain, 0 < c.operators.radius x)
    (u : State D) (hm : u.mean = ⟨0, 0, 0⟩)
    (b : ι → HarmonicBlock D) (G A : ι → BlockCoefficients D)
    (hb : UniformVelocity s P α b)
    (hzero : ∀ l, ZeroMode (b l)) {M : ℕ}
    (hband : ∀ l, (b l).BandLimited M)
    (hphase : ∀ l n, ContDiffOn ℝ ∞ ((b l).phase n) s.domain)
    (hk : ∀ l n, (b l).frequency n ≠ 0)
    (hdiv : ∀ l, ModeSolenoidal s c (b l))
    (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x)
    (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1)
    (hA : ∀ l n i j, j ≠ 0 → A l n i j = 0)
    (hlinear : UniformVelocity s P γ (fun l ↦ linearGoodBlock c (b l) (b l) (G l)))
    (hγ : γ ≤ α + α - κ) :
    UniformVelocity s P γ (fun l ↦ residualBlock c u (b l) (G l) (A l)) := by
  intro i j hj
  have ht (m : ℤ) := (transport_uniform c ho hR hb hb hzero hzero hband
    hphase hk hdiv hP0 hP1 m i).mono_exponent hγ
  have hr := LabelSumBounds.uniform_realCoefficients
    (fun l n ↦ transport (contextFrame c n)
      ((b l).frequency n) ((b l).phase n) ((b l).angularFrequency n)
      (blockAmplitude (b l) n) (blockAmplitude (b l) n) i) ht j
  apply ((hlinear i j hj).add hr).congr
  intro l n x _
  have hmean : stateMean u n = 0 := by
    funext y k
    fin_cases k <;> simp [stateMean, hm]
  change nonconstant
    (realCoefficients (linearCoefficients c (b l) (b l) n i - G l n i)) j x +
      realCoefficients
        (transport (contextFrame c n)
          ((b l).frequency n) ((b l).phase n) ((b l).angularFrequency n)
          (blockAmplitude (b l) n) (blockAmplitude (b l) n) i) j x =
    nonconstant
      ((ofBlock (b l) (G l) (A l) n).residualCoefficients
        (contextFrame c n) (contextBase c n)
        (stateMean u n) i) j x
  rw [nonconstant_apply_of_ne _ hj, nonconstant_apply_of_ne _ hj, hmean,
    LabelData.residualCoefficients]
  simp only [add_zero]
  let L := linearCoefficients c (b l) (b l) n i
  let T := transport (contextFrame c n)
    ((b l).frequency n) ((b l).phase n) ((b l).angularFrequency n)
    (blockAmplitude (b l) n) (blockAmplitude (b l) n) i
  change realCoefficients (L - G l n i) j x +
    realCoefficients T j x =
      realCoefficients (L + T - G l n i - A l n i) j x
  simp only [realCoefficients_apply, coeff_add, coeff_sub,
    hA l n i j hj, hA l n i (-j) (neg_ne_zero.mpr hj),
    Pi.zero_apply, map_sub, map_add, sub_zero]
  ring

/-- The mean envelope of a label, taken from the primary bounds. -/
noncomputable def envelope {B N0 : ℕ} (l : Index B N0) : ℕ → Point → ℝ :=
  SelectedPrimaryBounds.meanEnvelope (l.2,l.1)

/-- The envelope is nonnegative. -/
theorem envelope_nonneg {B N0 : ℕ} (l : Index B N0) (n : ℕ) (x : Point) :
    0 ≤ envelope l n x := SelectedPrimaryBounds.fullEnvelope_nonneg _ _ _

/-- The envelope is at most one. -/
theorem envelope_le_one {B N0 : ℕ} (l : Index B N0) (n : ℕ) (x : Point) :
    envelope l n x ≤ 1 := SelectedPrimaryBounds.fullEnvelope_le_one _ _ _

/-- The operator bounds of the common context on the strip, with loss `κ`. -/
theorem operatorBounds_commonContext (B : ℕ) :
    MeanIncrementBounds.OperatorBounds strip (SelectedPrimary.commonContext B).operators
      ChartScales.kappa :=
  CommonBaseContext.context_operator_bounds SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper B SelectedPrimary.standardRegion
      (CommonWindow.index_le_native SelectedPrimary.h)

/-- The base bounds of the common context on the strip. -/
theorem base_bounds (B : ℕ) :
    MeanIncrementBounds.BaseBounds strip (SelectedPrimary.commonContext B).base :=
  CommonBaseContext.context_base_bounds SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper B SelectedPrimary.standardRegion (CommonWindow.index SelectedPrimary.h)

/-- The radius is positive on the strip. -/
theorem radius_pos (B : ℕ) (x : Point) (hx : x ∈ strip.domain) :
    0 < (SelectedPrimary.commonContext B).operators.radius x :=
  BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal SelectedPrimary.standardRegion hx

/-- The time coordinate is positive on the strip. -/
theorem strip_time (x : Point) (hx : x ∈ strip.domain) : 0 < x.2.1.1 :=
  BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal SelectedPrimary.standardRegion hx

/-- The primary pressure coefficients lie uniformly in the wave class of order `1`. The exact curl
construction keeps the pressure of the tangent block. -/
private theorem pressure_coefficients_uniform (B N0 : ℕ) (j : ℤ) :
    LabelSumBounds.UniformWaveClass strip envelope 1
      (fun l : Index B N0 ↦ fun n x ↦ (primaryBlock l).pressure n j x) :=
  (SelectedPrimaryBounds.tangent_block_uniform.2 j).reindex Prod.swap

/-- The harmonic block of the linear good residual of the primary pieces. -/
noncomputable def goodBlock (l : Index B N0) : HarmonicBlock Point :=
  SignedWaveUpdate.coefficientBlock (primaryPiece l).coefficients.frequency
    (phase l) (angularMode l) (fun n x ↦ (primaryPiece l).linearGood n (x,0)) 0

/-- The radial direction of the common context is smooth on the lifted strip. -/
theorem radialDirection_smooth (B n : ℕ) :
    ContDiffOn ℝ ∞ (CorrectionStep.radialDirection (SelectedPrimary.commonContext B) n)
      (liftDomain strip.domain) := by
  have hr := ((slowGeometry (SelectedPrimary.commonContext B)
    (operatorBounds_commonContext B) (radius_pos B)).radial_class.smooth n)
  exact (hr.comp contDiffOn_fst (fun _ ↦ And.left)).prodMk contDiffOn_const

/-- The axial direction of the common context is smooth on the lifted strip. -/
theorem axialDirection_smooth (B n : ℕ) :
    ContDiffOn ℝ ∞ (CorrectionStep.axialDirection (SelectedPrimary.commonContext B) n)
      (liftDomain strip.domain) :=
  LiftedMeanResidual.axialDirection_smooth _ n _

/-- The mean patch of the signed request: the active annulus with the reserved rank radii inside
it. -/
noncomputable def patch : SignedStressPrimitive.Patch where
  a := PrimaryTargetBounds.leftRadius SelectedPrimary.nominal
  b := PrimaryTargetBounds.rightRadius SelectedPrimary.nominal
  left := SelectedPrimary.rankInner
  right := SelectedPrimary.rankOuter
  a_pos := PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal
  a_lt_left := SelectedPrimary.active_left_before_rank
  left_lt_right := SelectedPrimary.rank_radii_ordered
  right_lt_b := SelectedPrimary.rank_before_active_right

/-- The common geometry of all stages: one moving strip, one index, one pressure gauge, edge weights
`(e/4, 1)` and the axial and temporal vectors. -/
noncomputable def geometry : SignedMeanGain.Geometry where
  coord := 2 * SelectedPrimary.h
  region := SelectedPrimary.standardRegion
  patch := patch
  leftWeight := AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4
  rightWeight := 1
  left_pos := div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)
  right_pos := zero_lt_one
  epsilon := ChartScales.epsilon SelectedPrimary.h
  slow := BaseContextAssembly.slowScale
  epsilon_pos := ChartScales.epsilon_pos SelectedPrimary.h
  epsilon_le_one :=
    ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le
  slow_ge_one := BaseContextAssembly.one_le_slowScale
  gauge := SelectedPrimary.commonGauge
  inner_eq := rfl
  outer_eq := rfl
  exponent_pos :=
    ChartScales.radialExponent_pos SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le
  length_eq := fun _ ↦ rfl
  fast := CommonBaseContext.fastCoefficient SelectedPrimary.h (CommonWindow.index SelectedPrimary.h)
  axial := (0, 1)
  time := (1, 0)
  temporal := TorusInverse.vector .temporal

/-- The geometry uses the operators of the common context. -/
theorem geometry_operators (B : ℕ) :
    geometry.operators = (SelectedPrimary.commonContext B).operators := rfl

/-- On the overlap of bands `n` and `m`, the two band charts of `u_0` agree. -/
theorem initial_on_overlap (B N0 n m k : ℕ)
    (hi : CommonWindow.index SelectedPrimary.h n + k = CommonWindow.index SelectedPrimary.h m) :
    PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (GaugeStateCoherence.bandChartEquiv SelectedPrimary.h n m k)
      (GaugeStateCoherence.bandVelocityScale SelectedPrimary.h n m)
      (GaugeStateCoherence.bandScale n m) (initialState B N0) (initialState B N0) n m :=
  SelectedInitialCoherence.initialized_on_overlap B N0 n m k hi

/-- The phase of a primary piece is smooth on the lifted strip. -/
private theorem phase_smooth_full {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((primaryPiece l).coefficients.phase n) (liftDomain strip.domain) :=
  (SelectedPrimaryCoherence.piece_phase_smooth SelectedPrimary.standardRegion l.2 l.1 n).mono
    (fun _ hx ↦ hx.1)

/-- The slice phase is smooth on the strip. -/
theorem phase_smooth {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ (phase l n) strip.domain :=
  (phase_smooth_full l n).comp (inclusion (D := Point)).contDiff.contDiffOn
    (fun _ hx ↦ ⟨hx, trivial⟩)

/-- The absolute chart of band `n` maps the positive chart to the positive absolute chart. -/
private theorem absoluteChart_mapsTo (n : ℕ) : MapsTo (SelectedPrimaryCoherence.absoluteChart n)
    SelectedPrimaryCoherence.positiveChart SelectedPrimaryCoherence.positiveAbsolute :=
  fun _ hx ↦ mul_pos (ChartScales.Q_pos n) hx

/-- The exact amplitude of a primary piece is smooth on the lifted strip. -/
private theorem exact_amplitude_smooth_full {B N0 : ℕ} (l : Index B N0) (n : ℕ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x ↦ (primaryPiece l).exactCoefficients.amplitude n x i)
      (liftDomain strip.domain) := by
  have hm : MapsTo (SelectedPrimaryCoherence.absoluteChart n)
      (liftDomain strip.domain) SelectedPrimaryCoherence.positiveRadialAbsolute := by
    intro x hx
    exact ⟨mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos n))
        (BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal
          SelectedPrimary.standardRegion hx.1),
      mul_pos (ChartScales.Q_pos n) (strip_time x.1 hx.1)⟩
  have he : (primaryPiece l).exactCoefficients.amplitude n =
      fun x ↦ ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h •
        SelectedPrimaryCoherence.absoluteExactAmplitude l.2 l.1
          (SelectedPrimaryCoherence.absoluteChart n x) :=
    funext (SelectedPrimaryCoherence.exactAmplitude_representation
      SelectedPrimary.standardRegion l.2 l.1 n)
  rw [he]
  exact contDiffOn_pi.mp (((SelectedPrimaryCoherence.absoluteExactAmplitude_smooth l.2 l.1).comp
    (SelectedPrimaryCoherence.absoluteChart n).contDiff.contDiffOn hm).const_smul _) i

/-- Each harmonic of the primary block is divergence free; this follows from the exact curl of
Section 7.4. -/
private theorem primary_modeSolenoidal {B N0 : ℕ} (l : Index B N0) :
    ModeSolenoidal strip (SelectedPrimary.commonContext B) (primaryBlock l) := by
  have primary_coefficients_smooth {B N0 : ℕ} (l : Index B N0) (n : ℕ) (i : Fin 3) :
      SmoothCoefficients strip.domain ((primaryBlock l).velocity n i) := by
    apply LocalSignedRequest.smooth_conjugatePair
    exact (exact_amplitude_smooth_full l n i).comp
      (inclusion (D := Point)).contDiff.contDiffOn (fun _ hx ↦ ⟨hx, trivial⟩)
  apply modeSolenoidal_of_full (SelectedPrimary.commonContext B) (primaryBlock l)
    (phase_smooth l) (angularMode_ne_zero l) (primary_coefficients_smooth l)
  intro n x hx
  rw [(primaryBlock_represents l).1]
  have hd := SelectedPrimaryCoherence.piece_full_divergence SelectedPrimary.standardRegion l.2 l.1 n
    (SelectedPrimaryCoherence.piece_domain_positive SelectedPrimary.standardRegion hx)
  have hax : (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).axialField
      (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).strip n =
      liftDirection (contextFrame (SelectedPrimary.commonContext B) n).axial :=
    PrimaryResidualClass.directions_axial strip (SelectedPrimary.commonContext B) rfl n
  rw [PrimaryResidualClass.directions_radial, hax] at hd
  exact hd

/-- The primary pressure has no zero harmonic. -/
theorem primary_pressure_zero {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
    (primaryBlock l).pressure n 0 = 0 :=
  (SignedWaveUpdate.coefficientBlock_zero_coefficient
    (primaryPiece l).coefficients.frequency (phase l) (angularMode l)
    (fun n x ↦ (primaryPiece l).exactCoefficients.amplitude n (x,0))
    (fun n x ↦ (primaryPiece l).exactCoefficients.pressure n (x,0))).2 n

/-- The primary and tangent blocks share frequency, phase and angular mode. -/
theorem primary_tangent_carrier {B N0 : ℕ} (l : Index B N0) :
    LabelSumBounds.SameCarrier (primaryBlock l) (tangentBlock l) := ⟨rfl, rfl, rfl⟩

/-- The normal of the phase of a primary piece on the lifted strip. -/
noncomputable def fullNormal {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
    Point × ℝ → ℝ^3 :=
  (primaryPiece l).coefficients.normal (primaryPiece l).strip (primaryPiece l).directions n

/-- The slow normal of the common context is the full normal on the slice, with the angular
component set to zero. -/
private theorem slowNormal_component {B N0 : ℕ} (l : Index B N0) (n : ℕ)
    {x : Point} (hx : x ∈ strip.domain) (i : Fin 3) :
    slowNormal (SelectedPrimary.commonContext B) (operatorBounds_commonContext B) (radius_pos B)
        (phase l) n x i =
      if i = 1 then 0 else fullNormal l n (x, 0) i := by
  have phase_slice_derivative {B N0 : ℕ} (l : Index B N0) (n : ℕ)
      {x : Point} (hx : x ∈ strip.domain) (v : Point) :
      fderiv ℝ (phase l n) x v = fderiv ℝ ((primaryPiece l).coefficients.phase n) (x, 0)
        (v, 0) := by
    have hd := ((phase_smooth_full l n).contDiffAt
      ((liftDomain_open strip.isOpen_domain).mem_nhds
        (show (x, 0) ∈ liftDomain strip.domain from ⟨hx, trivial⟩))).differentiableAt (by simp)
    have he := (hd.hasFDerivAt.comp x (inclusion (D := Point)).hasFDerivAt).fderiv
    exact congrArg (fun L : Point →L[ℝ] ℝ ↦ L v) he
  have hr := PrimaryResidualClass.directions_radial (SelectedPrimary.commonContext B) n
  have hz := PrimaryResidualClass.directions_axial strip (SelectedPrimary.commonContext B) rfl n
  fin_cases i
  · change fderiv ℝ (phase l n) x _ = fderiv ℝ ((primaryPiece l).coefficients.phase n) (x,0) _
    change fderiv ℝ (phase l n) x _ = fderiv ℝ ((primaryPiece l).coefficients.phase n) (x,0)
      ((PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).radialField n (x,0))
    rw [hr]
    exact phase_slice_derivative l n hx _
  · simp [slowNormal, slowGeometry, phaseNormal, along]
  · change fderiv ℝ (phase l n) x _ = fderiv ℝ ((primaryPiece l).coefficients.phase n) (x,0) _
    change fderiv ℝ (phase l n) x _ = fderiv ℝ ((primaryPiece l).coefficients.phase n) (x,0)
      ((PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).axialField
        (productStrip strip) n (x,0))
    rw [hz]
    exact phase_slice_derivative l n hx _

/-- The angular mode is `ω r ν_θ`, read from the angular component of the normal. -/
private theorem angularMode_from_normal {B N0 : ℕ} (l : Index B N0) (n : ℕ)
    {x : Point} (hx : x ∈ strip.domain) :
    (angularMode l n : ℝ) = (primaryPiece l).coefficients.frequency n * x.1 *
      fullNormal l n (x, 0) 1 := by
  have phase_angular_affine {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
      CopyAngularInvariance.AffinePhase ((0 : Point),1)
        ((angularMode l n : ℝ) / (primaryPiece l).coefficients.frequency n)
        ((primaryPiece l).coefficients.phase n) := by
    intro x t
    change (SelectedPrimary.absolutePhase l.2 l.1 (SelectedPrimary.toAbsolute n (x.1 + t • 0),
      x.2 + t * 1) /
        (ChartScales.carrier SelectedPrimary.h n : ℝ)) = _
    simp only [smul_zero, add_zero, mul_one]
    simp only [SelectedPrimary.absolutePhase, SelectedInitialMean.angularMode]
    dsimp only [primaryPiece, SelectedPrimary.piece, SelectedPrimary.chartCoefficients]
    change (_ * (x.2 + t) + _) / _ = (_ * x.2 + _) / _ + (_ / _) * t
    ring
  have hd := (phase_angular_affine l n).directional_eq
    (((phase_smooth_full l n).contDiffAt
      ((liftDomain_open strip.isOpen_domain).mem_nhds
        (show (x, 0) ∈ liftDomain strip.domain from ⟨hx, trivial⟩))).differentiableAt (by simp))
  have hn : fullNormal l n (x,0) 1 =
      ((angularMode l n : ℝ) / (primaryPiece l).coefficients.frequency n) / x.1 := by
    have hc := congrArg (fun a : ℝ ↦ a / x.1) hd
    simp only [fullNormal, LinearWaveBounds.WaveCoefficients.normal, phaseNormal, along,
      Matrix.cons_val_one, Matrix.cons_val_zero, SelectedPrimary.piece,
      PrimaryResidualClass.directions, primaryPiece] at hc ⊢
    exact hc
  rw [hn]
  have hK := (SelectedPrimary.chartCoefficients_frequency_pos l.2 l.1 n).ne'
  have hR :=
    (BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal
      SelectedPrimary.standardRegion hx).ne'
  have hK' : (primaryPiece l).coefficients.frequency n ≠ 0 := hK
  field_simp [hK', hR]

/-- The mean control cell of a label: slice points whose lift lies in some control cell of the
label. -/
noncomputable def meanControlCell {B N0 : ℕ} (n : ℕ) (l : Index B N0) : Set Point :=
  {x | ∃ k : TorusInverse.Frequency, (x,0) ∈ SelectedPrimaryBounds.controlCell n ((l.2,l.1), k)}

/-- The full normal on the slice has local order `0` on the control cells. -/
private theorem fullNormal_slice_local (B N0 : ℕ) (i : Fin 3) :
    LocalizedWaveBounds.LocalUnweighted strip meanControlCell 0
      (fun n (l : Index B N0) x ↦ fullNormal l n (x,0) i) := by
  have local_slice_union {D E I J K : Type}
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      {s : StripData D} {C : ℕ → J × K → Set (D × ℝ)} {alpha : ℝ}
      {f : J → ℕ → D × ℝ → E} (e : I → J)
      (hs : ∀ l n, ContDiffOn ℝ ∞ (f l n) (productStrip s).domain)
      (hf : LocalizedWaveBounds.LocalUnweighted (D := D × ℝ) (E := E) (I := J × K)
        (productStrip s) C alpha
        (fun (n : ℕ) (i : J × K) (x : D × ℝ) ↦ f i.1 n x)) :
      LocalizedWaveBounds.LocalUnweighted (D := D) (E := E) (I := I) s
        (fun n i ↦ {x | ∃ k, (x, 0) ∈ C n (e i, k)}) alpha
        (fun n i x ↦ f (e i) n (x, 0)) := by
    refine ⟨fun _ _ _ _ ↦ zero_le_one, ?_, ?_⟩
    · intro n i x hx _
      exact (((hs (e i) n).comp (inclusion (D := D)).contDiff.contDiffOn
        (fun _ h ↦ h)).contDiffAt (s.isOpen_domain.mem_nhds hx))
    · intro m
      obtain ⟨A, hA, p, hb⟩ := hf.bounds m
      refine ⟨A, hA, p, ?_⟩
      rintro n i x hx ⟨k, hk⟩ j hj
      have hh := JetBounds.norm_jet_comp_linear (productStrip s).isOpen_domain (hs (e i) n)
        (inclusion (D := D)) hx j
      have hp : ‖inclusion (D := D)‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) inclusion_norm
      exact (hh.trans (mul_le_of_le_one_right (norm_nonneg _) hp)).trans
        (hb n (e i, k) (x, 0) hx hk j hj)
  have fullNormal_smooth {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
      ContDiffOn ℝ ∞ (fullNormal l n) (productStrip strip).domain := by
    have hh := CurlClassBounds.phaseNormal_contDiffOn
      (SelectedPrimaryCoherence.piece_geometry SelectedPrimary.standardRegion B n)
      (SelectedPrimaryCoherence.chart_phase_smooth l.2 l.1 n)
    exact hh.mono (SelectedPrimaryCoherence.piece_domain_positive SelectedPrimary.standardRegion)
  have hs (l : SelectedPrimaryBounds.SignedLabel B N0) (n : ℕ) :
      ContDiffOn ℝ ∞ (fun x ↦ SelectedPrimaryBounds.chartNormal l n x i)
        (productStrip strip).domain := by
    exact (contDiffOn_piLp 2).mp (fullNormal_smooth (l.2,l.1) n) i
  exact local_slice_union (s := strip) (C := SelectedPrimaryBounds.controlCell)
    (f := fun l n x ↦ SelectedPrimaryBounds.chartNormal l n x i) Prod.swap hs
    (SelectedPrimaryBounds.chart_normal_local.map (EuclideanSpace.proj i))

/-- The slow normal has local order `0` on the control cells. -/
theorem slowNormal_local (B N0 : ℕ) (i : Fin 3) :
    LocalizedWaveBounds.LocalUnweighted strip meanControlCell 0
      (fun n (l : Index B N0) x ↦ slowNormal (SelectedPrimary.commonContext B)
        (operatorBounds_commonContext B) (radius_pos B) (phase l) n x i) := by
  by_cases hi : i = 1
  · subst i
    apply (LocalizedWaveBounds.local_const (s := strip) (K := meanControlCell) (0 : ℝ)).congr_germ
    intro n l x hx _
    filter_upwards [strip.isOpen_domain.mem_nhds hx] with y hy
    rw [slowNormal_component l n hy]
    simp
  · apply (fullNormal_slice_local B N0 i).congr_germ
    intro n l x hx _
    filter_upwards [strip.isOpen_domain.mem_nhds hx] with y hy
    rw [slowNormal_component l n hy, ite_eq_right hi]

/-- The frequency has local order `-1/2` on the control cells. -/
theorem frequency_local (B N0 : ℕ) :
    LocalizedWaveBounds.LocalUnweighted strip meanControlCell (-(1/2 : ℝ))
      (fun n (l : Index B N0) (_ : Point) ↦ (primaryBlock l).frequency n) :=
  LocalizedWaveBounds.LocalClass.band_const SelectedPrimaryBounds.carrier_band

/-- The angular frequency has local order `-1/2` on the control cells. -/
theorem angularFrequency_local (B N0 : ℕ) :
    LocalizedWaveBounds.LocalUnweighted strip meanControlCell (-(1/2 : ℝ))
      (fun n (l : Index B N0) (_ : Point) ↦ ((primaryBlock l).angularFrequency n : ℝ)) := by
  have hrFull : UnweightedClass (productStrip strip) 0 (fun _ (x : Point × ℝ) ↦ x.1.1) :=
    SelectedPrimaryBounds.radius_unweighted
  have hr : UnweightedClass strip 0 (fun _ (x : Point) ↦ x.1) :=
    class_slice (s := strip) (w := fun _ _ ↦ 1) hrFull
  have hm := LocalizedWaveBounds.unweighted_mul
    (LocalizedWaveBounds.unweighted_mul (frequency_local B N0)
      (LocalizedWaveBounds.LocalClass.of_global (K := meanControlCell) hr))
        (fullNormal_slice_local B N0 1)
  have hm' : LocalizedWaveBounds.LocalUnweighted strip meanControlCell (-(1/2 : ℝ))
      (fun n (l : Index B N0) x ↦ (primaryBlock l).frequency n * x.1 *
        fullNormal l n (x,0) 1) := by grind
  apply hm'.congr_germ
  intro n l x hx _
  filter_upwards [strip.isOpen_domain.mem_nhds hx] with y hy
  exact (angularMode_from_normal l n hy).symm

/-- The primary velocity coefficients lie uniformly in the wave class of order `1/2`. -/
private theorem primary_coefficients_uniform (B N0 : ℕ) (i : Fin 3) (j : ℤ) :
    LabelSumBounds.UniformWaveClass strip envelope (1/2)
      (fun l : Index B N0 ↦ fun n x ↦ (primaryBlock l).velocity n i j x) :=
  ((SelectedPrimaryBounds.exact_block_uniform (B := B) (N0 := N0)).1 i j).reindex Prod.swap

/-- The primary block has uniform velocity order `1/2`. -/
private theorem primary_uniform (B N0 : ℕ) :
    UniformVelocity strip envelope (1/2) (primaryBlock (B := B) (N0 := N0)) :=
  fun i j _ ↦ primary_coefficients_uniform B N0 i j

/-- The difference between primary and tangent coefficients lies uniformly in the wave class of
order `17/25`. -/
private theorem difference_coefficients_uniform (B N0 : ℕ) (i : Fin 3) (j : ℤ) :
    LabelSumBounds.UniformWaveClass strip envelope (17/25)
      (fun l : Index B N0 ↦ fun n x ↦ (primaryBlock l).velocity n i j x -
        (tangentBlock l).velocity n i j x) := by
  have hd : LabelSumBounds.UniformWaveClass (productStrip strip)
      (fun l : Index B N0 ↦ fun n x ↦ envelope l n x.1) (1 - ChartScales.kappa)
      (fun l n x ↦ (primaryPiece l).exactCoefficients.amplitude n x -
        ((primaryPiece l).coefficients.withCutoff (primaryPiece l).cutoff).amplitude n x) :=
    (SelectedPrimaryBounds.chart_difference_uniform (B := B) (N0 := N0)).reindex Prod.swap
  have hs := (UniformBlockBounds.uniform_slice (s := strip)
    (w := fun l n x ↦ Real.sqrt (strip.zeta x) * envelope l n x) hd).map
      (ContinuousLinearMap.proj i)
  have hp := (UniformBlockBounds.pair_uniform hs 1 j).mono_exponent
    (show (17/25 : ℝ) ≤ 1 - ChartScales.kappa by norm_num [ChartScales.kappa])
  apply hp.congr
  intro l n x _
  exact UniformBlockBounds.pair_sub_apply 1 j
    (fun y ↦ (primaryPiece l).exactCoefficients.amplitude n (y,0) i)
    (fun y ↦
      ((primaryPiece l).coefficients.withCutoff (primaryPiece l).cutoff).amplitude n (y,0) i) x

/-- The primary block with zero velocity and pressure coefficients. -/
noncomputable def zeroBlock {B N0 : ℕ} (l : Index B N0) : HarmonicBlock Point :=
  { primaryBlock l with velocity := 0, pressure := 0 }

/-- The linear good block has uniform velocity order `7/10`: the linear residual of each piece is
its good field plus its Gaussian error, and the good coefficients have order `7/10`. -/
private theorem linearGood_uniform (B N0 : ℕ) :
    UniformVelocity strip envelope (7/10)
      (fun l : Index B N0 ↦ linearGoodBlock (SelectedPrimary.commonContext B)
        (primaryBlock l) (primaryBlock l) (gaussianBlock l).velocity) := by
  have exact_pressure_smooth_full {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
      ContDiffOn ℝ ∞ ((primaryPiece l).exactCoefficients.pressure n)
        (liftDomain strip.domain) :=
    ((SelectedPrimaryBounds.chart_cut_pressure_uniform.each (l.2,l.1)).smooth n).mono
      (fun _ hx ↦ hx.1)
  have exact_frame_match (l : Index B N0) :
      CorrectionStep.WaveFrameMatch (SelectedPrimary.commonContext B) (primaryPiece l).strip
        (primaryPiece l).directions (primaryPiece l).exactCoefficients := by
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl,
      PrimaryResidualClass.directions_radial (SelectedPrimary.commonContext B), rfl,
      PrimaryResidualClass.directions_axial strip (SelectedPrimary.commonContext B) rfl,
      PrimaryResidualClass.directions_time strip (SelectedPrimary.commonContext B) rfl,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have goodBlock_represents (l : Index B N0) :
      (goodBlock l).oscillation = (primaryPiece l).linearGoodField := by
    funext n x i
    change (HarmonicFields.field (ErrorHarmonics.conjugatePair 1
      (fun y ↦ (primaryPiece l).linearGood n (y,0) i))
        ((primaryPiece l).coefficients.frequency n) (phase l n) (angularMode l n) x).re = _
    have hi : CopyAngularInvariance.Invariant ((0 : Point),1)
        (fun y ↦ (primaryPiece l).linearGood n y i) :=
      ((SelectedPrimary.chartCoefficients_angular l.2 l.1).constructedGood strip
        (SelectedPrimary.commonContext B) n).component i
    have he := congrArg Complex.re (PrimaryResidualClass.pair_field_of_invariant
      ((primaryPiece l).coefficients.frequency n) (angularMode l n) hi
      (SelectedInitialMean.phase_split l n) x)
    simp only [PrimaryResidualClass.realProjection_apply, Complex.ofReal_re] at he ⊢
    exact he
  have good_coefficients_uniform (B N0 : ℕ) (i : Fin 3) (j : ℤ) :
      LabelSumBounds.UniformWaveClass strip envelope (7/10)
        (fun l : Index B N0 ↦ fun n x ↦ (goodBlock l).velocity n i j x) := by
    have hg : LabelSumBounds.UniformWaveClass (productStrip strip)
        (fun l : Index B N0 ↦ fun n x ↦ envelope l n x.1) (1 - 3 * ChartScales.kappa)
        (fun l ↦ (primaryPiece l).linearGood) :=
      (SelectedPrimaryBounds.chart_good_uniform (B := B) (N0 := N0)).reindex Prod.swap
    have hs := (UniformBlockBounds.uniform_slice (s := strip)
      (w := fun l n x ↦ Real.sqrt (strip.zeta x) * envelope l n x) hg).map
        (ContinuousLinearMap.proj i)
    exact (UniformBlockBounds.pair_uniform hs 1 j).mono_exponent
      (show (7/10 : ℝ) ≤ 1 - 3 * ChartScales.kappa by norm_num [ChartScales.kappa])
  have linearBlockField_eq_piece (l : Index B N0) (n : ℕ) {x : Point × ℝ}
      (hx : x ∈ liftDomain strip.domain) (i : Fin 3) :
      CorrectionStep.linearBlockField (SelectedPrimary.commonContext B) (primaryBlock l)
        (primaryBlock l) n x i = (primaryPiece l).linearResidual n x i :=
    congrFun (CorrectionStep.linearBlockField_eq_modeResidual strip.isOpen_domain
      (SelectedPrimary.commonContext B) (primaryBlock l) (primaryBlock l)
      (primaryPiece l).strip (primaryPiece l).directions (primaryPiece l).exactCoefficients
      (exact_frame_match l) n (radialDirection_smooth B n) (axialDirection_smooth B n)
      (phase_smooth_full l n) (exact_amplitude_smooth_full l n) (exact_pressure_smooth_full l n)
      (congrFun (primaryBlock_represents l).1 n)
      (congrFun (primaryBlock_represents l).2 n) hx) i
  have hzero (l : Index B N0) : (zeroBlock l).oscillation = 0 := by rfl
  have hh := CorrectionStep.linearGoodBlock_cancel_uniform
    (SelectedPrimary.commonContext B) primaryBlock primaryBlock zeroBlock goodBlock
    (fun l : Index B N0 ↦ (gaussianBlock l).velocity)
    (fun n ↦ (slowGeometry (SelectedPrimary.commonContext B)
      (operatorBounds_commonContext B) (radius_pos B)).radial_class.smooth n)
    (fun _ ↦ contDiffOn_const) (base_bounds B).smooth
    (fun l n i ↦ waveBounds_smooth (waveBounds_each (primary_uniform B N0) l)
      (primaryBlock_zeroMode l) n i)
    (fun l n j ↦ ((pressure_coefficients_uniform B N0 j).each l).smooth n)
    phase_smooth angularMode_ne_zero (fun _ _ _ _ _ ↦ by simp [zeroBlock])
    (fun _ _ _ ↦ ErrorHarmonics.conjugatePair_symmetric 1 _)
    (fun i j _ ↦ good_coefficients_uniform B N0 i j) ?_
  · intro i j hj
    simpa only [zeroBlock, Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      zero_add] using hh i j hj
  · intro l n x hx theta i
    change CorrectionStep.linearBlockField _ (primaryBlock l) (primaryBlock l) n (x,theta) i +
      (zeroBlock l).oscillation n (x,theta) i =
        (goodBlock l).oscillation n (x,theta) i + (gaussianBlock l).oscillation n (x,theta) i
    rw [hzero, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, add_zero, goodBlock_represents,
      gaussianBlock_represents, linearBlockField_eq_piece l n ⟨hx, trivial⟩ i]
    exact SelectedPrimaryDynamics.linearResidual_eq_on_strip l.2 l.1 (x := (x, theta)) n hx i

/-- The residual block of `u_0` has uniform velocity order `7/10`. The initialized mean changes the
primary residual by a term of this order: the primary block has order `1/2`, its linear good block
has order `7/10`, it is solenoidal, and the normal and frequencies have local bounds on the control
cells. The axisymmetric aliases do not enter the nonzero harmonic coefficients. -/
private theorem initial_residual_uniform (B N0 : ℕ) :
    UniformVelocity strip envelope (7/10) (initialResidualBlock (B := B) (N0 := N0)) := by
  have primary_zero_germ_outside_control {B N0 : ℕ} (n : ℕ) (l : Index B N0)
      {x : Point} (hx : x ∈ strip.domain) (hc : x ∉ meanControlCell n l) (i : Fin 3) (j : ℤ) :
      (primaryBlock l).velocity n i j =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have hzero : (primaryPiece l).exactCoefficients.amplitude n =ᶠ[𝓝 (x,0)] fun _ ↦ 0 := by
      rcases SelectedPrimaryBounds.input_cover (l.2,l.1) n (x := (x,0)) hx with ⟨k,hk⟩ | ⟨ha,hp⟩
      · exact (hc ⟨k,hk⟩).elim
      · exact ((SelectedPrimaryBounds.cutFamily (B := B) (N0 := N0)).outputs_zero_germs
          SelectedPrimaryBounds.fullStrip (SelectedPrimaryBounds.directions B)
            (i := ((l.2,l.1),0)) ha hp).2.1
    have hz := hzero.comp_tendsto (inclusion (D := Point)).continuous.continuousAt
    filter_upwards [hz] with y hy
    change (primaryPiece l).exactCoefficients.amplitude n (y,0) = 0 at hy
    change ErrorHarmonics.conjugatePair 1
      (fun z ↦ (primaryPiece l).exactCoefficients.amplitude n (z,0) i) j y = 0
    simp only [ParticularWaveAssembly.pair_apply, hy, Pi.zero_apply, zero_div]
    split_ifs <;> simp
  have sourceState_mean (B N0 : ℕ) : (sourceState B N0).mean = ⟨0,0,0⟩ := rfl
  have hzero : UniformVelocity strip envelope (7/10)
      (fun l : Index B N0 ↦ residualBlock (SelectedPrimary.commonContext B) (sourceState B N0)
        (primaryBlock l) (gaussianBlock l).velocity 0) :=
    zeroMean_residual_uniform (SelectedPrimary.commonContext B)
      (operatorBounds_commonContext B) (radius_pos B) (sourceState B N0) (sourceState_mean B N0)
      primaryBlock (fun l ↦ (gaussianBlock l).velocity) 0 (primary_uniform B N0)
      primaryBlock_zeroMode primaryBlock_band phase_smooth
      (fun l n ↦ (SelectedPrimary.chartCoefficients_frequency_pos l.2 l.1 n).ne')
      primary_modeSolenoidal (fun l n x _ ↦ envelope_nonneg l n x)
      (fun l n x _ ↦ envelope_le_one l n x) (fun _ _ _ _ _ ↦ rfl) (linearGood_uniform B N0)
      (by norm_num [ChartScales.kappa])
  have he : (initialState B N0).mean =
      MeanIncrementBounds.updated (sourceState B N0).mean (initialState B N0).mean := by
    rw [sourceState_mean]
    simp only [MeanIncrementBounds.updated, zero_add]
  have hs : MeanIncrementBounds.SmoothTriple strip.domain (sourceState B N0).mean := by
    rw [sourceState_mean]
    exact ⟨fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const⟩
  exact CorrectionStep.meanStage_residual_uniform
    (SelectedPrimary.commonContext B) (operatorBounds_commonContext B)
    (by norm_num [ChartScales.kappa]) (radius_pos B) (sourceState B N0) (initialState B N0)
    (initialState B N0).mean he (base_bounds B).smooth hs
    (CorrectionStep.meanIncrement_of_cumulative
      (SelectedInitialMean.initial_cumulative_bounds B N0).velocity)
    primaryBlock (primary_uniform B N0) (slowNormal_local B N0) (frequency_local B N0)
    (angularFrequency_local B N0)
    (fun n l _x hx hc i j _ ↦ primary_zero_germ_outside_control n l hx hc i j)
    (fun l ↦ (gaussianBlock l).velocity) 0 0
    (fun _ _ _ ↦ by simpa using (band_zero 0 (D := Point))) hzero (by norm_num)

/-- The label carrier of Excluded, indexed by the initialized labels. -/
noncomputable def labelCarrier {B N0 : ℕ} (l : Index B N0) (n : ℕ) : Set Point :=
  SelectedInitialExcluded.labelCarrier (l.2, l.1) n

/-- The label carrier is closed. -/
theorem labelCarrier_closed {B N0 : ℕ} (l : Index B N0) (n : ℕ) : IsClosed (labelCarrier l n) :=
  SelectedInitialExcluded.labelCarrier_closed (l.2, l.1) n

/-- The cutoff primary amplitude is supported in its label's source carrier. -/
theorem cut_amplitude_source_support {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
    support (((primaryPiece l).coefficients.withCutoff (primaryPiece l).cutoff).amplitude n) ⊆
      Prod.fst ⁻¹' labelCarrier l n := by
  have native_source_core {B N0 : ℕ} (l : Index B N0) (x : SelectedSignedGeometry.Native)
      (hg : SelectedPrimary.gaussian l.1 x ≠ 0) (hr : SelectedPrimary.rawVelocity l.2 l.1 x ≠ 0) :
      x ∈ SelectedGaussianCoverage.sourceMaskCore SelectedPrimary.certificate
        SelectedPrimary.modulation
        (SelectedPrimary.choice B N0).prepared l.1 := by
    have hm : SelectedPrimary.spatialMask l.1 x.1 ≠ 0 := by
      exact fun hz ↦ hr (by simp [SelectedPrimary.rawVelocity,
        PartitionedCovariance.amplitude, hz])
    have hs := SelectedPrimary.spatialMask_native_support l.1 x.1 hm
    have ht := SelectedPrimary.rawVelocity_transverse l.2 l.1 x hr
    have hga : |x.2.2 / ((SelectedPrimary.phases B N0 0).L l.1) - 1 / 2| < 1 / 3 :=
      lt_of_not_ge (fun h ↦ hg (GaussianTailFlat.profile_zero h))
    have hL := (SelectedPrimary.phases B N0 0).L_pos l.1
    have hlo : (1 / 6 : ℝ) ≤ x.2.2 / ((SelectedPrimary.phases B N0 0).L l.1) := by grind
    have hhi : x.2.2 / ((SelectedPrimary.phases B N0 0).L l.1) ≤ 5 / 6 := by grind
    refine ⟨hs, ⟨ht.1.le, ht.2.le⟩, ?_, ?_⟩
    · change ((SelectedPrimary.phases B N0 0).L l.1 / 1) / 6 ≤ x.2.2
      simpa only [div_eq_mul_inv, inv_one, mul_one, one_mul, mul_comm] using (le_div_iff₀ hL).mp hlo
    · change x.2.2 ≤ 5 * ((SelectedPrimary.phases B N0 0).L l.1 / 1) / 6
      simpa only [div_eq_mul_inv, inv_one, mul_one, one_mul, mul_comm,
        mul_assoc, mul_left_comm] using
        (div_le_iff₀ hL).mp hhi
  intro x hx
  by_cases hc : ∃ k : TorusInverse.Frequency,
      (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k x).2 ∈ (SelectedPrimary.clockWindow l.1).core
  · obtain ⟨k, hk⟩ := hc
    have ha := (SelectedPrimaryDynamics.amplitude_germ l.2 l.1 n k hk).eq_of_nhds
    have hpsi := (SelectedInitialExcluded.chartCutoff_germ (l.2,l.1) n k hk).eq_of_nhds
    have hg : SelectedPrimary.gaussian l.1
        (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k x) ≠ 0 := by
      intro hz
      apply hx
      change SelectedPrimary.chartCutoff l.2 l.1 n x •
        (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n x = 0
      rw [hpsi, hz, zero_smul]
    have hv : SelectedPrimary.attachedRawVelocity l.2 l.1
        (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k x) ≠ 0 := by
      intro hz
      apply hx
      change SelectedPrimary.chartCutoff l.2 l.1 n x •
        (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n x = 0
      rw [ha]
      simp only [SelectedPrimaryDynamics.copyAmplitude, hz, map_zero, smul_zero]
    have hr : SelectedPrimary.rawVelocity l.2 l.1
        (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k x) ≠ 0 := by
      intro hz
      exact hv (by simp [SelectedPrimary.attachedRawVelocity, WaveEdgeExtension.nativeExtension,
        WaveEdgeExtension.extension, SelectedPrimary.outerRawVelocity, hz])
    exact ⟨k, native_source_core l _ hg hr⟩
  · have hz :=
      (SelectedPrimaryDynamics.coefficient_zero_germs l.2 l.1 n (not_exists.mp hc)).1.eq_of_nhds
    exact (hx (by
      change SelectedPrimary.chartCutoff l.2 l.1 n x •
        (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n x = 0
      rw [hz, smul_zero])).elim

/-- The absolute exact amplitude is smooth on the positive absolute chart. -/
private theorem absolute_exact_amplitude_smooth {B N0 : ℕ} (l : Index B N0) :
    ContDiffOn ℝ ∞ (SelectedPrimaryCoherence.absoluteExactAmplitude l.2 l.1)
      SelectedPrimaryCoherence.positiveAbsolute := by
  have hsub : tsupport (SelectedPrimaryCoherence.absoluteExactAmplitude l.2 l.1) ⊆
      tsupport (SelectedPrimaryCoherence.absoluteCutAmplitude l.2 l.1) := by
    unfold SelectedPrimaryCoherence.absoluteExactAmplitude CurlClassBounds.realizedCoefficient
      CurlClassBounds.curlRemainder
    exact (tsupport_add _ _).trans (union_subset subset_rfl
      ((tsupport_smul_subset_right _ _).trans ((tsupport_smul_subset_right _ _).trans
        ((CurlClassBounds.cylindricalCurl_tsupport_subset _ _ _ _ _).trans
          (CurlClassBounds.coefficient_tsupport_subset _ _ _ _ _ _)))))
  intro x hx
  by_cases hr : 0 < x.1.1.1
  · exact ((SelectedPrimaryCoherence.absoluteExactAmplitude_smooth l.2 l.1).contDiffAt
      (SelectedPrimaryCoherence.isOpen_positiveRadialAbsolute.mem_nhds ⟨hr,hx⟩)).contDiffWithinAt
  · have ha := (SelectedPrimaryCoherence.absolutePair_zero_germ_outside l.2 l.1 hx
      (SelectedPrimaryCoherence.amplitudeRadius_notMem_Icc_of_nonpos l.1 (le_of_not_gt hr))).1
    have hc : SelectedPrimaryCoherence.absoluteCutAmplitude l.2 l.1 =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [ha] with y hy
      simp only [SelectedPrimaryCoherence.absoluteCutAmplitude, hy, smul_zero]
    have he : SelectedPrimaryCoherence.absoluteExactAmplitude l.2 l.1 =ᶠ[𝓝 x] fun _ ↦ 0 :=
      notMem_tsupport_iff_eventuallyEq.mp
        (fun h ↦ (notMem_tsupport_iff_eventuallyEq.mpr hc) (hsub h))
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

/-- The exact amplitude is smooth on the positive chart. -/
private theorem exact_amplitude_positive_smooth {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((primaryPiece l).exactCoefficients.amplitude n)
      SelectedPrimaryCoherence.positiveChart := by
  exact (((absolute_exact_amplitude_smooth l).comp
    (SelectedPrimaryCoherence.absoluteChart n).contDiff.contDiffOn
      (absoluteChart_mapsTo n)).const_smul
      (ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h)).congr
    (fun x _ ↦
      SelectedPrimaryCoherence.exactAmplitude_representation
        SelectedPrimary.standardRegion l.2 l.1 n x)

/-- The exact pressure is smooth on the positive chart. -/
private theorem exact_pressure_positive_smooth {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((primaryPiece l).exactCoefficients.pressure n)
      SelectedPrimaryCoherence.positiveChart := by
  exact (cutoff_smooth l n).contDiffOn.smul
    (((SelectedPrimaryCoherence.absolutePressureCoefficient_smooth l.2 l.1).comp
      (SelectedPrimaryCoherence.absoluteChart n).contDiff.contDiffOn
        (absoluteChart_mapsTo n)).const_smul
        (ChartScales.Q n ^ (2 * CoordinateAlgebra.A SelectedPrimary.h)))

/-- The chart Gaussian error is smooth on the positive chart. -/
private theorem gaussian_positive_smooth {B N0 : ℕ} (l : Index B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ (SelectedInitialExcluded.chartGaussian (l.2,l.1) n)
      SelectedPrimaryCoherence.positiveChart := by
  exact (((SelectedPrimaryCoherence.absoluteGaussianCoefficient_smooth l.2 l.1).comp
    (SelectedPrimaryCoherence.absoluteChart n).contDiff.contDiffOn
      (absoluteChart_mapsTo n)).const_smul
      (ChartScales.Q n ^ (2 * CoordinateAlgebra.A SelectedPrimary.h + 1/2))).congr
    (fun x _ ↦
      SelectedPrimaryCoherence.gaussianCoefficient_representation
        SelectedPrimary.standardRegion l.2 l.1 n x)

/-- The slice inclusion `x ↦ (x, 0)` maps the geometry domain into the positive chart. -/
private theorem inclusion_mapsTo_positive :
    MapsTo (inclusion (D := Point)) geometry.domain SelectedPrimaryCoherence.positiveChart :=
  fun x hx ↦ geometry.region.time_pos x.2.1 hx

/-- The initialized cycle state satisfies every analytic, regularity and representation field of the
correction cycle invariant, with any label carrier `K` that supports its inputs. -/
theorem initial_invariant (B N0 : ℕ) {K : Index B N0 → ℕ → Set Point}
    (hK : ∀ l, HarmonicSourceSupport.InputSupportOn geometry.domain (K l) (primaryBlock l)
      (gaussianBlock l).velocity 0) :
    CorrectionStep.CycleAnalyticInvariant geometry (SelectedPrimary.commonContext B)
      (tangentBlock (B := B) (N0 := N0)) envelope K (1/5) (initialCycleState B N0) where
  representation := initialCycleState_represents B N0
  bands := coefficients_band B N0
  realCoefficients := ⟨fun _ _ _ ↦ ErrorHarmonics.conjugatePair_symmetric 1 _,
    fun _ _ ↦ ErrorHarmonics.conjugatePair_symmetric 1 _,
    fun _ _ _ ↦ ErrorHarmonics.conjugatePair_symmetric 1 _⟩
  inputSupport := hK
  sourceBand := initialResidualBlock_band
  zeroVelocity := primaryBlock_zeroMode
  zeroPressure := primary_pressure_zero
  carrier := primary_tangent_carrier
  phase := phase_smooth
  frequency l n := (SelectedPrimary.chartCoefficients_frequency_pos l.2 l.1 n).ne'
  angular := angularMode_ne_zero
  coefficientSmooth l n i := by
    apply LocalSignedRequest.smooth_conjugatePair
    exact (contDiffOn_pi.mp (exact_amplitude_positive_smooth l n) i).comp
      (inclusion (D := Point)).contDiff.contDiffOn inclusion_mapsTo_positive
  pressureCoefficientSmooth l n := by
    apply LocalSignedRequest.smooth_conjugatePair
    exact (exact_pressure_positive_smooth l n).comp (inclusion (D := Point)).contDiff.contDiffOn
      inclusion_mapsTo_positive
  gaussianCoefficientSmooth l n i := by
    apply LocalSignedRequest.smooth_conjugatePair
    exact (contDiffOn_pi.mp (gaussian_positive_smooth l n) i).comp
      (inclusion (D := Point)).contDiff.contDiffOn inclusion_mapsTo_positive
  solenoidal := primary_modeSolenoidal
  wave := primary_coefficients_uniform B N0
  pressure := pressure_coefficients_uniform B N0
  difference := difference_coefficients_uniform B N0
  cumulative := SelectedInitialMean.initial_cumulative_bounds B N0
  covariance i j := by
    rw [initialCycleState_state, initialState_covariance]
    exact (SelectedInitialMean.covariance_bounds B N0).1 i j
  residual := by
    convert! initial_residual_uniform B N0 using 1
    norm_num
  mean := SelectedInitialMean.initial_mean_bounds B N0
  meanHypotheses := SelectedInitialMeanEquation.initialized_meanHypotheses B N0
  debt := SelectedInitialMean.initial_debt_bounds B N0
  primitives := SelectedInitialCoherence.initialized_primitive B N0
  reconstructed := rfl
  masses := SelectedInitialMean.initial_zeroMasses B N0
  oscillationSmooth := by
    rw [initialCycleState_state, initialState_oscillation]
    exact SelectedInitialCoherence.seed_smooth B N0
  oscillatoryPressureSmooth n := by
    rw [initialCycleState_state, initialState_oscillatoryPressure]
    exact ContDiffOn.sum fun l _ ↦
      (SelectedPrimaryCoherence.piece_pressure_smooth SelectedPrimary.standardRegion l.2 l.1 n).mono
        fun x hx ↦ geometry.region.time_pos x.1.2.1 hx.1
  oscillationPeriodic n R s _ theta := by
    rw [initialCycleState_state, initialState_oscillation]
    exact SelectedInitialCoherence.seed_velocity_periodic B N0 n R s theta
  oscillationSupport := by
    rw [initialCycleState_state, initialState_oscillation]
    exact SelectedInitialCoherence.seed_support B N0
  gaussianFlat beta i j := (SelectedInitialExcluded.gaussianCoefficient_all_gains beta i j).reindex
    Prod.swap
  gaussianMean := by
    have hz (l : Index B N0) : ZeroMode (gaussianBlock l) := by
      intro n i
      ext x
      change ErrorHarmonics.conjugatePair 1 _ 0 x = 0
      simp only [ParticularWaveAssembly.pair_apply]
      norm_num
    rw [initialCycleState_state, (initialState_error_components B N0).2.1]
    simpa only [gaussianBlock_represents] using
      CorrectionStep.fieldSum_angularMean_zero (coefficients B N0).labels gaussianBlock hz
        angularMode_ne_zero
  aliasCoefficients _ := rfl
  axisFlat := SelectedInitialExcluded.initialAlias_all_gains B N0
  baseAngular n x hx i := by
    rw [initialCycleState_state, (initialState_error_components B N0).1]
    exact SelectedBaseResidual.baseError_angular_continuous SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B n (geometry.region.time_pos _ hx) i

end NavierStokes.SelectedInitialization
