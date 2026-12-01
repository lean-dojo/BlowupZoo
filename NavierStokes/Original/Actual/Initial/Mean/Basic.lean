/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Base.Residual
import NavierStokes.Original.Actual.Initial.Coherence
import NavierStokes.Original.Iteration.Correction.Initialization
import NavierStokes.Original.Actual.Primary.Bounds
import NavierStokes.Original.Actual.Primary.Covariance
import NavierStokes.Original.Actual.Primary.Coherence

/-!
# Mean estimates for the initial primary family

Proposition 9.5 starts from the fixed base and the curls of the primary potentials, then applies the
temporal mean update (8.20) and the five-equation correction (8.25). The mean-side estimates of that
proof hold for the chosen primary family, band labels, common gauge and rank data of
`CorrectionInitialization.SelectedPrimary`. The primary covariance of Proposition 7.5 matches the
virtual tangential fluxes up to `M^{3/2 - κ}` (`matched_fluxes`), the primary residuals lie in
`M^{1 - κ}` (`primary_bounds`), and the two aliases produced by the mean updates are kept in the
residual. The conclusion `initial_bounds` gives the cumulative bounds, mean residual order `1/5`,
defect order `1/5` and zero gauge masses of the stage-zero state. The stored base error is the base
residual; its angular continuity is used only on the positive-time domain.

## Main definitions

* `strip`: the native strip of the standard region, where the mean classes are measured.
* `initialAlias`: the alias that initialization leaves in the mean residual.

## Main results

* `initialized_meanGood`: the good mean residual is the reduced one minus `initialAlias`.
* `matched_fluxes`: the seed tangential fluxes match the virtual fluxes up to `M^{3/2 - κ}`.
* `primary_bounds`: the primary residuals lie in `M^{1 - κ}`.
* `initial_bounds`: the cumulative, mean residual, defect and gauge mass bounds of the
  stage-zero state.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.5: the mean residuals in `M_{1−κs}`, the primary covariance of
  Proposition 7.5 in (9.11) with the cross interaction in `M_{3/2−κs}`, and the updates (8.20)
  and (8.25) at order `H0 = 1 − κs`.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.SelectedInitialMean

open Set Filter CorrectionState CorrectionInitialization WeightedClasses
open scoped ContDiff Topology BigOperators

export SelectedInitialCoherence (pieces baseError seed primary temporal ranked initialized phase
  angularMode angularMode_ne_zero phase_split exact_amplitude_angle seed_smooth seed_support
  seed_covariance_regular)

/-- Labels of the initial primary pieces: a primary label with one of the two signs. -/
abbrev Index (B N0 : ℕ) := SelectedPrimary.Label B N0 × Fin 2

/-- The native strip of the standard region, on which the mean classes `M^α` are measured. -/
noncomputable def strip : StripData Point :=
  BaseContextAssembly.nativeStrip SelectedPrimary.nominal SelectedPrimary.standardRegion

/-- The slow strip on the standard region carrier, with scale `ε = ChartScales.epsilon h`, on which
the defect classes are measured. -/
noncomputable def slowStrip : StripData Plane :=
  PhysicalMeanDomain.localSlowStripData SelectedPrimary.standardRegion.carrier
    SelectedPrimary.standardRegion.isOpen (ChartScales.epsilon SelectedPrimary.h)
    BaseContextAssembly.slowScale (ChartScales.epsilon_pos SelectedPrimary.h)
    (ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
    BaseContextAssembly.one_le_slowScale

/-- The unit axial direction in the pair of torus planes. -/
noncomputable def axial : Plane × Plane := ((0, 1), 0)

/-- The alias left in the mean residual by initialization: the temporal alias of the primary state
plus the pressure alias of the ranked state, both on the slice `θ = 0`. -/
noncomputable def initialAlias (B N0 : ℕ) (n : ℕ) (x : Point) : Fin 3 → ℝ :=
  VariableGaugeMean.temporalAliasState SelectedPrimary.commonGauge SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h) (SelectedPrimary.commonContext B) (primary B N0) n
      (x, 0) +
    VariableGaugeMean.pressureAliasState SelectedPrimary.commonGauge
      (SelectedPrimary.commonContext B) (ranked B N0) n (x, 0)

section AngularBookkeeping

variable {B N0 : ℕ}

/-- Each primary cutoff is smooth. -/
theorem cutoff_smooth (l : Index B N0) (n : ℕ) : ContDiff ℝ ∞ ((pieces B N0 l).cutoff n) :=
  (SelectedPrimary.periodicGaussian_smooth l.2 l.1).comp
    ((SelectedPrimary.toAbsolute_smooth n).snd.comp contDiff_fst)

/-- The primary amplitude does not depend on the angle. -/
theorem amplitude_angle (l : Index B N0) :
    ErrorHarmonics.AngleIndependent (pieces B N0 l).coefficients.amplitude := fun _ _ _ ↦ rfl

/-- The primary cutoff does not depend on the angle. -/
theorem cutoff_angle (l : Index B N0) :
    ErrorHarmonics.AngleIndependent (pieces B N0 l).cutoff := fun _ _ _ ↦ rfl

/-- The cut primary amplitude does not depend on the angle. -/
theorem tangent_amplitude_angle (l : Index B N0) :
    ErrorHarmonics.AngleIndependent
      ((pieces B N0 l).coefficients.withCutoff (pieces B N0 l).cutoff).amplitude := fun _ _ _ ↦ rfl

/-- The retained Gaussian error is continuous along every angular fiber. -/
theorem gaussian_angularContinuous (l : Index B N0) :
    LabelSumBounds.AngularContinuous (pieces B N0 l).excluded :=
  (pieces B N0 l).excluded_angularContinuous (phase l) (angularMode l)
    (cutoff_smooth l) (cutoff_angle l) (amplitude_angle l) (phase_split l)

/-- If the base, Gaussian and alias errors are continuous in the angle at `x`, the good mean
residual equals the reduced mean residual minus the angular means of the Gaussian and alias errors.
Only continuity along the single angular fiber is needed. -/
theorem meanGoodResidual_at {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (c : Context D) (u : State D) (n : ℕ) (x : D) (i : Fin 3)
    (hb : Continuous (fun theta : ℝ ↦ u.errors.base n (x, theta) i))
    (hg : Continuous (fun theta : ℝ ↦ u.errors.gaussian n (x, theta) i))
    (ha : Continuous (fun theta : ℝ ↦ u.errors.aliasError n (x, theta) i)) :
    u.meanGoodResidual c n x i = u.reducedMeanResidual c n x i -
      HarmonicResidual.realAngularMean (fun theta ↦ u.errors.gaussian n (x, theta) i) -
      HarmonicResidual.realAngularMean (fun theta ↦ u.errors.aliasError n (x, theta) i) := by
  change u.reducedMeanResidual c n x i +
    HarmonicResidual.realAngularMean (fun theta ↦ u.errors.base n (x, theta) i) -
    HarmonicResidual.realAngularMean (fun theta ↦
      u.errors.base n (x, theta) i + u.errors.gaussian n (x, theta) i +
      u.errors.aliasError n (x, theta) i) = _
  rw [HarmonicResidual.realAngularMean_add (hb.fun_add hg) ha,
    HarmonicResidual.realAngularMean_add hb hg]
  ring

/-- At positive time, the good mean residual of the initialized state equals its reduced mean
residual minus the initialization alias `initialAlias`. -/
private theorem initialized_meanGood (B N0 n : ℕ) {x : Point} (hT : 0 < x.2.1.1) (i : Fin 3) :
    (initialized B N0).meanGoodResidual (SelectedPrimary.commonContext B) n x i =
      (initialized B N0).reducedMeanResidual (SelectedPrimary.commonContext B) n x i -
        initialAlias B N0 n x i := by
  have gaussian_mean_zero (l : Index B N0) :
      CorrectionStep.angularMeanVector (pieces B N0 l).excluded = 0 :=
    (pieces B N0 l).excluded_mean_zero (phase l) (angularMode l) (angularMode_ne_zero l)
      (cutoff_smooth l) (cutoff_angle l) (amplitude_angle l) (phase_split l)
  obtain ⟨hb, hg, ha⟩ := GaugeInitialization.initializedBands_error_components
    SelectedPrimary.commonGauge SelectedPrimary.rankData SelectedPrimary.h
    (CommonWindow.index SelectedPrimary.h) axial (SelectedPrimary.commonContext B)
    (SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0) (pieces B N0) (baseError B)
  change (initialized B N0).errors.base = _ at hb
  change (initialized B N0).errors.gaussian = _ at hg
  change (initialized B N0).errors.aliasError = _ at ha
  have hbc : Continuous (fun theta : ℝ ↦ (initialized B N0).errors.base n (x, theta) i) := by
    rw [hb]
    exact SelectedBaseResidual.baseError_angular_continuous SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B n hT i
  have hgc : Continuous (fun theta : ℝ ↦ (initialized B N0).errors.gaussian n (x, theta) i) := by
    rw [hg]
    exact continuous_finsetSum _ (fun l _ ↦ gaussian_angularContinuous l n x i)
  have hac : Continuous (fun theta : ℝ ↦ (initialized B N0).errors.aliasError n (x, theta) i) := by
    rw [ha]
    change Continuous (fun _ : ℝ ↦ initialAlias B N0 n x i)
    exact continuous_const
  rw [meanGoodResidual_at _ _ n x i hbc hgc hac]
  have hgz : HarmonicResidual.realAngularMean
      (fun theta ↦ (initialized B N0).errors.gaussian n (x, theta) i) = 0 := by
    change CorrectionStep.angularMeanVector (initialized B N0).errors.gaussian n x i = 0
    rw [hg, angularMeanVector_fieldSum _ _
      (fun n l _ x i ↦ gaussian_angularContinuous l n x i)]
    simp only [gaussian_mean_zero, Pi.zero_apply, Finset.sum_const_zero]
  rw [hgz, sub_zero]
  congr 1
  rw [ha]
  change HarmonicResidual.realAngularMean (fun _ : ℝ ↦ initialAlias B N0 n x i) = _
  exact HarmonicResidual.realAngularMean_const _

end AngularBookkeeping

section CovarianceInputs

variable {B N0 : ℕ}

/-- The envelope of a primary piece on the slice `θ = 0`, taken from the full envelope of
`SelectedPrimaryBounds`. -/
noncomputable def envelope (l : Index B N0) (n : ℕ) (x : Point) : ℝ :=
  SelectedPrimaryBounds.fullEnvelope (l.2, l.1) n (x, 0)

/-- The sum of the tangent primary blocks is smooth in the angle on the slow domain. -/
theorem tangent_angularSmooth (B N0 : ℕ) :
    WaveStateRegularity.AngularSmooth
      (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier)
      (SelectedPrimaryCovariance.tangentSum B N0) := by
  intro n i
  apply ContDiffOn.sum
  intro l _
  exact (contDiffOn_pi.mp (SelectedPrimaryCoherence.piece_tangentVelocity_smooth
    SelectedPrimary.standardRegion l.2 l.1 n) i).mono
      (fun p hp ↦ SelectedPrimary.standardRegion.time_pos _ hp.1)

/-- If the curl corrections of the cut amplitudes lie uniformly in `W^{1 - κ}`, the seed covariance
lies in `M^1` and differs from the tangent covariance by `M^{3/2 - κ}`. The estimate uses the cut
amplitudes, the curl corrections and closed slot supports, and its constants do not grow with the
label set. -/
private theorem covariance_bounds_of_curl (B N0 : ℕ)
    (hc : LabelSumBounds.UniformWaveClass strip envelope (1 - ChartScales.kappa)
      (fun l : Index B N0 ↦ fun n x ↦
        ((pieces B N0 l).coefficients.withCutoff (pieces B N0 l).cutoff).curlCorrection
          (pieces B N0 l).strip (pieces B N0 l).directions n (x, 0))) :
    (∀ i j, MeanClass strip 1 ((seed B N0).covariance i j)) ∧
      (∀ i j, MeanClass strip (3 / 2 - ChartScales.kappa)
        ((seed B N0).covariance i j - SelectedPrimaryCovariance.tangentCovariance B N0 i j)) := by
  have tangent_amplitude_uniform :
      LabelSumBounds.UniformWaveClass strip envelope (1 / 2)
        (fun l : Index B N0 ↦ fun n x ↦
          ((pieces B N0 l).coefficients.withCutoff (pieces B N0 l).cutoff).amplitude n (x, 0)) := by
    have hh := SelectedPrimaryBounds.chart_cut_amplitude_uniform (B := B) (N0 := N0)
    change LabelSumBounds.UniformClass (HarmonicWaveInteraction.productStrip strip)
      (fun l n x ↦ Real.sqrt (strip.zeta x.1) * SelectedPrimaryBounds.meanEnvelope l n x.1)
      (1 / 2) _ at hh
    have hr : LabelSumBounds.UniformWaveClass strip SelectedPrimaryBounds.meanEnvelope (1 / 2)
        (fun l : SelectedPrimaryBounds.SignedLabel B N0 ↦ fun n x ↦
          ((SelectedPrimary.chartCoefficients l.1 l.2).withCutoff
            (SelectedPrimary.chartCutoff l.1 l.2)).amplitude n (x, 0)) :=
      UniformBlockBounds.uniform_slice hh
    exact hr.reindex (fun l : Index B N0 ↦ (l.2, l.1))
  classical
  rcases isEmpty_or_nonempty (Index B N0) with he | he
  · let := he
    have hl (n : ℕ) : SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun l ↦ isEmptyElim l)
    have hs : (seed B N0).oscillation = 0 := by
      funext n x i
      simp [seed, bandSeed, LabelSumBounds.fieldSum, hl]
    have ht : SelectedPrimaryCovariance.tangentSum B N0 = 0 := by
      funext n x i
      simp [SelectedPrimaryCovariance.tangentSum, hl]
    have hz (alpha : ℝ) : MeanClass strip alpha (0 : ScalarField Point) :=
      MemClass.zero (fun _ x hx ↦ strip.zeta_nonneg x hx)
    constructor
    · intro i j
      apply MeanIncrementBounds.class_congr (hz 1)
      intro n x _
      simp [State.covariance, hs, bilinearCovariance, angularAverage]
    · intro i j
      apply MeanIncrementBounds.class_congr (hz (3 / 2 - ChartScales.kappa))
      intro n x _
      simp [State.covariance, hs, SelectedPrimaryCovariance.tangentCovariance, ht,
        bilinearCovariance, angularAverage]
  · let := he
    exact AssembledPrimary.covariance_bounds SelectedPrimary.slots
      (SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0)
      (fun _ ↦ SelectedPrimaryCovariance.signedLabelOf)
      (fun _ ↦ SelectedPrimaryCovariance.signedLabelOf_injective.injOn)
      (fun _ l _ ↦ l.1.val.property.1)
      SelectedPrimaryCovariance.physicalWindow SelectedPrimaryCovariance.physicalWindow_continuousOn
      SelectedPrimaryCovariance.absoluteAuxiliary (pieces B N0) (baseError B) phase angularMode
      tangent_amplitude_uniform hc
      (fun l n x _ ↦ SelectedPrimaryBounds.fullEnvelope_nonneg (l.2, l.1) n (x, 0))
      (fun l n x _ ↦ SelectedPrimaryBounds.fullEnvelope_le_one (l.2, l.1) n (x, 0))
      angularMode_ne_zero tangent_amplitude_angle
      exact_amplitude_angle phase_split SelectedPrimaryCovariance.piece_support

end CovarianceInputs

/-! ## Primary mean data

The fixed base and the common index supply every field of the initialization estimates except
the primary covariance. -/

/-- The primary mean data required by `MovingInitialization` for the seed state on the standard
region with the common gauge. -/
noncomputable def PrimaryData (B N0 : ℕ) : Prop :=
  MovingInitialization.PrimaryMeanData
    (cL := AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4) (cR := 1)
    SelectedPrimary.standardRegion SelectedPrimary.commonGauge
    (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
    (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)) zero_lt_one
    (ChartScales.epsilon SelectedPrimary.h) BaseContextAssembly.slowScale
    (ChartScales.epsilon_pos SelectedPrimary.h)
    (ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
    BaseContextAssembly.one_le_slowScale (SelectedPrimary.commonContext B) (seed B N0)

/-- The primary mean data follow from the covariance class `M^1`, the gauge regularity and the
periodicity of each seed covariance entry. -/
private theorem primaryData_of_covariance (B N0 : ℕ)
    (hc : ∀ i j, MeanClass strip 1 ((seed B N0).covariance i j))
    (hr : ∀ i j, GaugeDebtIncrement.Regular SelectedPrimary.standardRegion
      SelectedPrimary.commonGauge.radial.inner SelectedPrimary.commonGauge.radial.outer
      ((seed B N0).covariance i j))
    (hp : ∀ i j n, PhysicalMeanDomain.PeriodicOn SelectedPrimary.standardRegion.carrier
      ((seed B N0).covariance i j n)) : PrimaryData B N0 := by
  have movingSupport_supportedGauge {coord a b : ℝ}
      (U : LocalSignedRequest.SlowRegion coord) {f : Point → ℝ}
      (hs : LocalSignedRequest.MovingSupport a b coord U.carrier f) :
      VariableGaugeMean.SupportedGauge a b (VariableGaugeMean.qLength coord) U.carrier f := by
    intro x hx hn
    have he := hs x hx hn
    have hl := VariableGaugeMean.qLength_pos U.coord_pos U.coord_lt_one (U.time_pos _ hx)
    change a ≤ x.1 / VariableGaugeMean.qLength coord x.2.1 ∧
      x.1 / VariableGaugeMean.qLength coord x.2.1 ≤ b at he
    exact ⟨by simpa only [mul_comm] using (le_div_iff₀ hl).mp he.1,
      by simpa only [mul_comm] using (div_le_iff₀ hl).mp he.2⟩
  have hs := CommonBaseContext.context_stress_properties SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B SelectedPrimary.standardRegion
    (CommonWindow.index SelectedPrimary.h)
  have hsc := CommonBaseContext.context_stress_classes SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B SelectedPrimary.profile.fullTrueCone
    SelectedPrimary.standardRegion (CommonWindow.index SelectedPrimary.h)
  refine {
    exponent_pos := ChartScales.radialExponent_pos _ SelectedPrimary.outgoing.data.h_pos.le
    gauge_length := SelectedPrimary.commonGauge_length
    operators := CommonBaseContext.context_operator_bounds SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B SelectedPrimary.standardRegion
      (CommonWindow.index_le_native SelectedPrimary.h)
    base := CommonBaseContext.context_base_bounds SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B SelectedPrimary.standardRegion
      (CommonWindow.index SelectedPrimary.h)
    localOperators := CommonBaseContext.context_operators_local SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B SelectedPrimary.standardRegion.carrier
      (CommonWindow.index SelectedPrimary.h)
    base_smooth := CommonBaseContext.context_base_smooth SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B SelectedPrimary.standardRegion
      (CommonWindow.index SelectedPrimary.h)
    profile := fun _ _ _ _ ↦ rfl
    mean_zero := rfl
    covariance := hc
    covariance_smooth := fun i j ↦ (hr i j).smooth
    covariance_periodic := hp
    covariance_support := fun i j ↦ (hr i j).supported
    theta := hsc.1
    axial := hsc.2
    theta_smooth := fun n ↦ (hs n).1.fst
    axial_smooth := fun n ↦ (hs n).1.snd
    theta_periodic := fun n ↦ (hs n).2.1
    axial_periodic := fun n ↦ (hs n).2.2.1
    theta_support := fun n ↦
      movingSupport_supportedGauge SelectedPrimary.standardRegion (hs n).2.2.2.1
    axial_support := fun n ↦
      movingSupport_supportedGauge SelectedPrimary.standardRegion (hs n).2.2.2.2 }

/-- From the primary mean data and the matched fluxes, the initialized state satisfies the
cumulative bounds, mean residual order `1/5`, defect order `1/5` and zero gauge masses. -/
private theorem initial_bounds_of_primaryData (B N0 : ℕ) (d : PrimaryData B N0)
    (htheta : MeanClass strip (3 / 2 - ChartScales.kappa)
      (StateMomentBalances.meanBar ((seed B N0).covariance 0 1) -
        StateMomentBalances.meanBar (SelectedPrimary.commonContext B).virtualTheta))
    (haxial : MeanClass strip (3 / 2 - ChartScales.kappa)
      (StateMomentBalances.meanBar ((seed B N0).covariance 0 2) -
        StateMomentBalances.meanBar (SelectedPrimary.commonContext B).virtualAxial)) :
    CumulativeBounds strip (initialized B N0) ∧
      MeanResidualBounds strip (1 / 5) (SelectedPrimary.commonContext B) (initialized B N0) ∧
      DefectBounds slowStrip (1 / 5) (SelectedPrimary.commonContext B) (initialized B N0) ∧
      GaugeMassPreservation.ZeroMassesOn SelectedPrimary.standardRegion.carrier
          (initialized B N0) := by
  have initialized_mean_bounds_of_rank (B N0 : ℕ) {sigma : ℝ}
      (htheta : MeanClass strip (1 + sigma)
        ((ranked B N0).thetaResidual (SelectedPrimary.commonContext B)))
      (haxial : MeanClass strip (1 + sigma) (fun n x ↦
        (ranked B N0).axialResidual (SelectedPrimary.commonContext B) n x -
          VariableGaugeMean.temporalAliasState SelectedPrimary.commonGauge SelectedPrimary.h
            (CommonWindow.index SelectedPrimary.h) (SelectedPrimary.commonContext B) (primary B N0)
            n (x, 0) 2)) :
      MeanResidualBounds strip sigma (SelectedPrimary.commonContext B) (initialized B N0) := by
    constructor
    · apply MeanIncrementBounds.class_congr htheta
      intro n x hx
      change (initialized B N0).meanGoodResidual (SelectedPrimary.commonContext B) n x 1 = _
      rw [initialized_meanGood B N0 n (BaseContextAssembly.nativeStrip_time
        SelectedPrimary.nominal SelectedPrimary.standardRegion hx) 1]
      simp [State.reducedMeanResidual, initialAlias, VariableGaugeMean.temporalAliasState,
        VariableGaugeMean.pressureAliasState, initialized, GaugeInitialization.initializedBands,
        GaugeInitialization.retainPressureAlias]
      rfl
    · apply MeanIncrementBounds.class_congr haxial
      intro n x hx
      change (initialized B N0).meanGoodResidual (SelectedPrimary.commonContext B) n x 2 = _
      rw [initialized_meanGood B N0 n (BaseContextAssembly.nativeStrip_time
        SelectedPrimary.nominal SelectedPrimary.standardRegion hx) 2]
      simp [State.reducedMeanResidual, initialAlias, VariableGaugeMean.pressureAliasState,
        initialized, GaugeInitialization.initializedBands, GaugeInitialization.retainPressureAlias]
      rfl
  unfold PrimaryData at d
  have ht := d.temporal_bounds SelectedPrimary.outgoing.data.h_pos.le
    (fun n ↦ le_max_right 1 (ChartScales.S n)) (CommonWindow.index SelectedPrimary.h)
    (CommonWindow.gap SelectedPrimary.h)
    (CommonWindow.native_le_index_add SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
    axial rfl (fun _ ↦ rfl) htheta haxial
  have hd := d.temporal_debt_bounds ht
  have hg := SelectedPrimary.rank_geometry SelectedPrimary.standardRegion B (temporal B N0)
    hd.smooth
  have hslow := CommonBaseContext.context_isSlow SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B SelectedPrimary.standardRegion.carrier
    (CommonWindow.index SelectedPrimary.h)
  have hr := d.rank_bounds ht SelectedPrimary.rankData hg
    (SelectedPrimary.rankData_parameters SelectedPrimary.standardRegion.carrier)
    SelectedPrimary.rankAmplitude_pos.ne' SelectedPrimary.active_left_before_rank
    SelectedPrimary.rank_before_active_right rfl hslow.2.1 hslow.2.2
  have hm := initialized_mean_bounds_of_rank B N0
    (hr.theta.mono_exponent
      (by norm_num [ChartScales.kappa] : (1 : ℝ) + 1 / 5 ≤ 3 / 2 - 2 * ChartScales.kappa))
    (hr.axial_residual.mono_exponent
      (by norm_num [ChartScales.kappa] : (1 : ℝ) + 1 / 5 ≤ 3 / 2 - 2 * ChartScales.kappa))
  exact ⟨⟨hr.cumulative.velocity, hr.cumulative.pressure⟩, hm, hr.defects,
    d.rank_zeroMasses ht SelectedPrimary.rankData hg⟩

/-! ## Unconditional bounds for the chosen family -/

/-- The seed covariance lies in `M^1` and differs from the tangent covariance by `M^{3/2 - κ}`. -/
theorem covariance_bounds (B N0 : ℕ) :
    (∀ i j, MeanClass strip 1 ((seed B N0).covariance i j)) ∧
      (∀ i j, MeanClass strip (3 / 2 - ChartScales.kappa)
        ((seed B N0).covariance i j - SelectedPrimaryCovariance.tangentCovariance B N0 i j)) := by
  have curl_amplitude_uniform {B N0 : ℕ} :
      LabelSumBounds.UniformWaveClass strip envelope (1 - ChartScales.kappa)
        (fun l : Index B N0 ↦ fun n x ↦
          ((pieces B N0 l).coefficients.withCutoff (pieces B N0 l).cutoff).curlCorrection
            (pieces B N0 l).strip (pieces B N0 l).directions n (x, 0)) := by
    have hh := SelectedPrimaryBounds.chart_curl_uniform (B := B) (N0 := N0)
    change LabelSumBounds.UniformClass (HarmonicWaveInteraction.productStrip strip)
      (fun l n x ↦ Real.sqrt (strip.zeta x.1) * SelectedPrimaryBounds.meanEnvelope l n x.1)
      (1 - ChartScales.kappa) _ at hh
    have hr : LabelSumBounds.UniformWaveClass strip SelectedPrimaryBounds.meanEnvelope
        (1 - ChartScales.kappa)
        (fun l : SelectedPrimaryBounds.SignedLabel B N0 ↦ fun n x ↦
          ((SelectedPrimary.chartCoefficients l.1 l.2).withCutoff
            (SelectedPrimary.chartCutoff l.1 l.2)).curlCorrection
            (HarmonicWaveInteraction.productStrip strip)
            (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)) n (x, 0)) :=
      UniformBlockBounds.uniform_slice hh
    exact hr.reindex (fun l : Index B N0 ↦ (l.2, l.1))
  exact covariance_bounds_of_curl B N0 curl_amplitude_uniform

/-- The primary mean data hold for the chosen primary family and fixed base. -/
theorem primary_mean_data (B N0 : ℕ) : PrimaryData B N0 :=
  primaryData_of_covariance B N0 (covariance_bounds B N0).1
    (seed_covariance_regular B N0) (SelectedInitialCoherence.seed_covariance_periodic B N0)

/-- Before any mean update, the radial pressure gradient `g_r`, the mean pressure and both
tangential residuals of the primary state lie in `M^{1 - κ}`, and the primary state satisfies the
cumulative bounds. These are the exponents `1 - κ_s` in the proof of Proposition 9.5. -/
theorem primary_bounds (B N0 : ℕ) :
    MeanClass strip (1 - ChartScales.kappa) ((primary B N0).gr (SelectedPrimary.commonContext B)) ∧
      MeanClass strip (1 - ChartScales.kappa) (primary B N0).pressure ∧
      MeanClass strip (1 - ChartScales.kappa)
        ((primary B N0).thetaResidual (SelectedPrimary.commonContext B)) ∧
      MeanClass strip (1 - ChartScales.kappa)
        ((primary B N0).axialResidual (SelectedPrimary.commonContext B)) ∧
      CumulativeBounds strip (primary B N0) := by
  have d := primary_mean_data B N0
  unfold PrimaryData at d
  exact MovingInitialization.zeroMean_reconstructed_bounds
    (cL := AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4) (cR := 1)
    SelectedPrimary.standardRegion SelectedPrimary.commonGauge
    (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal) d.exponent_pos
    (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)) zero_lt_one
    (ChartScales.epsilon SelectedPrimary.h) BaseContextAssembly.slowScale
    (ChartScales.epsilon_pos SelectedPrimary.h)
    (ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
    BaseContextAssembly.one_le_slowScale d.gauge_length (SelectedPrimary.commonContext B)
    (seed B N0) d.operators d.localOperators d.mean_zero d.covariance d.covariance_smooth
    d.covariance_support d.theta d.axial

/-- The auxiliary means of the seed tangential fluxes match the virtual fluxes up to `M^{3/2 - κ}`.
This is the cancellation of the order-zero auxiliary stress in (9.11). -/
private theorem matched_fluxes (B N0 : ℕ) :
    MeanClass strip (3 / 2 - ChartScales.kappa)
      (StateMomentBalances.meanBar ((seed B N0).covariance 0 1) -
        StateMomentBalances.meanBar (SelectedPrimary.commonContext B).virtualTheta) ∧
    MeanClass strip (3 / 2 - ChartScales.kappa)
      (StateMomentBalances.meanBar ((seed B N0).covariance 0 2) -
        StateMomentBalances.meanBar (SelectedPrimary.commonContext B).virtualAxial) := by
  have meanBar_mem {alpha : ℝ} {f : ScalarField Point}
      (hf : MeanIncrementBounds.SmoothOn
        (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier) f)
      (hclass : MeanClass strip alpha f) :
      MeanClass strip alpha (StateMomentBalances.meanBar f) :=
    LocalSignedRequest.meanClass_liftedTorusAverage SelectedPrimary.standardRegion
      (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
      (AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4) 1
      (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
      (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)) zero_lt_one
      (ChartScales.epsilon SelectedPrimary.h) BaseContextAssembly.slowScale
      (ChartScales.epsilon_pos SelectedPrimary.h)
      (ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
      BaseContextAssembly.one_le_slowScale hf hclass
  have hU := PhysicalMeanDomain.slowDomain_open SelectedPrimary.standardRegion.isOpen
  have hr (i j : Fin 3) : MeanIncrementBounds.SmoothOn
      (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier)
      ((seed B N0).covariance i j) :=
    WaveStateRegularity.bilinearCovariance_smooth hU (seed_smooth B N0) (seed_smooth B N0) i j
  have ht (i j : Fin 3) : MeanIncrementBounds.SmoothOn
      (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier)
      (SelectedPrimaryCovariance.tangentCovariance B N0 i j) :=
    WaveStateRegularity.bilinearCovariance_smooth hU (tangent_angularSmooth B N0)
      (tangent_angularSmooth B N0) i j
  have hm := SelectedPrimaryCovariance.tangent_virtual_bar_meanClass B N0
  have hk (k : Fin 3) (v : ScalarField Point) (hv : MeanClass strip 2
      (StateMomentBalances.meanBar (SelectedPrimaryCovariance.tangentCovariance B N0 0 k) -
        StateMomentBalances.meanBar v)) :
      MeanClass strip (3 / 2 - ChartScales.kappa)
        (StateMomentBalances.meanBar ((seed B N0).covariance 0 k) -
          StateMomentBalances.meanBar v) := by
    apply MeanIncrementBounds.class_congr ((meanBar_mem ((hr 0 k).sub (ht 0 k))
      ((covariance_bounds B N0).2 0 k)).add
      (hv.mono_exponent (by norm_num [ChartScales.kappa] : 3 / 2 - ChartScales.kappa ≤ (2 : ℝ))))
    intro n x hx
    have he := SignedMeanGain.meanBar_sub_on (hr 0 k) (ht 0 k) n
      ((BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
        SelectedPrimary.standardRegion x).mp hx).1
    change _ = StateMomentBalances.meanBar
      ((seed B N0).covariance 0 k - SelectedPrimaryCovariance.tangentCovariance B N0 0 k) n x + _
    rw [he]
    simp only [Pi.sub_apply]
    ring
  exact ⟨hk 1 _ hm.1, hk 2 _ hm.2⟩

/-- Bounds on the state after the temporal mean update (8.20). -/
theorem temporal_bounds (B N0 : ℕ) :
    MovingInitialization.TemporalStateBounds
      (cL := AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4) (cR := 1)
      SelectedPrimary.standardRegion SelectedPrimary.commonGauge
      (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
      (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)) zero_lt_one
      (ChartScales.epsilon SelectedPrimary.h) BaseContextAssembly.slowScale
      (ChartScales.epsilon_pos SelectedPrimary.h)
      (ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
      BaseContextAssembly.one_le_slowScale SelectedPrimary.h (CommonWindow.index SelectedPrimary.h)
      axial (SelectedPrimary.commonContext B) (seed B N0) := by
  have d := primary_mean_data B N0
  unfold PrimaryData at d
  exact d.temporal_bounds SelectedPrimary.outgoing.data.h_pos.le
    (fun n ↦ le_max_right 1 (ChartScales.S n)) (CommonWindow.index SelectedPrimary.h)
    (CommonWindow.gap SelectedPrimary.h)
    (CommonWindow.native_le_index_add SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
    axial rfl (fun _ ↦ rfl) (matched_fluxes B N0).1 (matched_fluxes B N0).2

/-- Bounds on the state after the five-equation rank correction (8.25). -/
theorem rank_bounds (B N0 : ℕ) :
    MovingInitialization.InitialRankBounds
      (cL := AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4) (cR := 1)
      SelectedPrimary.standardRegion SelectedPrimary.commonGauge
      (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal)
      (div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)) zero_lt_one
      (ChartScales.epsilon SelectedPrimary.h) BaseContextAssembly.slowScale
      (ChartScales.epsilon_pos SelectedPrimary.h)
      (ChartScales.epsilon_le_one SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le)
      BaseContextAssembly.one_le_slowScale SelectedPrimary.rankData SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h) axial (SelectedPrimary.commonContext B)
      (seed B N0) := by
  have d := primary_mean_data B N0
  unfold PrimaryData at d
  have ht := temporal_bounds B N0
  have hg := SelectedPrimary.rank_geometry SelectedPrimary.standardRegion B (temporal B N0)
    (d.temporal_debt_bounds ht).smooth
  have hslow := CommonBaseContext.context_isSlow SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B SelectedPrimary.standardRegion.carrier
    (CommonWindow.index SelectedPrimary.h)
  exact d.rank_bounds ht SelectedPrimary.rankData hg
    (SelectedPrimary.rankData_parameters SelectedPrimary.standardRegion.carrier)
    SelectedPrimary.rankAmplitude_pos.ne' SelectedPrimary.active_left_before_rank
    SelectedPrimary.rank_before_active_right rfl hslow.2.1 hslow.2.2

/-- The initialized state satisfies the cumulative bounds, mean residual order `1/5`, defect order
`1/5` and zero gauge masses, with both aliases retained in the residual. -/
private theorem initial_bounds (B N0 : ℕ) :
    CumulativeBounds strip (initialized B N0) ∧
      MeanResidualBounds strip (1 / 5) (SelectedPrimary.commonContext B) (initialized B N0) ∧
      DefectBounds slowStrip (1 / 5) (SelectedPrimary.commonContext B) (initialized B N0) ∧
      GaugeMassPreservation.ZeroMassesOn SelectedPrimary.standardRegion.carrier
          (initialized B N0) :=
  initial_bounds_of_primaryData B N0 (primary_mean_data B N0)
    (matched_fluxes B N0).1 (matched_fluxes B N0).2

/-- The cumulative bounds of the initialized state. -/
theorem initial_cumulative_bounds (B N0 : ℕ) : CumulativeBounds strip (initialized B N0) :=
  (initial_bounds B N0).1

/-- The mean residual bounds of order `1/5` for the initialized state. -/
theorem initial_mean_bounds (B N0 : ℕ) :
    MeanResidualBounds strip (1 / 5) (SelectedPrimary.commonContext B) (initialized B N0) :=
  (initial_bounds B N0).2.1

/-- The defect bounds of order `1/5` for the initialized state. -/
theorem initial_debt_bounds (B N0 : ℕ) :
    DefectBounds slowStrip (1 / 5) (SelectedPrimary.commonContext B) (initialized B N0) :=
  (initial_bounds B N0).2.2.1

/-- The initialized state has zero gauge masses on the standard region. -/
theorem initial_zeroMasses (B N0 : ℕ) :
    GaugeMassPreservation.ZeroMassesOn SelectedPrimary.standardRegion.carrier (initialized B N0) :=
  (initial_bounds B N0).2.2.2

end NavierStokes.SelectedInitialMean
