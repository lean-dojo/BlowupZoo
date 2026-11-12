/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Initial.Initialization
import NavierStokes.Original.Actual.Signed.Native.Bounds.StageControls
import NavierStokes.Original.Actual.Signed.Native.PeriodizedRealization
import NavierStokes.Original.Iteration.Cycle.State.Coherence
import CAS.ExactTactic

/-!
# Chart coherence of the signed correction

The signed correction is defined band by band. The definitions on two bands `n` and `m` agree
after the chart change `chart n m k`, where `k` is the index shift with
`CommonWindow.index h n + k = CommonWindow.index h m`. The current-state request is first
transported along whole radial and free-fast fibers (`fullRequest_transport`). The signed
quotient of Lemma 7.4, its homogeneous pressure, the native cutoff, the periodized amplitude and
the curl correction then transform with explicit band weights. This is the chart compatibility
of Section 8.7 of the paper, specialized to the signed waves of Section 7. The power identity
behind the fast clock weight is closed by SymLean's `cas` tactic.

## Main definitions

* `chart`: the band chart change from `n` to `m` with index shift `k`.
* `coefficientWeight`, `phaseWeight`, `clockWeight`: the band weights of the transport laws.

## Main results

* `fullRequest_transport`: the request transforms along the chart change.
* `corrected_amplitude_transport`: the curl-corrected amplitude transforms with the velocity
  scale.
* `exactBlock_velocity_transport`, `exactBlock_pressure_transport`: the exact signed blocks
  transform with the velocity scale and its square.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 8.7: the agreement between charts, through (8.4), (8.23) and Lemma 6.2; (7.35) and (7.36):
  the signed amplitudes, consistent across overlapping charts.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedSignedStageControls (SignedLabel)

noncomputable section

namespace NavierStokes.SelectedSignedCoherence

open Set Function Filter HarmonicCalculus WeightedClasses
open CorrectionInitialization CorrectionInitialization.SelectedPrimary GaugeStateCoherence
open scoped ContDiff Topology BigOperators InnerProductSpace

/-- A point of the free lift together with the angle coordinate. -/
abbrev FullPoint := Point × ℝ

variable {B N0 : ℕ}

/-- The product strip on `Point × ℝ`: the geometry strip extended by the angle coordinate. -/
noncomputable def fullStrip : StripData FullPoint :=
  HarmonicWaveInteraction.productStrip SelectedInitialization.geometry.strip

/-- The current-state request on band `n`, the covariance target that the signed waves of
Proposition 7.6 must produce. -/
noncomputable def request (B : ℕ) (u : CorrectionState.State Point) :
    ℕ → FullPoint → Vec2 :=
  LocalSignedRequest.fullRequest SelectedInitialization.geometry.strip
    SelectedInitialization.geometry.patch SelectedInitialization.geometry.coord (commonContext B) u

/-- The periodized copy data of the signed wave with label `l` for the request of state `u`. -/
noncomputable def copies (l : SignedLabel B N0) (u : CorrectionState.State Point) :
    PeriodizedWaveBounds.CopyData FullPoint TorusInverse.Frequency :=
  (SelectedSignedStageControls.parameters l).copyData SelectedInitialization.geometry.strip
      (request B u)

/-- The band chart change from `n` to `m` with index shift `k`, acting on the spatial point and
leaving the angle fixed. -/
noncomputable def chart (n m k : ℕ) : FullPoint ≃L[ℝ] FullPoint where
  toFun x := (bandChartEquiv h n m k x.1, x.2)
  invFun x := ((bandChartEquiv h n m k).symm x.1, x.2)
  left_inv x := Prod.ext ((bandChartEquiv h n m k).symm_apply_apply x.1) rfl
  right_inv x := Prod.ext ((bandChartEquiv h n m k).apply_symm_apply x.1) rfl
  map_add' x y := Prod.ext (map_add (bandChartEquiv h n m k) x.1 y.1) rfl
  map_smul' a x := Prod.ext (map_smul (bandChartEquiv h n m k) a x.1) rfl
  continuous_toFun :=
      ((bandChartEquiv h n m k).continuous.comp continuous_fst).prodMk continuous_snd
  continuous_invFun :=
      ((bandChartEquiv h n m k).symm.continuous.comp continuous_fst).prodMk continuous_snd

/-- The band chart acts on the spatial point and leaves time fixed. -/
@[simp] theorem chart_apply (n m k : ℕ) (x : FullPoint) :
    chart n m k x = (bandChartEquiv h n m k x.1, x.2) := rfl

/-- Weight relating signed coefficients on bands `n` and `m`. It is the ratio of the amplitude
scales `ChartScales.epsilon` corrected by the velocity scale. -/
noncomputable def coefficientWeight (n m : ℕ) : ℝ :=
  PhysicalSignedWave.coefficientScale (ChartScales.epsilon h n) (ChartScales.epsilon h m)
    (bandVelocityScale h n m)

/-- Weight relating the phases on bands `n` and `m`: the ratio of the two carrier frequencies. -/
noncomputable def phaseWeight (n m : ℕ) : ℝ :=
  (ChartScales.carrier h m : ℝ) / (ChartScales.carrier h n : ℝ)

/-- Weight relating the fast clocks on bands `n` and `m`. -/
noncomputable def clockWeight (n m : ℕ) : ℝ :=
  PhysicalParticularWave.clockWeight h (ChartScales.Q n) (ChartScales.Q m)

/-- The particular-wave velocity weight between two bands is `bandVelocityScale`. -/
theorem velocityWeight_eq (n m : ℕ) :
    PhysicalParticularWave.velocityWeight h (ChartScales.Q n) (ChartScales.Q m) =
      bandVelocityScale h n m :=
  PhysicalSignedWave.ratioPower_eq_div_rpow (ChartScales.Q_pos n) (ChartScales.Q_pos m) _

/-- The square-root ratio of the band scales is `bandScale`. -/
theorem radiusWeight_eq (n m : ℕ) :
    PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q m) (1 / 2) =
      bandScale n m :=
  PhysicalSignedWave.ratioPower_eq_div_rpow (ChartScales.Q_pos n) (ChartScales.Q_pos m) _

/-- The band velocity scale is positive. -/
private theorem velocity_pos (n m : ℕ) : 0 < bandVelocityScale h n m :=
  Real.rpow_pos_of_pos (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) _

/-- The carrier frequency of every band is positive. -/
theorem carrier_pos (n : ℕ) : 0 < (ChartScales.carrier h n : ℝ) :=
  Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h n)

/-- The phase weight never vanishes. -/
theorem phaseWeight_ne (n m : ℕ) : phaseWeight n m ≠ 0 :=
  div_ne_zero (carrier_pos m).ne' (carrier_pos n).ne'

/-- The phase weight carries the carrier frequency of band `n` to that of band `m`. -/
theorem carrier_phaseWeight (n m : ℕ) :
    (ChartScales.carrier h n : ℝ) * phaseWeight n m = ChartScales.carrier h m := by
  unfold phaseWeight
  exact mul_div_cancel₀ _ (carrier_pos n).ne'

/-- Square roots of the band scales differ by the factor `bandScale n m`. -/
private theorem sqrt_scale (n m : ℕ) :
    Real.sqrt (ChartScales.Q n) = bandScale n m * Real.sqrt (ChartScales.Q m) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_comm]
  exact (ChartScales.Q_rpow_mul_div_rpow n m (1 / 2)).symm

/-- The slow coordinate change of the signed wave is the slow band equivalence. -/
private theorem slowChange_eq (n m : ℕ) :
    PhysicalSignedWave.slowChange h (ChartScales.Q n) (ChartScales.Q m) =
      (bandSlowEquiv h n m).toContinuousLinearMap := by
  ext <;> simp [PhysicalSignedWave.slowChange, bandSlowEquiv_apply,
    PhysicalSignedWave.ratioPower_eq_div_rpow (ChartScales.Q_pos n) (ChartScales.Q_pos m)]

/-- The request chart of the signed wave is the band chart equivalence. -/
private theorem requestChart_eq (n m k : ℕ) :
    PhysicalSignedWave.requestChart h (ChartScales.Q_pos n) (ChartScales.Q_pos m) k =
      bandChartEquiv h n m k := by
  apply ContinuousLinearEquiv.toLinearEquiv_injective
  apply LinearEquiv.ext
  intro x
  change PhysicalSignedWave.requestChart h (ChartScales.Q_pos n) (ChartScales.Q_pos m) k x =
    bandChartEquiv h n m k x
  simp only [PhysicalSignedWave.requestChart_apply, bandChartEquiv_apply,
    radiusWeight_eq, slowChange_eq, ContinuousLinearEquiv.coe_coe]

/-- The chart change preserves absolute coordinates when the index shift matches. -/
theorem chart_absolute (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : FullPoint) :
    SelectedPrimaryCoherence.absoluteChart m (chart n m k x) =
      SelectedPrimaryCoherence.absoluteChart n x :=
  Prod.ext (SelectedPrimaryCoherence.toAbsolute_bandChart n m k hi x.1) rfl

/-- The native point of a signed label is invariant under the chart change. -/
private theorem nativePoint_transport (l : SignedLabel B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (copy : TorusInverse.Frequency) (x : FullPoint) :
    SelectedSignedStageControls.nativePoint l n copy x =
      SelectedSignedStageControls.nativePoint l m copy (chart n m k x) := by
  simp only [SelectedSignedStageControls.nativePoint, chart_apply,
    SelectedPrimaryCoherence.toAbsolute_bandChart n m k hi]

/-- The chart change scales the radius by `bandScale n m`. -/
theorem chart_radius (n m k : ℕ) (x : FullPoint) :
    (chart n m k x).1.1 = bandScale n m * x.1.1 := rfl

/-- The radial direction field transforms with the factor `bandScale n m`. -/
private theorem chart_radial (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : FullPoint) :
    chart n m k ((SelectedSignedStageControls.directions B).radialField n x) =
      bandScale n m • (SelectedSignedStageControls.directions B).radialField m (chart n m k x) := by
  apply (SelectedPrimaryCoherence.absoluteChart m).injective
  rw [chart_absolute n m k hi, map_smul]
  change SelectedPrimaryCoherence.absoluteChart n
      ((PrimaryResidualClass.directions (commonContext B)).radialField n x) =
    bandScale n m • SelectedPrimaryCoherence.absoluteChart m
      ((PrimaryResidualClass.directions (commonContext B)).radialField m (chart n m k x))
  rw [SelectedPrimaryCoherence.absoluteChart_radial, SelectedPrimaryCoherence.absoluteChart_radial,
    chart_absolute n m k hi, smul_smul, ← sqrt_scale]

/-- The angular direction is fixed by the chart change. -/
private theorem chart_angular (n m k : ℕ)
    (_x : FullPoint) :
    chart n m k (SelectedSignedStageControls.directions B).angular =
      (SelectedSignedStageControls.directions B).angular := by
  change (bandChartEquiv h n m k (0 : Point), (1 : ℝ)) = (0, 1)
  rw [map_zero]

/-- The axial direction field transforms with the factor `bandScale n m`. -/
private theorem chart_axial (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : FullPoint) :
    chart n m k ((SelectedSignedStageControls.directions B).axialField fullStrip n x) =
      bandScale n m •
        (SelectedSignedStageControls.directions B).axialField fullStrip m (chart n m k x) := by
  apply (SelectedPrimaryCoherence.absoluteChart m).injective
  rw [chart_absolute n m k hi, map_smul]
  change SelectedPrimaryCoherence.absoluteChart n
      ((PrimaryResidualClass.directions (commonContext B)).axialField
        (HarmonicWaveInteraction.productStrip
            (BaseContextAssembly.nativeStrip nominal standardRegion)) n x) =
    bandScale n m • SelectedPrimaryCoherence.absoluteChart m
      ((PrimaryResidualClass.directions (commonContext B)).axialField
        (HarmonicWaveInteraction.productStrip
            (BaseContextAssembly.nativeStrip nominal standardRegion)) m (chart n m k x))
  rw [SelectedPrimaryCoherence.absoluteChart_axial, SelectedPrimaryCoherence.absoluteChart_axial,
    chart_absolute n m k hi, smul_smul, ← sqrt_scale]

/-- The clock weight factors as velocity scale times radius scale. -/
theorem clockWeight_eq (n m : ℕ) :
    clockWeight n m = bandVelocityScale h n m * bandScale n m := by
  rw [← velocityWeight_eq, ← radiusWeight_eq]
  exact (PhysicalParticularWave.ratioPower_mul (ChartScales.Q_pos n) (ChartScales.Q_pos m)
    (CoordinateAlgebra.A h) (1 / 2)).symm

/-- The fast clock scales `Q ^ (1 + h)` of two bands differ by `clockWeight n m`. -/
private theorem clockWeight_fast (n m : ℕ) :
    ChartScales.Q n ^ (1 + h) = clockWeight n m * ChartScales.Q m ^ (1 + h) := by
  unfold clockWeight PhysicalParticularWave.clockWeight PhysicalParticularWave.ratioPower
    CoordinateAlgebra.A
  cas using ChartScales.Q_pos m

/-- The fast direction field transforms with the factor `clockWeight n m`. -/
theorem chart_fast (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : FullPoint) :
    chart n m k ((SelectedSignedStageControls.directions B).fastField n x) =
      clockWeight n m • (SelectedSignedStageControls.directions B).fastField m (chart n m k x) := by
  apply (SelectedPrimaryCoherence.absoluteChart m).injective
  rw [chart_absolute n m k hi, map_smul]
  change SelectedPrimaryCoherence.absoluteChart n
      ((PrimaryResidualClass.directions (commonContext B)).fastField n x) =
    clockWeight n m • SelectedPrimaryCoherence.absoluteChart m
      ((PrimaryResidualClass.directions (commonContext B)).fastField m (chart n m k x))
  rw [SelectedPrimaryCoherence.absoluteChart_fast, SelectedPrimaryCoherence.absoluteChart_fast,
    chart_absolute n m k hi, smul_smul, ← clockWeight_fast]

/-- Band ratios of `ratioPower` compose through an intermediate band. -/
private theorem ratioPower_comp (n m r : ℕ) (a : ℝ) :
    PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q r) a =
      PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q m) a *
      PhysicalParticularWave.ratioPower (ChartScales.Q m) (ChartScales.Q r) a :=
  (div_mul_div_cancel₀ (Real.rpow_pos_of_pos (ChartScales.Q_pos m) a).ne').symm

/-- The coefficient scale of a signed label factors through the coefficient weight. -/
private theorem coefficientScale_comp (l : SignedLabel B N0) (n m : ℕ) :
    SelectedSignedStageControls.coefficientScale l n =
      coefficientWeight n m * SelectedSignedStageControls.coefficientScale l m := by
  unfold SelectedSignedStageControls.coefficientScale coefficientWeight
      PhysicalSignedWave.coefficientScale
  rw [← velocityWeight_eq]
  change (PhysicalParticularWave.ratioPower (ChartScales.Q n)
      (ChartScales.Q (BaseChartJets.cellBand l.1))
      (CoordinateAlgebra.A h) * _ / _) = _
  rw [ratioPower_comp n m (BaseChartJets.cellBand l.1)]
  unfold PhysicalParticularWave.velocityWeight
  have := Real.sqrt_pos.mpr (ChartScales.epsilon_pos h n)
  have := Real.sqrt_pos.mpr (ChartScales.epsilon_pos h m)
  field_simp

/-- The normal scale of a signed label factors through the phase and radius weights. -/
private theorem normalScale_comp (l : SignedLabel B N0) (n m : ℕ) :
    SelectedSignedStageControls.normalScale l n =
      (phaseWeight n m * bandScale n m) * SelectedSignedStageControls.normalScale l m := by
  unfold SelectedSignedStageControls.normalScale PhysicalParticularWave.normalWeight phaseWeight
  rw [← radiusWeight_eq, ratioPower_comp n m (BaseChartJets.cellBand l.1)]
  field_simp [(carrier_pos n).ne', (carrier_pos m).ne']

/-- The clock scale of a signed label factors through the clock weight. -/
private theorem clockScale_comp (l : SignedLabel B N0) (n m : ℕ) :
    SelectedSignedStageControls.clockScale l n =
      clockWeight n m * SelectedSignedStageControls.clockScale l m :=
  ratioPower_comp n m (BaseChartJets.cellBand l.1) (CoordinateAlgebra.A h + 1 / 2)

/-- The signed target transforms with the square of the coefficient weight. -/
private theorem target_transport (l : SignedLabel B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (copy : TorusInverse.Frequency) (x : FullPoint) :
    SelectedSignedStageControls.target l copy n x = coefficientWeight n m ^ 2 •
      SelectedSignedStageControls.target l copy m (chart n m k x) := by
  unfold SelectedSignedStageControls.target
  rw [nativePoint_transport l n m k hi, coefficientScale_comp l n m, mul_pow, smul_smul]

/-- The native cutoff is invariant under the chart change. -/
theorem cutoff_transport (l : SignedLabel B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (copy : TorusInverse.Frequency) (x : FullPoint) :
    SelectedSignedStageControls.cutoff l copy n x =
      SelectedSignedStageControls.cutoff l copy m (chart n m k x) := by
  unfold SelectedSignedStageControls.cutoff
  rw [nativePoint_transport l n m k hi]

/-- The phase of a signed label transforms with the phase weight. -/
private theorem phase_transport (l : SignedLabel B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) :
    (chartCoefficients l.2 l.1).phase n = fun x ↦
      phaseWeight n m * (chartCoefficients l.2 l.1).phase m (chart n m k x) := by
  funext x
  rw [SelectedPrimaryCoherence.phase_representation, SelectedPrimaryCoherence.phase_representation]
  simp only [chart_absolute n m k hi, phaseWeight]
  field_simp [(carrier_pos n).ne', (carrier_pos m).ne']

/-- The carrier phase `frequency * phase` is invariant under the chart change. -/
theorem carrier_transport (l : SignedLabel B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : FullPoint) :
    (chartCoefficients l.2 l.1).frequency n * (chartCoefficients l.2 l.1).phase n x =
      (chartCoefficients l.2 l.1).frequency m *
        (chartCoefficients l.2 l.1).phase m (chart n m k x) := by
  rw [chartCoefficients_phase, chartCoefficients_phase]
  exact congrArg (absolutePhase l.2 l.1) (chart_absolute n m k hi x).symm

/-- The phase normal transforms with the phase weight times the radius weight. -/
theorem normal_transport (l : SignedLabel B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : FullPoint) :
    (chartCoefficients l.2 l.1).normal fullStrip (SelectedSignedStageControls.directions B) n x =
      (phaseWeight n m * bandScale n m) •
        (chartCoefficients l.2 l.1).normal fullStrip (SelectedSignedStageControls.directions B) m
          (chart n m k x) := by
  unfold LinearWaveBounds.WaveCoefficients.normal
  rw [phase_transport l n m k hi]
  exact SelectedPrimaryCoherence.phaseNormal_equiv (chart n m k) (bandScale_pos n m).ne'
    (fun x ↦ x.1.1) (fun x ↦ x.1.1) _ _ _ _ _ _ (chart_radius n m k)
    (chart_radial n m k hi) (chart_angular n m k) (chart_axial n m k hi) _ _ x

/-- The normal motion transforms with the normal weight times the clock weight. -/
private theorem normalMotion_transport (l : SignedLabel B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (copy : TorusInverse.Frequency) (x : FullPoint) :
    SelectedSignedStageControls.normalMotion l copy n x =
      ((phaseWeight n m * bandScale n m) * clockWeight n m) •
        SelectedSignedStageControls.normalMotion l copy m (chart n m k x) := by
  unfold SelectedSignedStageControls.normalMotion
  rw [normalScale_comp l n m, clockScale_comp l n m, nativePoint_transport l n m k hi, smul_smul]
  congr 1
  ring

/-- The fast action transforms with the clock weight. -/
private theorem action_transport (l : SignedLabel B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (copy : TorusInverse.Frequency) (x : FullPoint) :
    SelectedSignedStageControls.action l copy n x =
      clockWeight n m • SelectedSignedStageControls.action l copy m (chart n m k x) := by
  unfold SelectedSignedStageControls.action
  rw [clockScale_comp l n m, nativePoint_transport l n m k hi, smul_smul]

/-! ## The request follows from the incoming state on all integration fibers. -/

/-- Request transport: on the slow overlap, the request on band `n` is the request on band `m` at
the transported point, scaled by the square of the coefficient weight. The hypothesis `HS` is the
coherence of the incoming state on the overlap. -/
theorem fullRequest_transport (u : CorrectionState.State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
      (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u).pressure = u.pressure)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HS : PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m)
    (x : FullPoint) (hx : x.1.2.1 ∈ SelectedInitialCoherence.overlap n m) :
    request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x) := by
  have H' : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.gauge.radial.inner
          SelectedInitialization.geometry.gauge.radial.outer
      (commonContext B) u := by
    simpa only [SelectedInitialization.geometry.inner_eq,
        SelectedInitialization.geometry.outer_eq] using H
  have htheta :=
      H.theta SelectedInitialization.geometry.patch.a_pos
      SelectedInitialization.geometry.patch.a_lt_b
  have hz := H'.axial_reconstructed SelectedInitialization.geometry.inner_pos
    SelectedInitialization.geometry.exponent_pos SelectedInitialization.geometry.length_eq hfixed
  have ht : 0 < x.1.2.1.1 := standardRegion.time_pos x.1.2.1 hx.1
  have HC := SelectedInitialCoherence.context_band B
    (V := SelectedInitialCoherence.overlap n m) (fun t ht ↦ standardRegion.time_pos t ht.1) n m
        k hi
  have he := PhysicalSignedWave.fullRequest_of_state
    SelectedInitialization.geometry.strip SelectedInitialization.geometry.strip
        SelectedInitialization.geometry.patch
    outgoing.data.h_pos outgoing.data.h_lt_half (ChartScales.Q_pos n) (ChartScales.Q_pos m)
    (commonContext B) (commonContext B) u u n m k
    ((SelectedInitialCoherence.overlap_open n m).preimage (continuous_fst.comp continuous_snd))
    (by simp only [requestChart_eq, velocityWeight_eq, radiusWeight_eq]; exact HS)
    (by simp only [requestChart_eq, velocityWeight_eq, radiusWeight_eq]; exact HC)
    x.1.2.1 ht (fun _ _ ↦ hx) standardRegion.isOpen
    (by simp only [slowChange_eq, ContinuousLinearEquiv.coe_coe]; exact hx.2)
    (htheta.smooth m) (hz.smooth m) (htheta.periodic m) (hz.periodic m) x.1.1 x.1.2.2 x.2
  simp only [velocityWeight_eq, requestChart_eq] at he
  exact he

/-! ## The signed quotient and homogeneous pressure -/

/-- The signed quotient of Lemma 7.4 transforms with the velocity scale once the request does. -/
private theorem signedVector_of_request (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (copy : TorusInverse.Frequency) (x : FullPoint)
    (hR : request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x)) :
    SignedWaveUpdate.signedVector fullStrip (SelectedSignedStageControls.matrix l copy)
      (SelectedSignedStageControls.target l copy) (request B u)
        (SelectedSignedStageControls.mask l copy)
      (SelectedSignedStageControls.fundamental l copy) l.2 n x =
    bandVelocityScale h n m •
      SignedWaveUpdate.signedVector fullStrip (SelectedSignedStageControls.matrix l copy)
        (SelectedSignedStageControls.target l copy) (request B u)
          (SelectedSignedStageControls.mask l copy)
        (SelectedSignedStageControls.fundamental l copy) l.2 m (chart n m k x) := by
  apply PhysicalSignedWave.signedVector_transport fullStrip fullStrip
    (SelectedSignedStageControls.matrix l copy) (SelectedSignedStageControls.matrix l copy)
    (SelectedSignedStageControls.target l copy) (request B u)
    (SelectedSignedStageControls.target l copy) (request B u)
    (SelectedSignedStageControls.mask l copy) (SelectedSignedStageControls.mask l copy)
    (SelectedSignedStageControls.fundamental l copy)
        (SelectedSignedStageControls.fundamental l copy)
    n m x (chart n m k x) (velocity_pos n m)
  · simp only [SelectedSignedStageControls.matrix, nativePoint_transport l n m k hi]
  · exact target_transport l n m k hi copy x
  · exact hR
  · simp only [SelectedSignedStageControls.mask, nativePoint_transport l n m k hi]
  · simp only [SelectedSignedStageControls.fundamental, nativePoint_transport l n m k hi]

/-- The raw periodized amplitude transforms with the velocity scale once the request does. -/
theorem raw_amplitude_of_request (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (copy : TorusInverse.Frequency) (x : FullPoint)
    (hR : request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x)) :
    (copies l u).amplitude n copy x =
      bandVelocityScale h n m • (copies l u).amplitude m copy (chart n m k x) := by
  change CurlClassBounds.complexify
      (SignedWaveUpdate.signedVector fullStrip (SelectedSignedStageControls.matrix l copy)
        (SelectedSignedStageControls.target l copy) (request B u)
            (SelectedSignedStageControls.mask l copy)
        (SelectedSignedStageControls.fundamental l copy) l.2 n x) =
    bandVelocityScale h n m • CurlClassBounds.complexify
      (SignedWaveUpdate.signedVector fullStrip (SelectedSignedStageControls.matrix l copy)
        (SelectedSignedStageControls.target l copy) (request B u)
            (SelectedSignedStageControls.mask l copy)
        (SelectedSignedStageControls.fundamental l copy) l.2 m (chart n m k x))
  rw [signedVector_of_request l u n m k hi copy x hR, map_smul]

/-- Field identity for the pressure weight: clock weight times velocity scale over the normal
weight, times the phase weight, is the square of the velocity scale. -/
private theorem pressure_factor (n m : ℕ) :
    (clockWeight n m * bandVelocityScale h n m / (phaseWeight n m * bandScale n m)) *
      phaseWeight n m = bandVelocityScale h n m * bandVelocityScale h n m := by
  rw [clockWeight_eq]
  field_simp [phaseWeight_ne n m, (bandScale_pos n m).ne']

/-- The raw periodized pressure transforms with the square of the velocity scale once the request
does. -/
private theorem raw_pressure_of_request (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (copy : TorusInverse.Frequency) (x : FullPoint)
    (hR : request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x)) :
    (copies l u).pressure n copy x =
      (bandVelocityScale h n m * bandVelocityScale h n m) •
        (copies l u).pressure m copy (chart n m k x) := by
  let v := SignedWaveUpdate.signedVector fullStrip (SelectedSignedStageControls.matrix l copy)
    (SelectedSignedStageControls.target l copy) (request B u)
        (SelectedSignedStageControls.mask l copy)
    (SelectedSignedStageControls.fundamental l copy) l.2
  have hv : v n x = bandVelocityScale h n m • v m (chart n m k x) :=
    signedVector_of_request l u n m k hi copy x hR
  change SelectedPeriodizedSignedRealization.homogeneousPressure (ChartScales.carrier h n)
    ((chartCoefficients l.2 l.1).normal fullStrip (SelectedSignedStageControls.directions B) n x)
    (SelectedSignedStageControls.normalMotion l copy n x)
    (SelectedSignedStageControls.action l copy n x) (v n x) =
    (bandVelocityScale h n m * bandVelocityScale h n m) •
      SelectedPeriodizedSignedRealization.homogeneousPressure (ChartScales.carrier h m)
        ((chartCoefficients l.2 l.1).normal fullStrip (SelectedSignedStageControls.directions B) m
            (chart n m k x))
        (SelectedSignedStageControls.normalMotion l copy m (chart n m k x))
        (SelectedSignedStageControls.action l copy m (chart n m k x)) (v m (chart n m k x))
  unfold SelectedPeriodizedSignedRealization.homogeneousPressure
  rw [normal_transport l n m k hi, normalMotion_transport l n m k hi,
    action_transport l n m k hi, hv]
  simp only [_root_.smul_apply, map_smul, smul_smul]
  have hf : (clockWeight n m * bandVelocityScale h n m / (phaseWeight n m * bandScale n m)) *
      ((ChartScales.carrier h m : ℝ) / (ChartScales.carrier h n : ℝ)) =
      bandVelocityScale h n m * bandVelocityScale h n m := pressure_factor n m
  have hp := PhysicalSignedWave.homogeneousPressure_scale (ChartScales.carrier h n)
      (ChartScales.carrier h m)
      (clockWeight n m) (bandVelocityScale h n m) (phaseWeight n m * bandScale n m)
      (carrier_pos n).ne' (carrier_pos m).ne'
          (mul_ne_zero (phaseWeight_ne n m) (bandScale_pos n m).ne')
      ((chartCoefficients l.2 l.1).normal fullStrip (SelectedSignedStageControls.directions B) m
          (chart n m k x))
      (SelectedSignedStageControls.normalMotion l copy m (chart n m k x))
      (v m (chart n m k x))
      (SelectedSignedStageControls.action l copy m (chart n m k x) (v m (chart n m k x)))
  rw [hf] at hp
  simpa only [mul_comm (clockWeight n m) (bandVelocityScale h n m)] using hp

/-- A cutoff-weighted copy sum transforms with the same scale as its raw copies. -/
private theorem copySum_transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : SignedLabel B N0)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : FullPoint) (c : ℝ)
    (f : ℕ → TorusInverse.Frequency → FullPoint → E)
    (hf : ∀ copy, f n copy x = c • f m copy (chart n m k x)) :
    ∑' copy, SelectedSignedStageControls.cutoff l copy n x • f n copy x =
      c • ∑' copy, SelectedSignedStageControls.cutoff l copy m (chart n m k x) •
        f m copy (chart n m k x) := by
  rw [← tsum_const_smul'']
  refine tsum_congr fun copy ↦ ?_
  rw [cutoff_transport l n m k hi, hf copy]
  exact smul_comm _ _ _

/-- The copy-summed amplitude transforms with the velocity scale once the request does. -/
theorem common_amplitude_of_request (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (x : FullPoint)
    (hR : request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x)) :
    (copies l u).common.amplitude n x =
      bandVelocityScale h n m • (copies l u).common.amplitude m (chart n m k x) :=
  copySum_transport l n m k hi x _ (copies l u).amplitude
    fun copy ↦ raw_amplitude_of_request l u n m k hi copy x hR

/-- The copy-summed pressure transforms with the square of the velocity scale once the request
does. -/
theorem common_pressure_of_request (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (x : FullPoint)
    (hR : request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x)) :
    (copies l u).common.pressure n x =
      (bandVelocityScale h n m * bandVelocityScale h n m) •
        (copies l u).common.pressure m (chart n m k x) :=
  copySum_transport l n m k hi x _ (copies l u).pressure
    fun copy ↦ raw_pressure_of_request l u n m k hi copy x hR

/-- Near every point of the slow overlap, the copy-summed amplitude on band `n` agrees with the
rescaled amplitude on band `m`. -/
theorem common_amplitude_germ (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
      (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u).pressure = u.pressure)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HS : PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m)
    (x : FullPoint) (hx : x.1.2.1 ∈ SelectedInitialCoherence.overlap n m) :
    (copies l u).common.amplitude n =ᶠ[𝓝 x]
      fun y ↦ bandVelocityScale h n m • (copies l u).common.amplitude m (chart n m k y) := by
  have hU : {y : FullPoint | y.1.2.1 ∈ SelectedInitialCoherence.overlap n m} ∈ 𝓝 x :=
    ((SelectedInitialCoherence.overlap_open n m).preimage continuous_fst.snd.fst).mem_nhds hx
  filter_upwards [hU] with y hy
  exact common_amplitude_of_request l u n m k hi y
      (fullRequest_transport u H hfixed n m k hi HS y hy)

/-- The curl-corrected amplitude (Lemma 7.7) transforms with the velocity scale on the slow
overlap. -/
private theorem corrected_amplitude_transport (l : SignedLabel B N0)
    (u : CorrectionState.State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
      (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u).pressure = u.pressure)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HS : PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m)
    (x : FullPoint) (hx : x.1.2.1 ∈ SelectedInitialCoherence.overlap n m) :
    ((copies l u).commonCorrected fullStrip
      (SelectedSignedStageControls.directions B)).amplitude n x =
      bandVelocityScale h n m •
        ((copies l u).commonCorrected fullStrip
          (SelectedSignedStageControls.directions B)).amplitude m
          (chart n m k x) := by
  change CurlClassBounds.realizedCoefficient (ChartScales.carrier h n) (fun y : FullPoint ↦ y.1.1)
      ((SelectedSignedStageControls.directions B).radialField n)
      (fun _ ↦ (SelectedSignedStageControls.directions B).angular)
      ((SelectedSignedStageControls.directions B).axialField fullStrip n)
      ((chartCoefficients l.2 l.1).phase n) ((copies l u).common.amplitude n) x =
    bandVelocityScale h n m •
      CurlClassBounds.realizedCoefficient (ChartScales.carrier h m) (fun y : FullPoint ↦ y.1.1)
        ((SelectedSignedStageControls.directions B).radialField m)
        (fun _ ↦ (SelectedSignedStageControls.directions B).angular)
        ((SelectedSignedStageControls.directions B).axialField fullStrip m)
        ((chartCoefficients l.2 l.1).phase m) ((copies l u).common.amplitude m) (chart n m k x)
  have ha := common_amplitude_germ l u H hfixed n m k hi HS x hx
  have he := (ParticularWaveAssembly.realizedCoefficient_germ ha
    (ChartScales.carrier h n) (fun y : FullPoint ↦ y.1.1)
    ((SelectedSignedStageControls.directions B).radialField n)
    (fun _ ↦ (SelectedSignedStageControls.directions B).angular)
    ((SelectedSignedStageControls.directions B).axialField fullStrip n)
    ((chartCoefficients l.2 l.1).phase n)).self_of_nhds
  rw [he, phase_transport l n m k hi]
  exact SelectedPrimaryCoherence.realizedCoefficient_equiv (chart n m k)
    (bandScale_pos n m).ne' (phaseWeight_ne n m) (carrier_pos n).ne' (carrier_phaseWeight n m)
    (fun y ↦ y.1.1) (fun y ↦ y.1.1) _ _ _ _ _ _ (chart_radius n m k)
    (chart_radial n m k hi) (chart_angular n m k) (chart_axial n m k hi)
    (bandVelocityScale h n m) ((chartCoefficients l.2 l.1).phase m)
        ((copies l u).common.amplitude m) x

/-- The oscillating velocity of the exact signed block transforms with the velocity scale on the
slow overlap. -/
theorem exactBlock_velocity_transport (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
      (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u).pressure = u.pressure)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HS : PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m)
    (x : Point) (hx : x.2.1 ∈ SelectedInitialCoherence.overlap n m) (theta : ℝ) (i : Fin 3) :
    ((SelectedSignedStageControls.parameters l).exactBlock SelectedInitialization.geometry.strip
      (request B u)).oscillation n (x, theta) i =
    bandVelocityScale h n m *
      ((SelectedSignedStageControls.parameters l).exactBlock SelectedInitialization.geometry.strip
        (request B u)).oscillation m (bandChartEquiv h n m k x, theta) i := by
  let C := (copies l u).commonCorrected fullStrip (SelectedSignedStageControls.directions B)
  let a := (SelectedSignedStageControls.parameters l).angularFrequency
  have ha : C.amplitude n (x, 0) =
      bandVelocityScale h n m • C.amplitude m (bandChartEquiv h n m k x, 0) :=
    corrected_amplitude_transport l u H hfixed n m k hi HS (x, 0) hx
  have hmode : a n = a m := rfl
  have hphase := carrier_transport l n m k hi (x, 0)
  change (SignedWaveUpdate.blockOfCoefficients C a).oscillation n (x, theta) i =
    bandVelocityScale h n m *
      (SignedWaveUpdate.blockOfCoefficients C a).oscillation m (bandChartEquiv h n m k x, theta) i
  simp only [SignedWaveUpdate.blockOfCoefficients, SignedWaveUpdate.coefficientBlock_velocity]
  change (C.amplitude n (x, 0) i * HarmonicFields.character 1
      ((chartCoefficients l.2 l.1).frequency n * (chartCoefficients l.2 l.1).phase n (x, 0) +
        (a n : ℝ) * theta)).re =
    bandVelocityScale h n m * (C.amplitude m (bandChartEquiv h n m k x, 0) i *
      HarmonicFields.character 1 ((chartCoefficients l.2 l.1).frequency m *
        (chartCoefficients l.2 l.1).phase m (chart n m k (x, 0)) + (a m : ℝ) * theta)).re
  rw [ha, hphase, hmode]
  simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The oscillating pressure of the exact signed block transforms with the square of the velocity
scale on the slow overlap. -/
theorem exactBlock_pressure_transport (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
      (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u).pressure = u.pressure)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HS : PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m)
    (x : Point) (hx : x.2.1 ∈ SelectedInitialCoherence.overlap n m) (theta : ℝ) :
    ((SelectedSignedStageControls.parameters l).exactBlock SelectedInitialization.geometry.strip
      (request B u)).oscillatoryPressure n (x, theta) =
    (bandVelocityScale h n m * bandVelocityScale h n m) *
      ((SelectedSignedStageControls.parameters l).exactBlock SelectedInitialization.geometry.strip
        (request B u)).oscillatoryPressure m (bandChartEquiv h n m k x, theta) := by
  let C := (copies l u).commonCorrected fullStrip (SelectedSignedStageControls.directions B)
  let a := (SelectedSignedStageControls.parameters l).angularFrequency
  have hp : C.pressure n (x, 0) = (bandVelocityScale h n m * bandVelocityScale h n m) •
      C.pressure m (bandChartEquiv h n m k x, 0) :=
    common_pressure_of_request l u n m k hi (x, 0)
        (fullRequest_transport u H hfixed n m k hi HS (x, 0) hx)
  have hmode : a n = a m := rfl
  have hphase := carrier_transport l n m k hi (x, 0)
  change (SignedWaveUpdate.blockOfCoefficients C a).oscillatoryPressure n (x, theta) =
    (bandVelocityScale h n m * bandVelocityScale h n m) *
      (SignedWaveUpdate.blockOfCoefficients C a).oscillatoryPressure m
          (bandChartEquiv h n m k x, theta)
  simp only [SignedWaveUpdate.blockOfCoefficients, SignedWaveUpdate.coefficientBlock_pressure]
  change (C.pressure n (x, 0) * HarmonicFields.character 1
      ((chartCoefficients l.2 l.1).frequency n * (chartCoefficients l.2 l.1).phase n (x, 0) +
        (a n : ℝ) * theta)).re =
    (bandVelocityScale h n m * bandVelocityScale h n m) *
      (C.pressure m (bandChartEquiv h n m k x, 0) * HarmonicFields.character 1
        ((chartCoefficients l.2 l.1).frequency m *
            (chartCoefficients l.2 l.1).phase m (chart n m k (x, 0)) +
          (a m : ℝ) * theta)).re
  rw [hp, hphase, hmode]
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring
end NavierStokes.SelectedSignedCoherence
