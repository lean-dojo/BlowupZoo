/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Waves.Regularity
import NavierStokes.Original.Actual.Signed.Native.Bounds.StageControls
import NavierStokes.Original.Actual.Particular.Coherence.StageControls
import NavierStokes.Original.Torus.Labels.SupportPreservation

/-!
# Regularity of the concrete signed and particular waves

The general tools of `SelectedWaveRegularity` apply to the waves built from the initializer's
choice. A common band `n` is `Ordered` for a label when its common index is at most the label's
native index. On ordered bands the lattice deck translation permutes the native copies
(`nativePoint_deck`); on the other bands the slow mask vanishes on the full domain. Outside the
radial window `leftRadius < radius < rightRadius` the signed target, hence every raw coefficient,
vanishes (`signed_raw_zero_outside`). With the class bounds of the full strip this gives
smoothness on the whole slow domain with zero jets on the radial edges (`full_regular_of_class`),
and then smoothness, radial support and deck periodicity of the exact, tangent, pressure and
Gaussian parts of the signed blocks. `NavierStokes.Actual.Waves.ParticularRegularity` repeats the
argument in the coordinates of the particular solver.

## Main definitions

* `Ordered`: the bands on which the common index is at most the native index.
* `deckPermutation`: the copy permutation `k ↦ k + deckIndex l n m` of a deck translation.
* `signedField`: the real oscillation of an amplitude family with the signed frequency and
  phase.

## Main results

* `nativePoint_deck`: on ordered bands, deck translations permute the native copies.
* `signed_raw_zero_outside`: the raw signed coefficients vanish outside the radial window.
* `full_regular_of_class`: class bounds give smoothness with zero edge jets.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.SelectedWaveRegularityData

open Set Function Filter WeightedClasses HarmonicCalculus
open CorrectionInitialization CommonCoverSolve TorusInverse
open scoped Topology ContDiff BigOperators

/-- A slow point together with an angle. -/
abbrev FullPoint := Point × ℝ
/-- Signed labels: a slab label paired with a band label. -/
abbrev Index (B N0 : ℕ) := SelectedSignedStageControls.SignedLabel B N0

variable {B N0 : ℕ}

/-- Band `n` is ordered for label `l` when its common index is at most the native index of the
label's cell band. Only on ordered bands does the common deck translation act on the native
cover. -/
noncomputable def Ordered (l : Index B N0) (n : ℕ) : Prop :=
  CommonWindow.index SelectedPrimary.h n ≤
    ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.1)

/-- The shift of copy indices induced by the lattice vector `m` on the chart geometry of band
`n`. -/
noncomputable def deckIndex (l : Index B N0) (n : ℕ) (m : Frequency) : Frequency :=
  coverIndex ((SelectedPrimary.chartGeometry n l.2 l.1).gap) m

/-- The copy permutation `k ↦ k + deckIndex l n m`. -/
noncomputable def deckPermutation (l : Index B N0) (n : ℕ) (m : Frequency) :
    Frequency ≃ Frequency :=
  Equiv.addRight (deckIndex l n m)

/-- On an ordered band, shifting the point by the deck vector `m` and the copy by `deckPermutation`
leaves the native point unchanged. -/
theorem nativePoint_deck (l : Index B N0) (n : ℕ) (hn : Ordered l n)
    (k m : Frequency) (x : FullPoint) :
    SelectedSignedStageControls.nativePoint l n (deckPermutation l n m k)
      (x + SelectedWaveRegularity.deckShift m) =
        SelectedSignedStageControls.nativePoint l n k x := by
  -- On an ordered band the native point is the native slow point with the chart coordinates.
  have ho (k : Frequency) (x : FullPoint) : SelectedSignedStageControls.nativePoint l n k x =
      (SelectedPrimary.nativeSlow l.1 (SelectedPrimary.toAbsolute n x.1),
        (SelectedPrimary.chartGeometry n l.2 l.1).coordinates k x.1.2.2) :=
    Prod.ext rfl (SelectedPrimary.chartGeometry_coordinates n l.2 l.1 hn k x.1.2.2)
  rw [ho, ho]
  apply Prod.ext
  · simp only [SelectedPrimary.nativeSlow, SelectedPrimary.toAbsolute,
      SelectedWaveRegularity.deckShift, Prod.add_def, add_zero]
  · change (SelectedPrimary.chartGeometry n l.2 l.1).coordinates
      (k + coverIndex (SelectedPrimary.chartGeometry n l.2 l.1).gap m)
      (x.1.2.2 + TorusAverages.latticePoint m) = _
    exact Geometry.coordinates_deck _ k m x.1.2.2

/-- Deck covariance of the signed cutoffs on an ordered band. -/
theorem cutoff_deck (l : Index B N0) (n : ℕ) (hn : Ordered l n)
    (k m : Frequency) (x : FullPoint) :
    SelectedSignedStageControls.cutoff l (deckPermutation l n m k) n
      (x + SelectedWaveRegularity.deckShift m) = SelectedSignedStageControls.cutoff l k n x := by
  simp only [SelectedSignedStageControls.cutoff, nativePoint_deck l n hn]

/-- The full signed request is invariant under the deck shift. -/
theorem fullRequest_deck (s : StripData Point) (P : SignedStressPrimitive.Patch)
    (coord : ℝ) (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    (n : ℕ) (m : Frequency) (x : FullPoint) :
    LocalSignedRequest.fullRequest s P coord c u n (x + SelectedWaveRegularity.deckShift m) =
      LocalSignedRequest.fullRequest s P coord c u n x := by
  have he := LocalSignedRequest.fullRequest_torus_frozen s P coord c u
    (TorusAverages.latticePoint m) n x (1 : ℝ)
  simp only [one_smul] at he
  exact he

/-- Deck covariance of the signed copy amplitudes for the full request on an ordered band. -/
theorem signed_request_amplitude_deck (l : Index B N0) (s : StripData Point)
    (P : SignedStressPrimitive.Patch) (coord : ℝ) (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) (n : ℕ) (hn : Ordered l n)
    (k m : Frequency) (x : FullPoint) :
    ((SelectedSignedStageControls.parameters l).copyData s
      (LocalSignedRequest.fullRequest s P coord c u)).amplitude n
      (deckPermutation l n m k) (x + SelectedWaveRegularity.deckShift m) =
        ((SelectedSignedStageControls.parameters l).copyData s
          (LocalSignedRequest.fullRequest s P coord c u)).amplitude n k x := by
  apply SelectedWaveRegularity.signed_amplitude_deck <;>
    simp only [SelectedSignedStageControls.parameters, SelectedSignedStageControls.matrix,
      SelectedSignedStageControls.target, SelectedSignedStageControls.mask,
      SelectedSignedStageControls.fundamental, nativePoint_deck l n hn, fullRequest_deck]

/-- On an ordered band the signed phase is deck invariant. -/
theorem phase_deck (l : Index B N0) (n : ℕ) (hn : Ordered l n) (m : Frequency) :
    SelectedWaveRegularity.TranslationOn Set.univ (SelectedWaveRegularity.deckShift m)
      ((SelectedSignedStageControls.parameters l).base.phase n) := by
  intro x _
  simp only [SelectedSignedStageControls.parameters, SelectedPrimary.chartCoefficients,
    SelectedPrimary.absolutePhase, SelectedPrimary.periodicPhase,
    SelectedPrimary.nativeSlow, SelectedPrimary.toAbsolute, SelectedWaveRegularity.deckShift,
    Prod.add_def, add_zero]
  have hc : PeriodicPhaseAssembly.periodicClock (SelectedPrimary.geometry l.2 l.1)
      (SelectedPrimary.clockWindow l.1).cutoff
        ((coverPower (CommonWindow.index SelectedPrimary.h n)).symm
        (x.1.2.2 + TorusAverages.latticePoint m)) =
      PeriodicPhaseAssembly.periodicClock (SelectedPrimary.geometry l.2 l.1)
        (SelectedPrimary.clockWindow l.1).cutoff
        ((coverPower (CommonWindow.index SelectedPrimary.h n)).symm x.1.2.2) := by
    rw [SelectedPrimary.periodicClock_toAbsolute l.2 l.1 n hn,
      SelectedPrimary.periodicClock_toAbsolute l.2 l.1 n hn,
      map_add, coverPower_lattice, PeriodicPhaseAssembly.periodicClock_periodic]
  simp only [Prod.add_def, TorusAverages.latticePoint] at hc
  rw [hc]

/-- The signed background radius is deck invariant. -/
theorem radius_deck (l : Index B N0) (n : ℕ) (m : Frequency) :
    SelectedWaveRegularity.TranslationOn Set.univ (SelectedWaveRegularity.deckShift m)
      ((SelectedSignedStageControls.parameters l).base.radius n) := by
  intro x _
  change x.1.1 + 0 = x.1.1
  exact add_zero _

/-- The signed radial field is deck invariant. -/
theorem radial_deck (l : Index B N0) (n : ℕ) (m : Frequency) :
    SelectedWaveRegularity.TranslationOn Set.univ (SelectedWaveRegularity.deckShift m)
      ((SelectedSignedStageControls.parameters l).directions.radialField n) := by
  intro x _
  change _ + _ • (RadialPullback.radialJacobian _ (x.1.1 + 0) • _) =
    _ + _ • (RadialPullback.radialJacobian _ x.1.1 • _)
  rw [add_zero]

/-- The angular symmetries of the signed inputs for the full request. The phase slope is the angular
mode divided by the carrier scale. -/
noncomputable def signedAngles (l : Index B N0) (s : StripData Point)
    (P : SignedStressPrimitive.Patch) (coord : ℝ) (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) :
    SelectedWaveRegularity.SignedAngles (SelectedSignedStageControls.parameters l) s
      (LocalSignedRequest.fullRequest s P coord c u) where
  slope n :=
    (PrimaryGeometryAssembly.angularMode SelectedPrimary.certificate SelectedPrimary.modulation
    (SelectedPrimary.choice B N0).prepared l.2 l.1 : ℝ) / ChartScales.carrier SelectedPrimary.h n
  radius n := by
    intro x t
    change x.1.1 + t * 0 = x.1.1
    ring
  radial n := by
    intro x t
    change _ + _ • (RadialPullback.radialJacobian _ (x.1.1 + t * 0) • _) =
      _ + _ • (RadialPullback.radialJacobian _ x.1.1 • _)
    rw [mul_zero, add_zero]
  phase n := by
    intro x t
    simp only [SelectedSignedStageControls.parameters, SelectedPrimary.chartCoefficients,
      SelectedPrimary.absolutePhase, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    ring
  frequency_slope n := by
    exact mul_div_cancel₀ _ (SelectedPrimary.chartCoefficients_frequency_pos l.2 l.1 n).ne'
  matrix i n := by
    intro x t
    simp only [SelectedSignedStageControls.parameters, SelectedSignedStageControls.matrix,
      SelectedSignedStageControls.nativePoint_angle]
  target i n := by
    intro x t
    simp only [SelectedSignedStageControls.parameters, SelectedSignedStageControls.target,
      SelectedSignedStageControls.nativePoint_angle]
  request n := LocalSignedRequest.fullRequest_angle_frozen s P coord c u n
  mask i n := by
    intro x t
    simp only [SelectedSignedStageControls.parameters, SelectedSignedStageControls.mask,
      SelectedSignedStageControls.nativePoint_angle]
  fundamental i n := by
    intro x t
    simp only [SelectedSignedStageControls.parameters, SelectedSignedStageControls.fundamental,
      SelectedSignedStageControls.nativePoint_angle]
  cutoff i n := by
    intro x t
    simp only [SelectedSignedStageControls.parameters, SelectedSignedStageControls.cutoff,
      SelectedSignedStageControls.nativePoint_angle]

/-! ## The slow mask selects an ordered native cover -/

/-- If the chart coordinate `q` of a slow point lies in `(1/2, 2)` and its image under the change to
the label's cell band lies in `[1/2, 2]`, then band `n` is near the label: `1 ≤ n` and the cell band
lies among the common window levels of `n`. -/
theorem near_of_native_band (l : Index B N0) (n : ℕ) {p : PhaseCalculus.Slow}
    (ht : 0 < p.2.2)
    (hq0 : SimilarityHomogeneity.chartQ SelectedPrimary.h p ∈ Ioo (1 / 2 : ℝ) 2)
    (hq : SimilarityHomogeneity.chartQ SelectedPrimary.h
      (SelectedSignedGeometry.slowChange SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand l.1)) p) ∈ Icc (1 / 2 : ℝ) 2) :
    SelectedPrimaryBounds.Near (l.2, l.1) n :=
  SelectedPrimaryBounds.near_of_closed_band (l.2, l.1) n ht hq0 hq

/-- Under the hypotheses of `near_of_native_band`, band `n` is ordered for the label. -/
theorem ordered_of_native_band (l : Index B N0) (n : ℕ) {p : PhaseCalculus.Slow}
    (ht : 0 < p.2.2)
    (hq0 : SimilarityHomogeneity.chartQ SelectedPrimary.h p ∈ Ioo (1 / 2 : ℝ) 2)
    (hq : SimilarityHomogeneity.chartQ SelectedPrimary.h
      (SelectedSignedGeometry.slowChange SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand l.1)) p) ∈ Icc (1 / 2 : ℝ) 2) :
    Ordered l n := CommonWindow.index_le (near_of_native_band l n ht hq0 hq).2

/-- On a band that is not ordered the slow mask vanishes on the full domain: a nonzero mask puts
the native chart coordinate in `(1/2, 2)`, which forces the band to be ordered. -/
private theorem mask_zero_of_not_ordered (l : Index B N0) (n : ℕ) (hn : ¬Ordered l n)
    (k : Frequency) {x : FullPoint}
    (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) :
    SelectedSignedStageControls.mask l k n x = 0 := by
  by_contra hm
  obtain ⟨ht, hq0⟩ : 0 < x.1.2.1.1 ∧
      SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.1.2.1 ∈ Ioo (1 / 2 : ℝ) 2 := hx.1
  have hq := SelectedPrimary.spatialMask_q_range l.1
    (SelectedSignedStageControls.nativePoint l n k x).1 hm
  change SimilarityHomogeneity.chartQ SelectedPrimary.h
    (SelectedPrimary.nativeSlow l.1 (SelectedPrimary.toAbsolute n x.1)) ∈ _ at hq
  rw [SelectedPrimary.nativeSlow_toAbsolute_eq_slowChange] at hq
  exact hn (ordered_of_native_band l n (p := BaseContextAssembly.slowCoordinates x.1)
    ht hq0 ⟨hq.1.le, hq.2.le⟩)

/-- The exact signed block for the full request is deck periodic. Ordered bands use the deck
covariance of the copies; the other bands vanish near the point and its shift. -/
theorem signed_block_periodic (l : Index B N0) (s : StripData Point)
    (P : SignedStressPrimitive.Patch) (coord : ℝ) (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) :
    CorrectionStep.OscillationPeriodic SelectedPrimary.standardRegion.carrier
      ((SelectedSignedStageControls.parameters l).exactBlock s
        (LocalSignedRequest.fullRequest s P coord c u)).oscillation := by
  rw [(signedAngles l s P coord c u).block_eq_mode]
  refine SelectedWaveRegularity.mode_periodic (LinearIsometryEquiv.refl ℝ _) _ _ _ fun n ↦ ?_
  by_cases hn : Ordered l n
  · refine .inl fun k ↦ ⟨fun z _ ↦ phase_deck l n hn k z (mem_univ _),
      SelectedWaveRegularity.commonCorrected_translation _ _ _
        (SelectedWaveRegularity.nativeDomain_open _ _) n
        (fun z _ ↦ radius_deck l n k z (mem_univ _)) (fun z _ ↦ radial_deck l n k z (mem_univ _))
        (fun z _ ↦ phase_deck l n hn k z (mem_univ _))
        (SelectedWaveRegularity.common_amplitude_translation _ n (deckPermutation l n k)
          (fun i z _ ↦ cutoff_deck l n hn i k z)
          (fun i z _ ↦ signed_request_amplitude_deck l s P coord c u n hn i k z))⟩
  · -- Off an ordered band the slow mask vanishes near `x`, and with it every raw copy.
    refine .inr fun x hx ↦ ?_
    have hm (k : Frequency) : SelectedSignedStageControls.mask l k n =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards
        [(SelectedWaveRegularity.fullDomain_open SelectedPrimary.standardRegion).mem_nhds hx]
        with y hy
      exact mask_zero_of_not_ordered l n hn k hy
    exact (LabelSupportPreservation.common_zero_germs_of_native
      ((SelectedSignedStageControls.parameters l).copyData s
        (LocalSignedRequest.fullRequest s P coord c u))
      (SelectedSignedStageControls.cells l) (SelectedSignedStageControls.cutoff_support l)
      (HarmonicWaveInteraction.productStrip s) (SelectedSignedStageControls.parameters l).directions
      (.of_forall fun _ ↦ rfl) fun k _ ↦ .inr
        ⟨(hm k).mono fun y hy ↦
          ((SelectedSignedStageControls.parameters l).raw_zero_of_mask _ n k y hy).1,
          (hm k).mono fun y hy ↦
            ((SelectedSignedStageControls.parameters l).raw_zero_of_mask _ n k y hy).2⟩
      ).1.eq_of_nhds

/-! ## Native time and carrier -/

/-- The native time coordinate is positive on the full domain. -/
private theorem native_time_pos (l : Index B N0) (n : ℕ) (k : Frequency) {x : FullPoint}
    (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) :
    0 < (SelectedSignedStageControls.nativePoint l n k x).1.2.2 := by
  change 0 < ChartScales.Q n * x.1.2.1.1 / ChartScales.Q (BaseChartJets.cellBand l.1)
  exact div_pos (mul_pos (ChartScales.Q_pos n) (SelectedPrimary.standardRegion.time_pos _ hx.1))
    (ChartScales.Q_pos _)

/-! ## Exterior values of the signed quotient -/

/-- A zero signed target forces a zero raw amplitude and a zero raw pressure. -/
theorem raw_zero_of_target (l : Index B N0) (s : StripData Point)
    (request : ℕ → FullPoint → Vec2) (n : ℕ) (k : Frequency)
    (x : FullPoint) (ht : SelectedSignedStageControls.target l k n x = 0) :
    ((SelectedSignedStageControls.parameters l).copyData s request).amplitude n k x = 0 ∧
    ((SelectedSignedStageControls.parameters l).copyData s request).pressure n k x = 0 := by
  have hamp (H : Mat2) : SmoothCovariance.amplitudes H 0 = 0 := by
    ext j
    fin_cases j <;> simp [SmoothCovariance.amplitudes, SmoothCovariance.weights,
      SmoothCovariance.cramerNumerator]
  simp [CorrectionStep.PeriodizedSignedParameters.copyData,
    CorrectionStep.PeriodizedSignedParameters.coefficients,
    SignedWaveUpdate.coefficients, SignedWaveUpdate.homogeneousCoefficients,
    SignedWaveUpdate.signedVector, SignedWaveUpdate.signedScalar,
    SelectedSignedStageControls.parameters, ht, SignedCovariance.increment, hamp,
    ParticularWaveBounds.projectedPressure, TangentProjection.pressureCoefficient]

/-- The primary target vanishes when the profile radius lies outside `(leftRadius, rightRadius)`. -/
theorem target_zero_outside {p : PhaseCalculus.Slow}
    (ht : 0 < p.2.2) (hr : 0 < p.1)
    (hout : PrimaryTargetBounds.profileRadius SelectedPrimary.h p ∉
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    PrimaryTargetBounds.leadingTarget SelectedPrimary.modulation p = 0 := by
  have hp := PrimaryTargetBounds.profileRadius_pos (F := SelectedPrimary.outgoing) ht hr
  have ha := PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal
  have hb := PrimaryTargetBounds.rightRadius_pos SelectedPrimary.nominal
  have hasq : (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)^2 =
      2 * NominalConeAssembly.activeLeft SelectedPrimary.nominal := by
    exact Real.sq_sqrt (mul_pos (by norm_num) (NominalConeAssembly.activeLeft_pos _)).le
  have hbsq : (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)^2 =
      2 * NominalConeAssembly.activeRight SelectedPrimary.nominal := by
    exact Real.sq_sqrt (mul_pos (by norm_num) (LeadingStressWeights.activeRight_pos _)).le
  have hn : (BaseChartJets.normalizedCoordinates SelectedPrimary.h p).2.1 ∉
      Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal) := by
    intro h
    rw [← PrimaryTargetBounds.profileRadius_sq (F := SelectedPrimary.outgoing) ht] at h
    exact hout ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  have hz := PrimaryTargetBounds.stress_zero_of_not_active SelectedPrimary.modulation
    (ProfileSpectralCone.normalized_X_pos SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half ht hr)
    (abs_le.mp (BaseChartJets.normalizedCoordinates_eta SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half ht).le) hn
  simp only [PrimaryTargetBounds.leadingTarget, hz, smul_zero]

/-- The normalized radius `r / qLength(2h, s)` of a point of the cylinder. -/
noncomputable def radius (x : FullPoint) : ℝ :=
  x.1.1 / VariableGaugeMean.qLength (2 * SelectedPrimary.h) x.1.2.1

/-- The normalized radius is smooth on the full domain. -/
theorem radius_smooth : ContDiffOn ℝ ∞ radius
    (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) :=
  (LocalSignedRequest.profileMap_smooth SelectedPrimary.standardRegion).fst.comp
    contDiffOn_fst (fun _ hx ↦ hx.1)

/-- Outside the open radial window every raw signed amplitude and pressure vanishes on the full
domain. -/
theorem signed_raw_zero_outside (l : Index B N0) (s : StripData Point)
    (request : ℕ → FullPoint → Vec2) (n : ℕ) (k : Frequency)
    {x : FullPoint} (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
    (hout : radius x ∉ Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    ((SelectedSignedStageControls.parameters l).copyData s request).amplitude n k x = 0 ∧
    ((SelectedSignedStageControls.parameters l).copyData s request).pressure n k x = 0 := by
  by_cases hm : SelectedSignedStageControls.mask l k n x = 0
  · exact (SelectedSignedStageControls.parameters l).raw_zero_of_mask request n k x hm
  have hc := SelectedPrimary.spatialMask_carrier l.1 (native_time_pos l n k hx) hm
  have hp := (SelectedPrimary.choice B N0).prepared.radius_pos l.1 _ hc
  have hq := Real.sqrt_pos.mpr (ChartScales.Q_pos (BaseChartJets.cellBand l.1))
  have hn := Real.sqrt_pos.mpr (ChartScales.Q_pos n)
  have hr : 0 < x.1.1 := by
    change 0 < Real.sqrt (ChartScales.Q n) * x.1.1 /
      Real.sqrt (ChartScales.Q (BaseChartJets.cellBand l.1)) at hp
    exact (mul_pos_iff_of_pos_left hn).mp ((div_pos_iff_of_pos_right hq).mp hp)
  have hrad : PrimaryTargetBounds.profileRadius SelectedPrimary.h
      (SelectedSignedStageControls.nativePoint l n k x).1 = radius x :=
    SelectedPrimaryCoherence.amplitudeRadius_chart l.1 n
      (SelectedPrimary.standardRegion.time_pos _ hx.1) hr
  have hzero := target_zero_outside (native_time_pos l n k hx) hp (by rwa [hrad])
  apply raw_zero_of_target l s request n k x
  simp only [SelectedSignedStageControls.target, hzero, PiLp.zero_apply]
  funext q
  simp

/-- The full strip lies in the full domain. -/
theorem strip_subset_fullDomain : SelectedSignedStageControls.fullStrip.domain ⊆
    SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion := by
  intro x hx
  exact ⟨((BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
    SelectedPrimary.standardRegion x.1).mp hx).1,
    mem_univ _⟩

/-- If the chart coordinate `q` of the native point lies outside `[1/2, 2]`, the mask has a zero
germ there. -/
theorem mask_zero_germ_outside_band (l : Index B N0) (n : ℕ) (k : Frequency)
    {x : FullPoint} (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
    (hq : SimilarityHomogeneity.chartQ SelectedPrimary.h
      (SelectedSignedStageControls.nativePoint l n k x).1 ∉ Icc (1 / 2 : ℝ) 2) :
    SelectedSignedStageControls.mask l k n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hs := (SelectedSignedStageControls.nativePoint_smooth l n k).continuous.fst
  have hc : ContinuousAt (fun y : FullPoint ↦ SimilarityHomogeneity.chartQ SelectedPrimary.h
      (SelectedSignedStageControls.nativePoint l n k y).1) x :=
    (SimilarityCoordinates.coordinateQ_smooth
      (by linarith [SelectedPrimary.outgoing.data.h_pos] : 0 < 2 * SelectedPrimary.h)
      (by linarith [SelectedPrimary.outgoing.data.h_lt_half] : 2 * SelectedPrimary.h < 1)
      (native_time_pos l n k hx)).continuousAt.comp
        (hs.snd.snd.prodMk hs.snd.fst).continuousAt
  have hqg := hc (isClosed_Icc.isOpen_compl.mem_nhds hq)
  filter_upwards [hqg] with y hy
  have hz : SquaredPartition.dyadicProfile (SimilarityHomogeneity.chartQ SelectedPrimary.h
      (SelectedSignedStageControls.nativePoint l n k y).1) = 0 := by
    by_contra hm
    have hm' : SimilarityHomogeneity.chartQ SelectedPrimary.h
        (SelectedSignedStageControls.nativePoint l n k y).1 ∈
          support SquaredPartition.dyadicProfile := hm
    rw [SquaredPartition.dyadicProfile_support] at hm'
    exact hy ⟨hm'.1.le, hm'.2.le⟩
  change SelectedPrimary.spatialMask l.1 (SelectedSignedStageControls.nativePoint l n k y).1 = 0
  rw [SelectedPrimary.spatialMask_eq]
  change SquaredPartition.dyadicProfile (SimilarityHomogeneity.chartQ SelectedPrimary.h
    (SelectedSignedStageControls.nativePoint l n k y).1) * _ = 0
  rw [hz, zero_mul]

/-- Every point of the full strip lies in the closed phase cell of copy `k`, or the cutoff
or the mask of that copy has a zero germ there. -/
theorem signed_phaseCell_or_zero (l : Index B N0) (n : ℕ) (k : Frequency)
    {x : FullPoint} (hx : x ∈ SelectedSignedStageControls.fullStrip.domain) :
    x ∈ SelectedSignedStageControls.phaseCell l n k ∨
      (SelectedSignedStageControls.cutoff l k n =ᶠ[𝓝 x] fun _ ↦ 0) ∨
      (SelectedSignedStageControls.mask l k n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  have hfull := strip_subset_fullDomain hx
  by_cases hq : SimilarityHomogeneity.chartQ SelectedPrimary.h
      (SelectedSignedStageControls.nativePoint l n k x).1 ∈ Icc (1 / 2 : ℝ) 2
  · have hq' := hq
    change SimilarityHomogeneity.chartQ SelectedPrimary.h
      (SelectedPrimary.nativeSlow l.1 (SelectedPrimary.toAbsolute n x.1)) ∈ _ at hq'
    rw [SelectedPrimary.nativeSlow_toAbsolute_eq_slowChange] at hq'
    have hbase : 0 < x.1.2.1.1 ∧
        SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.1.2.1 ∈
          Ioo (1 / 2 : ℝ) 2 := hfull.1
    have hn := near_of_native_band l n (p := BaseContextAssembly.slowCoordinates x.1)
      hbase.1 hbase.2 hq'
    by_cases hc : (SelectedSignedStageControls.nativePoint l n k x).1 ∈
        (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
          (SelectedPrimary.choice B N0).prepared.N).carrier l.1
    · by_cases hk : x ∈ (SelectedSignedStageControls.cells l).carrier n k
      · by_cases ht : SelectedSignedStageControls.nativeTime l n k x ∈ Icc (1 / 10 : ℝ) (9 / 10)
        · left
          have he := congrFun (SelectedSignedStageControls.nativePoint_eq_fullCopy l n k hn) x
          refine ⟨⟨hn, ?_, ?_, ?_⟩, ht⟩
          · simpa only [← he] using hc
          · simpa only [← he] using (SelectedSignedStageControls.cells_mem l n k x).mp hk
          · simpa only [← he] using hq
        · exact Or.inr (Or.inl (SelectedSignedStageControls.cutoff_zero_germ_outside_time l n k ht))
      · exact Or.inr (Or.inl (PeriodizedWaveBounds.zero_germ_of_support
          ((SelectedSignedStageControls.cells l).closed n k)
          (SelectedSignedStageControls.cutoff_support l n k) hk))
    · -- Outside the label's carrier the native mask vanishes near the native point.
      have hn : (SelectedSignedStageControls.nativePoint l n k x).1 ∉
          tsupport (PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand l.1)
            (PrimaryGeometryAssembly.label SelectedPrimary.nominal l.1).2) := fun hs ↦
        hc (PrimaryGeometryAssembly.native_support_in_carrier SelectedPrimary.nominal l.1
          ⟨hs, native_time_pos l n k hfull⟩)
      have hz := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
        (SelectedSignedStageControls.nativePoint_smooth l n k).continuous.fst.continuousAt
      refine Or.inr (Or.inr ?_)
      filter_upwards [hz] with y hy
      change PrimaryRepresentatives.nativeMask _ _
        (SelectedSignedStageControls.nativePoint l n k y).1 = 0 at hy
      change SelectedPrimary.spatialMask l.1 (SelectedSignedStageControls.nativePoint l n k y).1 = 0
      rw [SelectedPrimary.spatialMask_eq, hy, mul_zero]
  · exact Or.inr (Or.inr (mask_zero_germ_outside_band l n k hfull hq))

/-! ## The strip weight gives zero edge jets -/

/-- The full strip is the part of the full domain where the normalized radius lies in the open
radial window. -/
theorem strip_domain_eq : SelectedSignedStageControls.fullStrip.domain =
    WaveEdgeExtension.windowDomain
    (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
      radius (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) := by
  ext x
  rw [show x ∈ SelectedSignedStageControls.fullStrip.domain ↔
      x.1 ∈
        (BaseContextAssembly.nativeStrip SelectedPrimary.nominal
          SelectedPrimary.standardRegion).domain from Iff.rfl,
    BaseContextAssembly.nativeStrip_mem]
  have hr : PrimaryTargetBounds.profileRadius SelectedPrimary.h
      (BaseContextAssembly.slowCoordinates x.1) = radius x := by
    unfold PrimaryTargetBounds.profileRadius radius VariableGaugeMean.qLength
    rw [BaseChartJets.normalizedCoordinates_eq]
    rfl
  rw [hr]
  change (x.1.2.1 ∈ SelectedPrimary.standardRegion.carrier ∧
      radius x ∈ Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) ↔
    ((x.1.2.1 ∈ SelectedPrimary.standardRegion.carrier ∧ True) ∧
      radius x ∈ Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal))
  tauto

/-- The strip weight is the flat edge weight of the normalized radius. -/
theorem strip_zeta (x : FullPoint) : SelectedSignedStageControls.fullStrip.zeta x =
    WaveEdgeExtension.flatWeight radius (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
      (AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4) 1 x := rfl

/-- The strip growth is the slow scale times the edge growth of the normalized radius. -/
theorem strip_growth (n : ℕ) (x : FullPoint) :
    SelectedSignedStageControls.fullStrip.growth n x =
      SelectedSignedStageControls.fullStrip.slow n *
        WaveEdgeExtension.edgeGrowth radius (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) x := rfl

/-- A family in the flat-weight class of the full strip that vanishes outside the radial
window is smooth on the full domain, and all its derivatives vanish on the two radial
edges. -/
theorem full_regular_of_class {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → FullPoint → E} {α : ℝ}
    (hf : MemClass SelectedSignedStageControls.fullStrip
      (fun _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α f)
    (hz : ∀ n x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      radius x ∉ Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f n x = 0) (n : ℕ) :
    ContDiffOn ℝ ∞ (f n) (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) ∧
      ∀ m x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
        (radius x = PrimaryTargetBounds.leftRadius SelectedPrimary.nominal ∨
          radius x = PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) →
        iteratedFDeriv ℝ m (f n) x = 0 := by
  have hb : WaveEdgeExtension.BoundaryControls
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) radius
      (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
      ((AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4) / 2) (1 / 2) (f n) := by
    apply WaveEdgeExtension.boundaryControls_of_majorants
      (SelectedWaveRegularity.fullDomain_open SelectedPrimary.standardRegion) radius_smooth
      (continuousOn_const (c := (1 : ℝ)))
      (PrimaryTargetBounds.leftRadius_pos _) (PrimaryTargetBounds.radii_ordered _)
      (div_pos (AnnularSlowBase.edgeExponent_pos _) (by norm_num)) zero_lt_one
    intro m
    obtain ⟨C, hC, p, hbound⟩ := hf.bounds m
    refine ⟨C * SelectedSignedStageControls.fullStrip.epsilon n ^ α *
      SelectedSignedStageControls.fullStrip.slow n ^ p,
      mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos
        (SelectedSignedStageControls.fullStrip.epsilon_pos n) α).le)
        (pow_nonneg
          (zero_le_one.trans (SelectedSignedStageControls.fullStrip.one_le_slow n)) p), p, ?_⟩
    intro x hx
    have hh := hbound n x (by rwa [strip_domain_eq]) m le_rfl
    simp only [majorant, strip_growth, strip_zeta, mul_pow] at hh
    convert! hh using 1
    ring
  exact SelectedWaveRegularity.moving_edge_regular
    (SelectedWaveRegularity.fullDomain_open SelectedPrimary.standardRegion) radius_smooth
    (PrimaryTargetBounds.leftRadius_pos _) (PrimaryTargetBounds.radii_ordered _)
    (half_pos (div_pos (AnnularSlowBase.edgeExponent_pos _) (by norm_num))) (by norm_num)
    (by simpa only [← strip_domain_eq] using hf.smooth n) hb (hz n)

/-- `full_regular_of_class` for families bounded by the weight times the envelope, which is at most
one. -/
private theorem full_regular_of_envelope_class {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Index B N0) {f : ℕ → FullPoint → E} {α : ℝ}
    (hf : MemClass SelectedSignedStageControls.fullStrip
      (fun n x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
        SelectedSignedStageControls.envelope l n x) α f)
    (hz : ∀ n x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      radius x ∉ Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f n x = 0) (n : ℕ) :
    ContDiffOn ℝ ∞ (f n) (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) ∧
      ∀ m x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
        (radius x = PrimaryTargetBounds.leftRadius SelectedPrimary.nominal ∨
          radius x = PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) →
        iteratedFDeriv ℝ m (f n) x = 0 := by
  apply full_regular_of_class
    (hf.mono_weight (fun _ _ _ ↦ Real.sqrt_nonneg _) (fun m x _ ↦ ?_)) hz n
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (SelectedPrimaryBounds.fullEnvelope_le_one (l.2, l.1) m x)

/-! ## Whole-domain regularity of the signed fields -/

/-- The signed copy family of label `l` for a request, on the primary strip. -/
noncomputable def signedCopies (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) :
    PeriodizedWaveBounds.CopyData FullPoint Frequency :=
  (SelectedSignedStageControls.parameters l).copyData SelectedPrimaryBounds.strip request

/-- Outside the open radial window the common amplitude and pressure of the signed copies vanish. -/
theorem signed_common_raw_zero_outside (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) (n : ℕ)
    {x : FullPoint} (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
    (hout : radius x ∉ Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    (signedCopies l request).common.amplitude n x = 0 ∧
      (signedCopies l request).common.pressure n x = 0 := by
  have hz := fun k ↦ signed_raw_zero_outside l SelectedPrimaryBounds.strip request n k hx hout
  constructor
  · change (∑' k,
      ((SelectedSignedStageControls.parameters l).copyData
        SelectedPrimaryBounds.strip request).cutoff n k x •
      ((SelectedSignedStageControls.parameters l).copyData
        SelectedPrimaryBounds.strip request).amplitude n k x) = 0
    simp only [fun k ↦ (hz k).1, smul_zero, tsum_zero]
  · change (∑' k,
      (((SelectedSignedStageControls.parameters l).copyData
        SelectedPrimaryBounds.strip request).cutoff n k x : ℂ) *
      ((SelectedSignedStageControls.parameters l).copyData
        SelectedPrimaryBounds.strip request).pressure n k x) = 0
    simp only [fun k ↦ (hz k).2, mul_zero, tsum_zero]

/-- Outside the closed radial window the common amplitude and pressure of the signed copies have
zero germs. -/
private theorem signed_common_raw_zero_germ (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) (n : ℕ)
    {x : FullPoint} (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
    (hout : radius x ∉ Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    ((signedCopies l request).common.amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      ((signedCopies l request).common.pressure n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  have hΩ := SelectedWaveRegularity.fullDomain_open SelectedPrimary.standardRegion
  have hc := (radius_smooth.contDiffAt (hΩ.mem_nhds hx)).continuousAt
  have hz : ∀ᶠ y in 𝓝 x,
      (signedCopies l request).common.amplitude n y = 0 ∧
        (signedCopies l request).common.pressure n y = 0 := by
    filter_upwards [hΩ.mem_nhds hx, hc (isClosed_Icc.isOpen_compl.mem_nhds hout)] with y hy hr
    exact signed_common_raw_zero_outside l request n hy
      (fun hi ↦ hr ⟨hi.1.le, hi.2.le⟩)
  exact ⟨hz.mono (fun _ h ↦ h.1), hz.mono (fun _ h ↦ h.2)⟩

/-- Where the radial coordinate is nonpositive, the normalized radius is nonpositive, hence
outside the closed radial window. -/
theorem radius_notMem_Icc_of_nonpos {x : FullPoint}
    (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) (hr : x.1.1 ≤ 0) :
    radius x ∉ Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) := fun hi ↦
  (div_nonpos_of_nonpos_of_nonneg hr (VariableGaugeMean.qLength_pos
    SelectedPrimary.standardRegion.coord_pos SelectedPrimary.standardRegion.coord_lt_one
      (SelectedPrimary.standardRegion.time_pos _ hx.1)).le).not_gt
    ((PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal).trans_le hi.1)

/-- At nonpositive radial coordinate the common amplitude and pressure have zero germs. -/
private theorem signed_common_zero_germ_nonpositive (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) (n : ℕ)
    {x : FullPoint} (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
    (hr : x.1.1 ≤ 0) :
    ((signedCopies l request).common.amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      ((signedCopies l request).common.pressure n =ᶠ[𝓝 x] fun _ ↦ 0) :=
  signed_common_raw_zero_germ l request n hx (radius_notMem_Icc_of_nonpos hx hr)

/-- The common signed amplitude is smooth on the full domain with zero jets on the radial edges. -/
theorem signed_raw_full_regular (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) {α : ℝ}
    (ha : MemClass SelectedSignedStageControls.fullStrip
      (fun n x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
        SelectedSignedStageControls.envelope l n x) α (signedCopies l request).common.amplitude)
    (n : ℕ) :
    ContDiffOn ℝ ∞ ((signedCopies l request).common.amplitude n)
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) ∧
      ∀ m x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
        (radius x = PrimaryTargetBounds.leftRadius SelectedPrimary.nominal ∨
          radius x = PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) →
        iteratedFDeriv ℝ m ((signedCopies l request).common.amplitude n) x = 0 :=
  full_regular_of_envelope_class l ha
    (fun n _ hx ho ↦ (signed_common_raw_zero_outside l request n hx ho).1) n

/-- The common signed pressure is smooth on the full domain with zero jets on the radial edges. -/
private theorem signed_pressure_full_regular (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) {α : ℝ}
    (hp : MemClass SelectedSignedStageControls.fullStrip
      (fun n x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
        SelectedSignedStageControls.envelope l n x) α (signedCopies l request).common.pressure)
    (n : ℕ) :
    ContDiffOn ℝ ∞ ((signedCopies l request).common.pressure n)
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) ∧
      ∀ m x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
        (radius x = PrimaryTargetBounds.leftRadius SelectedPrimary.nominal ∨
          radius x = PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) →
        iteratedFDeriv ℝ m ((signedCopies l request).common.pressure n) x = 0 :=
  full_regular_of_envelope_class l hp
    (fun n _ hx ho ↦ (signed_common_raw_zero_outside l request n hx ho).2) n

/-- The part of the full domain with positive radial coordinate and positive time. -/
noncomputable def positiveDomain : Set FullPoint :=
  SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion ∩
    SelectedPrimaryCoherence.positiveRadialChart

/-- The positive domain is open. -/
theorem positiveDomain_open : IsOpen positiveDomain :=
  (SelectedWaveRegularity.fullDomain_open SelectedPrimary.standardRegion).inter
    SelectedPrimaryCoherence.isOpen_positiveRadialChart

/-- A function smooth on the positive domain with zero germs at nonpositive radius is smooth on the
full domain. -/
theorem smooth_of_positive_or_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : FullPoint → E} (hf : ContDiffOn ℝ ∞ f positiveDomain)
    (hz : ∀ x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      x.1.1 ≤ 0 → f =ᶠ[𝓝 x] fun _ ↦ 0) :
    ContDiffOn ℝ ∞ f (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hr : 0 < x.1.1
  · exact hf.contDiffAt (positiveDomain_open.mem_nhds
      ⟨hx, hr, SelectedPrimary.standardRegion.time_pos _ hx.1⟩)
  · exact contDiffAt_const.congr_of_eventuallyEq (hz x hx (le_of_not_gt hr))

/-- The normalized vector-potential coefficient of the common signed amplitude in band `n`. -/
private noncomputable def signedNormal (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) (n : ℕ) :
    FullPoint → HarmonicCalculus.ComplexVector :=
  CurlClassBounds.coefficient ((SelectedSignedStageControls.parameters l).base.radius n)
    ((SelectedSignedStageControls.parameters l).directions.radialField n)
    (fun _ ↦ (SelectedSignedStageControls.parameters l).directions.angular)
    ((SelectedSignedStageControls.parameters l).directions.axialField
      SelectedSignedStageControls.fullStrip n)
    ((SelectedSignedStageControls.parameters l).base.phase n)
      ((signedCopies l request).common.amplitude n)

/-- The curl-corrected common signed amplitude. -/
noncomputable def signedCorrected (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) :
    LinearWaveBounds.WaveCoefficients FullPoint :=
  (signedCopies l request).commonCorrected SelectedSignedStageControls.fullStrip
    (SelectedSignedStageControls.parameters l).directions

/-- The signed cylindrical frame is a smooth geometry on the positive domain. -/
theorem positive_geometry (l : Index B N0) (n : ℕ) :
    CurlClassBounds.CylindricalGeometry positiveDomain
      ((SelectedSignedStageControls.parameters l).base.radius n)
      ((SelectedSignedStageControls.parameters l).directions.radialField n)
      (fun _ ↦ (SelectedSignedStageControls.parameters l).directions.angular)
      ((SelectedSignedStageControls.parameters l).directions.axialField
        SelectedSignedStageControls.fullStrip n) :=
  LocalizedCurlRealization.geometry_restrict
    (SelectedPrimaryCoherence.piece_geometry SelectedPrimary.standardRegion B n)
    positiveDomain_open inter_subset_right

/-- The signed phase is smooth on the positive domain. -/
theorem positive_phase (l : Index B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((SelectedSignedStageControls.parameters l).base.phase n) positiveDomain :=
  (SelectedPrimaryCoherence.chart_phase_smooth l.2 l.1 n).mono inter_subset_right

/-- Outside the closed radial window the corrected signed amplitude has a zero germ. -/
private theorem signed_corrected_zero_germ (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) (n : ℕ)
    {x : FullPoint} (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
    (hout : radius x ∉ Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    (signedCorrected l request).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hh := ParticularWaveAssembly.realizedCoefficient_germ
    (signed_common_raw_zero_germ l request n hx hout).1
    ((SelectedSignedStageControls.parameters l).base.frequency n)
    ((SelectedSignedStageControls.parameters l).base.radius n)
    ((SelectedSignedStageControls.parameters l).directions.radialField n)
    (fun _ ↦ (SelectedSignedStageControls.parameters l).directions.angular)
    ((SelectedSignedStageControls.parameters l).directions.axialField
      SelectedSignedStageControls.fullStrip n)
    ((SelectedSignedStageControls.parameters l).base.phase n)
  simp only [PeriodizedWaveBounds.realizedCoefficient_zero] at hh ⊢
  exact hh

/-- The corrected common signed amplitude is smooth on the full domain. -/
private theorem signed_corrected_smooth (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) {α : ℝ}
    (ha : MemClass SelectedSignedStageControls.fullStrip
      (fun n x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
        SelectedSignedStageControls.envelope l n x) α (signedCopies l request).common.amplitude)
    (n : ℕ) : ContDiffOn ℝ ∞ ((signedCorrected l request).amplitude n)
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) := by
  -- The signed normal coefficient is smooth on the full domain.
  have hn : ContDiffOn ℝ ∞ (signedNormal l request n)
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) := by
    apply smooth_of_positive_or_zero
    · exact CurlClassBounds.normalCoefficient_contDiffOn
        (CurlClassBounds.phaseNormal_contDiffOn (positive_geometry l n) (positive_phase l n))
        ((signed_raw_full_regular l request ha n).1.mono inter_subset_left)
        (fun _ hx ↦
          SelectedPrimaryCoherence.piece_normal_ne SelectedPrimary.standardRegion l.2 l.1 n hx.2)
    · intro x hx hr
      filter_upwards [(signed_common_raw_zero_germ l request n hx
        (radius_notMem_Icc_of_nonpos hx hr)).1] with y hy
      simp only [signedNormal, CurlClassBounds.coefficient, hy,
        PeriodizedWaveBounds.normalCoefficient_zero]
  apply smooth_of_positive_or_zero
  · have G := positive_geometry l n
    have hc := CurlClassBounds.cylindricalCurl_contDiffOn G.isOpen (G.radius_smooth.inv G.radius_ne)
      G.radial_smooth G.angular_smooth G.axial_smooth
      (hn.mono inter_subset_left)
    exact ((signed_raw_full_regular l request ha n).1.mono inter_subset_left).add
      ((hc.const_smul Complex.I).const_smul
        (1 / (SelectedSignedStageControls.parameters l).base.frequency n))
  · intro x hx hr
    exact signed_corrected_zero_germ l request n hx (radius_notMem_Icc_of_nonpos hx hr)

/-- The real oscillation `Re(a e^{i λ Φ})` of an amplitude family with the signed frequency and
phase. -/
noncomputable def signedField (l : Index B N0)
    (a : ℕ → FullPoint → HarmonicCalculus.ComplexVector) :
    CorrectionState.Oscillation Point := fun n x i ↦
  (vectorMode ((SelectedSignedStageControls.parameters l).base.frequency n)
    ((SelectedSignedStageControls.parameters l).base.phase n) (a n) x i).re

/-- `signedField l a` is angularly smooth when `a` is smooth on the full domain and vanishes near
nonpositive radius. -/
private theorem signedField_smooth (l : Index B N0)
    (a : ℕ → FullPoint → HarmonicCalculus.ComplexVector) (ha : ∀ n,
      ContDiffOn ℝ ∞ (a n) (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion))
    (hz : ∀ n x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      x.1.1 ≤ 0 → a n =ᶠ[𝓝 x] fun _ ↦ 0) :
    WaveStateRegularity.AngularSmooth
      (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier) (signedField l a) := by
  intro n i
  apply smooth_of_positive_or_zero
  · exact Complex.reCLM.contDiff.comp_contDiffOn
      (HarmonicCalculus.contDiffOn_mode _ (positive_phase l n)
        ((ContinuousLinearMap.proj i : HarmonicCalculus.ComplexVector →L[ℝ]
          ℂ).contDiff.comp_contDiffOn
          ((ha n).mono inter_subset_left)))
  · intro x hx hr
    filter_upwards [hz n x hx hr] with y hy
    simp only [signedField, vectorMode, HarmonicCalculus.mode, hy, Pi.zero_apply, zero_mul]
    rfl

/-- `signedField l a` is supported in the radial band when `a` has zero germs outside the closed
radial window. -/
private theorem signedField_support (l : Index B N0)
    (a : ℕ → FullPoint → HarmonicCalculus.ComplexVector)
    (hz : ∀ n x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      radius x ∉ Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → a n =ᶠ[𝓝 x] fun _ ↦ 0) :
    WaveStateRegularity.WaveSupport SelectedPrimary.standardRegion
      (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) (signedField l a) := by
  intro n θ i x hx hn
  by_contra hout
  have hq := VariableGaugeMean.qLength_pos SelectedPrimary.standardRegion.coord_pos
    SelectedPrimary.standardRegion.coord_lt_one (SelectedPrimary.standardRegion.time_pos _ hx)
  have hr : radius (x, θ) ∉ Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) := by
    intro h
    apply hout
    exact ⟨by simpa only [mul_comm] using (le_div_iff₀ hq).mp h.1,
      by simpa only [mul_comm] using (div_le_iff₀ hq).mp h.2⟩
  have he := (hz n (x, θ) ⟨hx, mem_univ _⟩ hr).eq_of_nhds
  apply hn
  simp only [signedField, vectorMode, HarmonicCalculus.mode, he, Pi.zero_apply, zero_mul]
  rfl

/-- The exact signed block for the full request is angularly smooth on the slow domain. -/
theorem signed_exact_smooth (l : Index B N0) (P : SignedStressPrimitive.Patch) (coord : ℝ)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) {α : ℝ}
    (ha : MemClass SelectedSignedStageControls.fullStrip
      (fun n x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
        SelectedSignedStageControls.envelope l n x) α
      (signedCopies l
        (LocalSignedRequest.fullRequest
          SelectedPrimaryBounds.strip P coord c u)).common.amplitude) :
    WaveStateRegularity.AngularSmooth
      (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier)
      ((SelectedSignedStageControls.parameters l).exactBlock SelectedPrimaryBounds.strip
        (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).oscillation := by
  rw [(signedAngles l SelectedPrimaryBounds.strip P coord c u).block_eq_mode]
  apply signedField_smooth l
  · exact signed_corrected_smooth l _ ha
  · intro n x hx hr
    exact signed_corrected_zero_germ l _ n hx (radius_notMem_Icc_of_nonpos hx hr)

/-- The exact signed block for the full request is supported in the radial band. -/
theorem signed_exact_support (l : Index B N0) (P : SignedStressPrimitive.Patch) (coord : ℝ)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) :
    WaveStateRegularity.WaveSupport SelectedPrimary.standardRegion
      (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
      ((SelectedSignedStageControls.parameters l).exactBlock SelectedPrimaryBounds.strip
        (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).oscillation := by
  rw [(signedAngles l SelectedPrimaryBounds.strip P coord c u).block_eq_mode]
  exact signedField_support l _ (fun n _ hx hr ↦ signed_corrected_zero_germ l _ n hx hr)

/-- The tangent signed block is the signed field of the uncorrected common amplitude. -/
private theorem signed_tangent_eq_field (l : Index B N0) (P : SignedStressPrimitive.Patch)
    (coord : ℝ) (c : CorrectionState.Context Point) (u : CorrectionState.State Point) :
    ((SelectedSignedStageControls.parameters l).tangentBlock SelectedPrimaryBounds.strip
      (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).oscillation =
    signedField l
      (signedCopies l
        (LocalSignedRequest.fullRequest
          SelectedPrimaryBounds.strip P coord c u)).common.amplitude := by
  let h := signedAngles l SelectedPrimaryBounds.strip P coord c u
  have ha (n : ℕ) := (signedCopies l (LocalSignedRequest.fullRequest
      SelectedPrimaryBounds.strip P coord c u)).common_amplitude_invariant
      ((0 : Point), 1) (fun n i ↦ h.cutoff i n) h.raw_invariant n
  funext n x i
  rw [CorrectionStep.PeriodizedSignedParameters.tangentBlock, SignedWaveUpdate.blockOfCoefficients,
    SignedWaveUpdate.coefficientBlock_velocity]
  have hphase := h.phase_split n x
  have hc := HarmonicFields.character_eq_carrier 1
    ((SelectedSignedStageControls.parameters l).base.frequency n)
    ((SelectedSignedStageControls.parameters l).base.phase n) x
  simp only [Int.cast_one, mul_one] at hc
  change Complex.re (_ * HarmonicFields.character 1
    ((SelectedSignedStageControls.parameters l).base.frequency n *
      (SelectedSignedStageControls.parameters l).base.phase n (x.1, 0) +
      ((SelectedSignedStageControls.parameters l).angularFrequency n : ℝ) * x.2)) =
      Complex.re (_ * HarmonicCalculus.carrier _ _ x)
  rw [← hphase, hc]
  have hi := CopyAngularInvariance.invariant_eq_zeroSlice (ha n) x.1 x.2
  exact congrArg (fun a : HarmonicCalculus.ComplexVector ↦
    (a i * HarmonicCalculus.carrier _ _ x).re) hi.symm

/-- The tangent signed block is angularly smooth on the slow domain. -/
theorem signed_tangent_smooth (l : Index B N0) (P : SignedStressPrimitive.Patch) (coord : ℝ)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) {α : ℝ}
    (ha : MemClass SelectedSignedStageControls.fullStrip
      (fun n x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
        SelectedSignedStageControls.envelope l n x) α
      (signedCopies l
        (LocalSignedRequest.fullRequest
          SelectedPrimaryBounds.strip P coord c u)).common.amplitude) :
    WaveStateRegularity.AngularSmooth
      (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier)
      ((SelectedSignedStageControls.parameters l).tangentBlock SelectedPrimaryBounds.strip
        (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).oscillation := by
  rw [signed_tangent_eq_field]
  exact signedField_smooth l _ (fun n ↦ (signed_raw_full_regular l _ ha n).1)
    (fun n _ hx hr ↦ (signed_common_zero_germ_nonpositive l _ n hx hr).1)

/-- The tangent signed block is supported in the radial band. -/
theorem signed_tangent_support (l : Index B N0) (P : SignedStressPrimitive.Patch) (coord : ℝ)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) :
    WaveStateRegularity.WaveSupport SelectedPrimary.standardRegion
      (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
      ((SelectedSignedStageControls.parameters l).tangentBlock SelectedPrimaryBounds.strip
        (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).oscillation := by
  rw [signed_tangent_eq_field]
  exact signedField_support l _ (fun n _ hx hr ↦ (signed_common_raw_zero_germ l _ n hx hr).1)

/-- The tangent signed block is deck periodic. -/
theorem signed_tangent_periodic (l : Index B N0) (P : SignedStressPrimitive.Patch) (coord : ℝ)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) :
    CorrectionStep.OscillationPeriodic SelectedPrimary.standardRegion.carrier
      ((SelectedSignedStageControls.parameters l).tangentBlock SelectedPrimaryBounds.strip
        (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).oscillation := by
  rw [signed_tangent_eq_field]
  refine SelectedWaveRegularity.mode_periodic (LinearIsometryEquiv.refl ℝ _) _ _ _ fun n ↦ ?_
  by_cases hn : Ordered l n
  · exact .inl fun k ↦ ⟨fun z _ ↦ phase_deck l n hn k z (mem_univ _),
      SelectedWaveRegularity.common_amplitude_translation _ n (deckPermutation l n k)
        (fun i z _ ↦ cutoff_deck l n hn i k z)
        (fun i z _ ↦
          signed_request_amplitude_deck l SelectedPrimaryBounds.strip P coord c u n hn i k z)⟩
  · -- Off an ordered band the slow mask, hence every raw copy amplitude, vanishes.
    refine .inr fun x hx ↦ ?_
    have hz (k : Frequency) := ((SelectedSignedStageControls.parameters l).raw_zero_of_mask
      (s := SelectedPrimaryBounds.strip)
        (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)
      n k x (mask_zero_of_not_ordered l n hn k hx)).1
    change (∑' k, ((SelectedSignedStageControls.parameters l).copyData SelectedPrimaryBounds.strip
      (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).cutoff n k x •
      ((SelectedSignedStageControls.parameters l).copyData SelectedPrimaryBounds.strip
        (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).amplitude n
          k x) = 0
    simp only [hz, smul_zero, tsum_zero]

/-- The harmonic velocity coefficients of the exact signed block are smooth on the slow domain. -/
theorem signed_exact_coefficients_smooth (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) {α : ℝ}
    (ha : MemClass SelectedSignedStageControls.fullStrip
      (fun n x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
        SelectedSignedStageControls.envelope l n x) α (signedCopies l request).common.amplitude)
    (n : ℕ) (i : Fin 3) :
    HarmonicResidual.SmoothCoefficients
    (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier)
      (((SelectedSignedStageControls.parameters l).exactBlock
        SelectedPrimaryBounds.strip request).velocity n i) := by
  apply LocalSignedRequest.smooth_conjugatePair
  exact ((contDiffOn_pi.mp (signed_corrected_smooth l request ha n)) i).comp
    (HarmonicWaveInteraction.inclusion (D := Point)).contDiff.contDiffOn (fun _ hx ↦
      ⟨hx, mem_univ _⟩)

/-- The harmonic pressure coefficients of the exact signed block are smooth on the slow domain. -/
theorem signed_pressure_coefficients_smooth (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) {α : ℝ}
    (hp : MemClass SelectedSignedStageControls.fullStrip
      (fun n x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
        SelectedSignedStageControls.envelope l n x) α (signedCopies l request).common.pressure)
    (n : ℕ) :
    HarmonicResidual.SmoothCoefficients
    (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier)
      (((SelectedSignedStageControls.parameters l).exactBlock
        SelectedPrimaryBounds.strip request).pressure n) := by
  apply LocalSignedRequest.smooth_conjugatePair
  exact (signed_pressure_full_regular l request hp n).1.comp
    (HarmonicWaveInteraction.inclusion (D := Point)).contDiff.contDiffOn (fun _ hx ↦
      ⟨hx, mem_univ _⟩)

/-- The harmonic velocity coefficients of the Gaussian signed block are smooth on the slow
domain. -/
theorem signed_gaussian_coefficients_smooth (l : Index B N0)
    (request : ℕ → FullPoint → Vec2) {α : ℝ}
    (hg : MemClass SelectedSignedStageControls.fullStrip
      (fun _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α
      ((signedCopies l request).globalGaussian
        (SelectedSignedStageControls.parameters l).directions))
    (n : ℕ) (i : Fin 3) :
    HarmonicResidual.SmoothCoefficients
    (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier)
      (((SelectedSignedStageControls.parameters l).gaussianBlock
        SelectedPrimaryBounds.strip request).velocity n i) := by
  -- Outside the open radial window every raw copy amplitude, hence the global Gaussian, vanishes.
  have hzero (n : ℕ) (x : FullPoint)
      (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
      (hout : radius x ∉ Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
      (signedCopies l request).globalGaussian (SelectedSignedStageControls.parameters l).directions
        n x = 0 := by
    have hz :=
      fun k ↦ (signed_raw_zero_outside l SelectedPrimaryBounds.strip request n k hx hout).1
    simp only [PeriodizedWaveBounds.CopyData.globalGaussian,
      PeriodizedWaveBounds.CopyData.globalTail,
      PeriodizedWaveBounds.copySum, PeriodizedWaveBounds.CopyData.localTail, signedCopies,
      CorrectionStep.PeriodizedSignedParameters.copyData] at *
    simp only [hz, smul_zero, tsum_zero, add_zero]
  apply LocalSignedRequest.smooth_conjugatePair
  exact ((contDiffOn_pi.mp (full_regular_of_class hg (fun n _ hx ho ↦
    hzero n _ hx ho) n).1) i).comp
    (HarmonicWaveInteraction.inclusion (D := Point)).contDiff.contDiffOn (fun _ hx ↦
      ⟨hx, mem_univ _⟩)

/-- The projection `(p, θ) ↦ (p, 0)`. -/
private noncomputable def zeroAngle : FullPoint →L[ℝ] FullPoint :=
  (ContinuousLinearMap.fst ℝ Point ℝ).prod 0

/-- The oscillatory pressure of the exact signed block is smooth on the full domain. -/
theorem signed_pressure_smooth (l : Index B N0) (P : SignedStressPrimitive.Patch) (coord : ℝ)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) {α : ℝ}
    (hp : MemClass SelectedSignedStageControls.fullStrip
      (fun n x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
        SelectedSignedStageControls.envelope l n x) α
      (signedCopies l
        (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).common.pressure)
    (n : ℕ) : ContDiffOn ℝ ∞
      (((SelectedSignedStageControls.parameters l).exactBlock SelectedPrimaryBounds.strip
        (LocalSignedRequest.fullRequest
          SelectedPrimaryBounds.strip P coord c u)).oscillatoryPressure n)
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) := by
  let h := signedAngles l SelectedPrimaryBounds.strip P coord c u
  let a := signedCopies l (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)
  have he (x : FullPoint) : ((SelectedSignedStageControls.parameters l).exactBlock
      SelectedPrimaryBounds.strip
        (LocalSignedRequest.fullRequest
          SelectedPrimaryBounds.strip P coord c u)).oscillatoryPressure n x =
        (HarmonicCalculus.mode ((SelectedSignedStageControls.parameters l).base.frequency n)
          ((SelectedSignedStageControls.parameters l).base.phase n)
          (fun y ↦ a.common.pressure n (zeroAngle y)) x).re := by
    rw [CorrectionStep.PeriodizedSignedParameters.exactBlock, SignedWaveUpdate.blockOfCoefficients,
      SignedWaveUpdate.coefficientBlock_pressure]
    have hphase := h.phase_split n x
    have hc := HarmonicFields.character_eq_carrier 1
      ((SelectedSignedStageControls.parameters l).base.frequency n)
      ((SelectedSignedStageControls.parameters l).base.phase n) x
    simp only [Int.cast_one, mul_one] at hc
    change Complex.re (a.common.pressure n (x.1, 0) * HarmonicFields.character 1
      ((SelectedSignedStageControls.parameters l).base.frequency n *
        (SelectedSignedStageControls.parameters l).base.phase n (x.1, 0) +
        ((SelectedSignedStageControls.parameters l).angularFrequency n : ℝ) * x.2)) =
      Complex.re (a.common.pressure n (zeroAngle x) * HarmonicCalculus.carrier _ _ x)
    rw [← hphase, hc]
    rfl
  apply (smooth_of_positive_or_zero (f := fun x ↦
    (HarmonicCalculus.mode ((SelectedSignedStageControls.parameters l).base.frequency n)
      ((SelectedSignedStageControls.parameters l).base.phase n)
      (fun y ↦ a.common.pressure n (zeroAngle y)) x).re) ?_ ?_).congr (fun x _ ↦ he x)
  · exact Complex.reCLM.contDiff.comp_contDiffOn
      (HarmonicCalculus.contDiffOn_mode _ (positive_phase l n)
        (((signed_pressure_full_regular l _ hp n).1.comp zeroAngle.contDiff.contDiffOn
          (fun _ hx ↦ ⟨And.left hx, mem_univ _⟩)).mono inter_subset_left))
  · intro x hx hr
    have hz := ((signed_common_zero_germ_nonpositive l
      (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u) n (x := zeroAngle x)
        ⟨hx.1, mem_univ _⟩ hr).2).comp_tendsto
      zeroAngle.continuous.continuousAt
    filter_upwards [hz] with y hy
    change a.common.pressure n (zeroAngle y) = 0 at hy
    simp only [HarmonicCalculus.mode, hy, zero_mul]
    rfl

end NavierStokes.SelectedWaveRegularityData
