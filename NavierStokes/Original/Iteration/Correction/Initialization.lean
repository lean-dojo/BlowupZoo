/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Initialization.CommonWindow

/-!
# Periodized primary waves and their finite family

This is the last part of the initialization in Proposition 9.5. The chosen primary waves are
periodized on the auxiliary torus, their margins and copy cells are fixed, the finite family of
active labels is formed on the standard region, and the coefficients of the resulting initial
state are identified.

## Main definitions

* `SelectedPrimary.uncutAmplitude`, `SelectedPrimary.uncutPressure`: the periodized amplitude
  and pressure before the Gaussian cutoff.
* `SelectedPrimary.activeLabels`: the active labels at a stage.
* `SelectedPrimary.chartCoefficients`, `SelectedPrimary.piece`: the chart wave coefficients and
  the primary piece of a label.

## Main results

* `SelectedPrimary.periodic_cutoff_amplitude`: inside the profile radius window the periodic
  Gaussian times the uncut amplitude is the common amplitude.
* `SelectedPrimary.activeLabels_cover`: every label active near a point of the standard strip
  is an active label.
* `SelectedPrimary.chartCoefficients_amplitude_copies`: the chart amplitude is the sum over
  torus copies.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.5: the state at stage 0 built from the fixed base and the curls of the primary
  potentials.
-/

noncomputable section

namespace NavierStokes.CorrectionInitialization

open Set Filter MeasureTheory CorrectionState MovingMomentBounds
open scoped BigOperators ContDiff Topology InnerProductSpace

namespace SelectedPrimary

open Set Function
open scoped ContDiff Topology

section Periodization

open Set Function Filter
open scoped ContDiff Topology BigOperators

variable {B N0 : ℕ}

/-- The raw velocity of column `j` times the outer cutoff in the pulse coordinates. -/
noncomputable def outerRawVelocity (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native) : ℝ^3 :=
  PrimaryCopyBounds.pulseCutoff (pulseCoordinates L x).2 • rawVelocity j L x

/-- The outer raw velocity extended past the wave edge on the native domain. -/
noncomputable def attachedRawVelocity (j : Fin 2) (L : Label B N0) :
    SelectedSignedGeometry.Native → ℝ^3 :=
  WaveEdgeExtension.nativeExtension nominal (outerRawVelocity j L)

/-- The periodized amplitude before the Gaussian cutoff: the sum over torus copies of
the attached raw velocity. -/
noncomputable def uncutAmplitude (j : Fin 2) (L : Label B N0)
    (p : PhaseCalculus.Slow) (Y : Plane) : HarmonicCalculus.ComplexVector :=
  ∑' k : TorusInverse.Frequency,
    CurlClassBounds.complexify (attachedRawVelocity j L (p, (geometry j L).coordinates k Y))

/-- The Gaussian cutoff in the periodic clock, as a function on the auxiliary torus. -/
noncomputable def periodicGaussian (j : Fin 2) (L : Label B N0) (Y : Plane) : ℝ :=
  GaussianTailFlat.profile
    (PeriodicPhaseAssembly.periodicClock (geometry j L) (clockWindow L).cutoff Y /
        (phases B N0 0).L L)

/-- The periodic Gaussian is smooth. -/
theorem periodicGaussian_smooth (j : Fin 2) (L : Label B N0) :
    ContDiff ℝ ∞ (periodicGaussian j L) :=
  GaussianTailFlat.profile_contDiff.comp
    ((PeriodicPhaseAssembly.periodicClock_contDiff (geometry j L) (clockWindow L)).div_const _)

/-- The quotient map to the auxiliary torus is injective on the outer clock window. -/
theorem clockWindow_injective (j : Fin 2) (L : Label B N0) :
    InjOn TorusAverages.quotientPoint
      ((fun z ↦ (geometry j L).center + (geometry j L).basis z) '' (clockWindow L).outer) := by
  have hn := ((choice B N0).prepared.large (BaseChartJets.cellBand L) L.property).four_le
  exact SelectedSignedGeometry.clockWindow_injective slots vectors_det
    (l := PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j)
    outgoing.data.h_pos.le hn (ChartScales.nativeIndex h (BaseChartJets.cellBand L))

/-- The raw velocity is supported in the transverse slot `(-radius, radius)`. -/
theorem rawVelocity_transverse (j : Fin 2) (L : Label B N0) (x : SelectedSignedGeometry.Native)
    (hx : rawVelocity j L x ≠ 0) : x.2.1 ∈ Ioo (-slots.radius) slots.radius := by
  have hc : PartitionedCovariance.cutoff slots.radius x.2.1 ≠ 0 := by
    intro hz
    apply hx
    simp [rawVelocity, PartitionedCovariance.amplitude, hz]
  rw [← PartitionedCovariance.cutoff_support slots.radius_pos]
  exact hc

/-- The outer raw velocity is supported in the core of the clock window. -/
theorem mem_core_of_outerRawVelocity_ne_zero (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native)
    (hx : outerRawVelocity j L x ≠ 0) : x.2 ∈ (clockWindow L).core := by
  have hu : rawVelocity j L x ≠ 0 := by
    intro hz
    apply hx
    simp [outerRawVelocity, hz]
  have ho : PrimaryCopyBounds.pulseCutoff (pulseCoordinates L x).2 ≠ 0 := by
    intro hz
    apply hx
    simp [outerRawVelocity, hz]
  have hs := PrimaryCopyBounds.pulseCutoff_support (subset_tsupport _ ho)
  have hτ : (pulseCoordinates L x).2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht := rawVelocity_transverse j L x hu
  have hL := (phases B N0 0).L_pos L
  refine ⟨⟨ht.1.le, ht.2.le⟩, ?_⟩
  change x.2.2 ∈ Icc 0 ((phases B N0 0).L L)
  constructor
  · have hh := (lt_div_iff₀ hL).mp hτ.1
    simpa only [zero_mul] using hh.le
  · exact ((div_lt_one hL).mp hτ.2).le

/-- The cut velocity is the Gaussian times the outer raw velocity. -/
theorem cutVelocity_eq_outer (j : Fin 2) (L : Label B N0) (x : SelectedSignedGeometry.Native) :
    cutVelocity j L x = gaussian L x • outerRawVelocity j L x := by
  simp only [cutVelocity, gaussian, outerRawVelocity, smul_smul,
    PrimaryCopyBounds.profile_mul_pulseCutoff]

/-- On the core of the clock window, the periodic Gaussian agrees with the Gaussian of
the copy. -/
theorem periodicGaussian_eq_on_core (j : Fin 2) (L : Label B N0) (p : PhaseCalculus.Slow)
    (Y : Plane) (k : TorusInverse.Frequency)
    (hcore : (geometry j L).coordinates k Y ∈ (clockWindow L).core) :
    periodicGaussian j L Y = gaussian L (p, (geometry j L).coordinates k Y) := by
  have hg := PeriodicPhaseAssembly.periodicClock_germ (P := PhaseCalculus.Slow)
    (geometry (B := B) (N0 := N0) j L) (clockWindow (B := B) (N0 := N0) L)
    (clockWindow_injective (B := B) (N0 := N0) j L) k (z := (p, Y)) hcore
  have hc := hg.self_of_nhds
  dsimp only at hc
  unfold periodicGaussian gaussian pulseCoordinates
  rw [hc]

/-- The same periodic cutoff identity applies to a primary or signed native
coefficient; only the native support is used. -/
private theorem periodic_cutoff_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 2) (L : Label B N0) (p : PhaseCalculus.Slow) (Y : Plane)
    (f : TorusInverse.Frequency → E)
    (hs : ∀ k, f k ≠ 0 → (geometry j L).coordinates k Y ∈ (clockWindow L).core) :
    periodicGaussian j L Y • (∑' k, f k) =
      ∑' k, gaussian L (p, (geometry j L).coordinates k Y) • f k := by
  rw [← tsum_const_smul'']
  apply tsum_congr
  intro k
  by_cases hz : f k = 0
  · simp only [hz, smul_zero]
  · rw [periodicGaussian_eq_on_core j L p Y k (hs k hz)]

/-- Inside the profile radius window, the periodic Gaussian times the uncut amplitude is
the common amplitude. -/
theorem periodic_cutoff_amplitude (j : Fin 2) (L : Label B N0) (p : PhaseCalculus.Slow)
    (hp : PrimaryTargetBounds.profileRadius h p ∈
      Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal))
    (Y : Plane) :
    periodicGaussian j L Y • uncutAmplitude j L p Y = commonAmplitude j L p Y := by
  unfold uncutAmplitude commonAmplitude
  simp_rw [attachedRawVelocity,
    WaveEdgeExtension.nativeExtension_inside nominal (outerRawVelocity j L) (x := (p, _)) hp,
    cutVelocity_eq_outer, map_smul]
  apply periodic_cutoff_sum
  intro k hk
  apply mem_core_of_outerRawVelocity_ne_zero j L (p, (geometry j L).coordinates k Y)
  intro hz
  exact hk (by rw [hz, map_zero])

/-- The raw pressure of column `j` times the outer cutoff in the pulse coordinates. -/
noncomputable def outerRawPressure (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native) : ℂ :=
  PrimaryCopyBounds.pulseCutoff (pulseCoordinates L x).2 • rawPressure j L x

/-- The outer raw pressure extended past the wave edge on the native domain. -/
noncomputable def attachedRawPressure (j : Fin 2) (L : Label B N0) :
    SelectedSignedGeometry.Native → ℂ :=
  WaveEdgeExtension.nativeExtension nominal (outerRawPressure j L)

/-- The periodized pressure before the Gaussian cutoff. -/
noncomputable def uncutPressure (j : Fin 2) (L : Label B N0)
    (p : PhaseCalculus.Slow) (Y : Plane) : ℂ :=
  ∑' k : TorusInverse.Frequency, attachedRawPressure j L (p, (geometry j L).coordinates k Y)

/-- The raw pressure vanishes where the raw velocity does. -/
theorem rawPressure_zero_of_velocity_zero (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native) (hz : rawVelocity j L x = 0) : rawPressure j L x = 0 := by
  unfold rawPressure ParticularWaveBounds.projectedPressure
  dsimp only
  rw [hz, map_zero]
  simp [TangentProjection.pressureCoefficient]

/-- The outer raw pressure is supported in the core of the clock window. -/
private theorem mem_core_of_outerRawPressure_ne_zero (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native)
    (hx : outerRawPressure j L x ≠ 0) : x.2 ∈ (clockWindow L).core := by
  have hu : rawVelocity j L x ≠ 0 := by
    intro hz
    have hp := rawPressure_zero_of_velocity_zero j L x hz
    exact hx (by simp [outerRawPressure, hp])
  have ho : PrimaryCopyBounds.pulseCutoff (pulseCoordinates L x).2 ≠ 0 := by
    intro hz
    exact hx (by simp [outerRawPressure, hz])
  exact mem_core_of_outerRawVelocity_ne_zero j L x (smul_ne_zero ho hu)

/-- The closed margins of the band extension, taken from the chosen parameters. -/
noncomputable def closedMargins (B N0 : ℕ) :
    NativeBandExtension.ClosedMargins certificate modulation (choice B N0).prepared radialVector
        temporalVector where
  gap := (choice B N0).detGap
  entry := (choice B N0).entryBound
  lower := (choice B N0).inverseLower
  gap_pos := (choice B N0).detGap_pos
  entry_one := (choice B N0).entryBound_ge_one
  lower_pos := (choice B N0).inverseLower_pos
  covariance := (choice B N0).covariance

/-- The pre-outer band velocity is the raw velocity. -/
private theorem preOuterVelocity_eq (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native) :
    NativeBandExtension.preOuterVelocity certificate modulation (choice B N0).prepared
      slots.radius_pos radialVector temporalVector j L x = rawVelocity j L x := by
  rw [rawVelocity_eq_native]
  rfl

/-- The pre-outer band pressure is the raw pressure. -/
private theorem preOuterPressure_eq (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native) :
    NativeBandExtension.preOuterPressure certificate modulation (choice B N0).prepared
      slots.radius_pos radialVector temporalVector j L x = rawPressure j L x := by
  rw [NativeBandExtension.preOuterPressure_eq_phasePressure]
  have hf : NativeBandExtension.preOuterVelocity certificate modulation (choice B N0).prepared
      slots.radius_pos radialVector temporalVector j = (fun L ↦ rawVelocity j L) := by
    funext L x
    exact preOuterVelocity_eq j L x
  rw [hf]
  exact phasePressure_eq_raw B N0 j L x

/-- The band velocity is the outer raw velocity. -/
theorem bandVelocity_eq (j : Fin 2) (L : Label B N0) :
    NativeBandExtension.bandVelocity certificate modulation (choice B N0).prepared
      slots.radius_pos radialVector temporalVector j L = outerRawVelocity j L := by
  funext x
  rw [NativeBandExtension.bandVelocity_eq_outer, preOuterVelocity_eq]
  rfl

/-- The band pressure is the outer raw pressure. -/
theorem bandPressure_eq (j : Fin 2) (L : Label B N0) :
    NativeBandExtension.bandPressure certificate modulation (choice B N0).prepared
      slots.radius_pos radialVector temporalVector j L = outerRawPressure j L := by
  funext x
  rw [NativeBandExtension.bandPressure_eq_outer, preOuterPressure_eq]
  rfl

/-- The pre-outer band velocity has native jets. -/
theorem preOuterVelocity_jets (B N0 : ℕ) (j : Fin 2) :
    PrimaryCopyBounds.NativeJets
      (SelectedSignedGeometry.nativeDomain certificate modulation (choice B N0).prepared)
      (NativeBandExtension.velocityWeight certificate modulation (choice B N0).prepared
          slots.radius_pos j)
      (NativeBandExtension.preOuterVelocity certificate modulation (choice B N0).prepared
        slots.radius_pos radialVector temporalVector j) := by
  have hf : NativeBandExtension.preOuterVelocity certificate modulation (choice B N0).prepared
      slots.radius_pos radialVector temporalVector j = (fun L ↦ rawVelocity j L) := by
    funext L x
    exact preOuterVelocity_eq j L x
  rw [hf]
  change PrimaryCopyBounds.NativeJets (nativeChart B N0).native
    (fun L x ↦ Real.sqrt (ChartScales.epsilon h (BaseChartJets.cellBand L)) *
      Real.sqrt ((nativeChart B N0).weight L x) *
        PrimaryCopyBounds.pulseEnvelope (phases B N0) (nativeChart B N0).coordinate j L x)
    (fun L ↦ rawVelocity j L)
  simpa only [nativeEnvelope, mul_assoc] using rawVelocity_jets B N0 j

/-- The pre-outer band pressure has native jets. -/
theorem preOuterPressure_jets (B N0 : ℕ) (j : Fin 2) :
    PrimaryCopyBounds.NativeJets
      (SelectedSignedGeometry.nativeDomain certificate modulation (choice B N0).prepared)
      (NativeBandExtension.pressureWeight certificate modulation (choice B N0).prepared
          slots.radius_pos j)
      (NativeBandExtension.preOuterPressure certificate modulation (choice B N0).prepared
        slots.radius_pos radialVector temporalVector j) := by
  have hf : NativeBandExtension.preOuterPressure certificate modulation (choice B N0).prepared
      slots.radius_pos radialVector temporalVector j = (fun L ↦ rawPressure j L) := by
    funext L x
    exact preOuterPressure_eq j L x
  rw [hf]
  change PrimaryCopyBounds.NativeJets (nativeChart B N0).native
    (fun L x ↦ ChartScales.epsilon h (BaseChartJets.cellBand L) *
      Real.sqrt ((nativeChart B N0).weight L x) *
        PrimaryCopyBounds.pulseEnvelope (phases B N0) (nativeChart B N0).coordinate j L x)
    (fun L ↦ rawPressure j L)
  simpa only [nativeEnvelope, mul_assoc] using rawPressure_jets B N0 j

/-- The outer raw velocity and pressure satisfy the native regularity needed for the
edge extension. -/
private theorem attachedPair_regular (B N0 : ℕ) (j : Fin 2) (L : Label B N0) :
    WaveEdgeExtension.NativeRegularity nominal (outerRawVelocity j L) ∧
      WaveEdgeExtension.NativeRegularity nominal (outerRawPressure j L) := by
  have hr := NativeBandExtension.band_pair_native_regular_of_raw_jets certificate modulation
    (choice B N0).prepared slots.radius_pos radialVector temporalVector (closedMargins B N0) j
    (preOuterVelocity_jets B N0 j) (preOuterPressure_jets B N0 j) L
  simpa only [bandVelocity_eq, bandPressure_eq] using hr

/-- The attached raw velocity is smooth on the native slow domain. -/
theorem attachedRawVelocity_smooth (B N0 : ℕ) (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (attachedRawVelocity j L) WaveEdgeExtension.nativeSlowDomain :=
  (attachedPair_regular B N0 j L).1.smooth

/-- The attached raw pressure is smooth on the native slow domain. -/
theorem attachedRawPressure_smooth (B N0 : ℕ) (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (attachedRawPressure j L) WaveEdgeExtension.nativeSlowDomain :=
  (attachedPair_regular B N0 j L).2.smooth


/-- The attached raw velocity is supported in the core of the clock window. -/
theorem mem_core_of_attachedRawVelocity_ne_zero (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native)
    (hx : attachedRawVelocity j L x ≠ 0) : x.2 ∈ (clockWindow L).core := by
  apply mem_core_of_outerRawVelocity_ne_zero j L x
  intro hz
  apply hx
  simp [attachedRawVelocity, WaveEdgeExtension.nativeExtension, WaveEdgeExtension.extension, hz]

/-- The attached raw pressure is supported in the core of the clock window. -/
theorem mem_core_of_attachedRawPressure_ne_zero (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native)
    (hx : attachedRawPressure j L x ≠ 0) : x.2 ∈ (clockWindow L).core := by
  apply mem_core_of_outerRawPressure_ne_zero j L x
  intro hz
  apply hx
  simp [attachedRawPressure, WaveEdgeExtension.nativeExtension, WaveEdgeExtension.extension, hz]

/-- The copy cells of the label, one per torus frequency, built from the clock window
core. -/
noncomputable def copyCells (j : Fin 2) (L : Label B N0) :
    PeriodizedWaveBounds.Cells SelectedSignedGeometry.Native TorusInverse.Frequency :=
  PeriodizedWaveBounds.nativeCells (fun _ ↦ geometry j L) (fun _ ↦ (clockWindow L).core)
    (fun _ ↦ (clockWindow L).core_compact)
    (fun _ ↦ (clockWindow_injective j L).mono (Set.image_mono (clockWindow L).core_subset_outer))

/-- A sum over torus copies of a smooth function supported in the copy cells is smooth. -/
private theorem nativeCopySum_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 2) (L : Label B N0) (f : SelectedSignedGeometry.Native → E)
    (hf : ContDiffOn ℝ ∞ f WaveEdgeExtension.nativeSlowDomain)
    (hs : ∀ x, f x ≠ 0 → x.2 ∈ (clockWindow L).core) :
    ContDiffOn ℝ ∞ (fun x : SelectedSignedGeometry.Native ↦
      ∑' k : TorusInverse.Frequency, f (x.1, (geometry j L).coordinates k x.2))
      WaveEdgeExtension.nativeSlowDomain := by
  classical
  let F : TorusInverse.Frequency → SelectedSignedGeometry.Native → E :=
    fun k x ↦ f (x.1, (geometry j L).coordinates k x.2)
  have hF : ∀ k, support (F k) ⊆ (copyCells j L).carrier 0 k := by
    intro k x hx
    exact hs (x.1, (geometry j L).coordinates k x.2) hx
  intro x hx
  obtain ⟨J, hJ⟩ := PeriodizedWaveBounds.copySum_eventually_finite (copyCells j L) 0 F hF x
  have hsm : ContDiffAt ℝ ∞ (fun y ↦ ∑ k ∈ J, F k y) x := by
    apply ContDiffAt.sum
    intro k _
    have hmem : (x.1, (geometry j L).coordinates k x.2) ∈ WaveEdgeExtension.nativeSlowDomain := hx
    exact (hf.contDiffAt (WaveEdgeExtension.nativeSlowDomain_open.mem_nhds hmem)).comp x
      (contDiff_fst.prodMk ((geometry j L).coordinates_contDiff k |>.comp contDiff_snd)).contDiffAt
  exact (hsm.congr_of_eventuallyEq hJ).contDiffWithinAt

/-- The uncut amplitude is smooth on the native slow domain. -/
theorem uncutAmplitude_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (fun x : SelectedSignedGeometry.Native ↦ uncutAmplitude j L x.1 x.2)
      WaveEdgeExtension.nativeSlowDomain := by
  apply nativeCopySum_smooth j L
    (fun x ↦ CurlClassBounds.complexify (attachedRawVelocity j L x))
  · exact CurlClassBounds.complexify.contDiff.comp_contDiffOn (attachedRawVelocity_smooth B N0 j L)
  · intro x hx
    apply mem_core_of_attachedRawVelocity_ne_zero j L x
    intro hz
    exact hx (by rw [hz, map_zero])

/-- The uncut pressure is smooth on the native slow domain. -/
theorem uncutPressure_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (fun x : SelectedSignedGeometry.Native ↦ uncutPressure j L x.1 x.2)
      WaveEdgeExtension.nativeSlowDomain :=
  nativeCopySum_smooth j L (attachedRawPressure j L) (attachedRawPressure_smooth B N0 j L)
    (mem_core_of_attachedRawPressure_ne_zero j L)

end Periodization

section FiniteFamily

open Set Function
open scoped ContDiff Topology BigOperators
variable {B N0 : ℕ}

/-- The standard slow region at coordinate `2 h`. -/
noncomputable def standardRegion : LocalSignedRequest.SlowRegion (2 * h) :=
  SelectedSignedGeometry.standardSlowRegion outgoing.data.h_pos outgoing.data.h_lt_half

/-- The physical position of a point at stage `n`, scaled by `Q_n`. -/
noncomputable def physicalPosition (n : ℕ) (x : LocalSignedRequest.Point) : SlotColoring.Position :=
  ![Real.sqrt (ChartScales.Q n) * x.1, ChartScales.Q n ^ CoordinateAlgebra.D h * x.2.1.2,
    ChartScales.Q n * x.2.1.1]

/-- The physical scale `Q_n` times the similarity coordinate. -/
noncomputable def physicalScale (n : ℕ) (x : LocalSignedRequest.Point) : ℝ :=
  ChartScales.Q n * SimilarityCoordinates.coordinateQ (2 * h) x.2.1

/-- The active labels at stage `n`: the primary labels in the common window, with both
columns. -/
noncomputable def activeLabels (U : LocalSignedRequest.SlowRegion (2 * h)) (B N0 n : ℕ) :
    Finset (Label B N0 × Fin 2) := by
  classical
  exact ((CommonWindow.labels (CoordinateAlgebra.D h) (BaseContextAssembly.geometryBound nominal U)
      n).preimage
    (PrimaryGeometryAssembly.label nominal)
        (PrimaryGeometryAssembly.label_injective nominal).injOn).product Finset.univ

/-- Membership in the active labels is membership of the primary label in the common
window. -/
theorem mem_activeLabels (U : LocalSignedRequest.SlowRegion (2 * h)) (n : ℕ)
    (L : Label B N0) (j : Fin 2) :
    (L, j) ∈ activeLabels U B N0 n ↔ PrimaryGeometryAssembly.label nominal L ∈
      CommonWindow.labels (CoordinateAlgebra.D h) (BaseContextAssembly.geometryBound nominal U)
          n := by
  classical
  simp [activeLabels]

/-- On the native strip, every physical position coordinate is bounded by the geometry
bound. -/
theorem physicalPosition_bound (U : LocalSignedRequest.SlowRegion (2 * h)) (n : ℕ)
    {x : LocalSignedRequest.Point} (hx : x ∈ (BaseContextAssembly.nativeStrip nominal U).domain) :
    ∀ j, |physicalPosition n x j| ≤ BaseContextAssembly.geometryBound nominal U := by
  have hb := (BaseContextAssembly.native_geometry nominal U Unit).bounded ()
    (BaseContextAssembly.slowCoordinates x) (BaseContextAssembly.slowCoordinates_maps nominal U hx)
  have hR : |x.1| ≤ BaseContextAssembly.geometryBound nominal U := by
    exact (norm_fst_le (BaseContextAssembly.slowCoordinates x)).trans hb
  have hZ : |x.2.1.2| ≤ BaseContextAssembly.geometryBound nominal U := by
    exact (norm_fst_le (BaseContextAssembly.slowCoordinates x).2).trans
      ((norm_snd_le (BaseContextAssembly.slowCoordinates x)).trans hb)
  have hT : |x.2.1.1| ≤ BaseContextAssembly.geometryBound nominal U := by
    exact (norm_snd_le (BaseContextAssembly.slowCoordinates x).2).trans
      ((norm_snd_le (BaseContextAssembly.slowCoordinates x)).trans hb)
  have hs : Real.sqrt (ChartScales.Q n) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (ChartScales.Q_le_one n)
  have hD : 0 ≤ CoordinateAlgebra.D h := by
    unfold CoordinateAlgebra.D
    linarith [outgoing.data.h_lt_half]
  have hd := Real.rpow_le_one (ChartScales.Q_pos n).le (ChartScales.Q_le_one n) hD
  intro j
  fin_cases j
  · change |Real.sqrt (ChartScales.Q n) * x.1| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg x.1) hs).trans hR
  · change |ChartScales.Q n ^ CoordinateAlgebra.D h * x.2.1.2| ≤ _
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _)]
    exact (mul_le_of_le_one_left (abs_nonneg x.2.1.2) hd).trans hZ
  · change |ChartScales.Q n * x.2.1.1| ≤ _
    rw [abs_mul, abs_of_pos (ChartScales.Q_pos n)]
    exact (mul_le_of_le_one_left (abs_nonneg x.2.1.1) (ChartScales.Q_le_one n)).trans hT

/-- Every label whose signed label is active near a point of the standard strip is an
active label. -/
theorem activeLabels_cover (n : ℕ) {x : LocalSignedRequest.Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain)
    (L : Label B N0) (j : Fin 2)
    (hm : (physicalScale n x, physicalPosition n x) ∈
      PhysicalWaveSum.labelRegion (CoordinateAlgebra.D h)
        (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j)) :
    (L, j) ∈ activeLabels standardRegion B N0 n := by
  apply (mem_activeLabels standardRegion n L j).mpr
  have hr := (BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mp hx
  have hq := standardRegion.q_mem x.2.1 hr.1
  change SimilarityCoordinates.coordinateQ (2 * h) x.2.1 ∈ Icc (1 / 2 : ℝ) 2 at hq
  have hl : ChartScales.Q n / 2 ≤ physicalScale n x := by
    dsimp only [physicalScale]
    have hh := mul_le_mul_of_nonneg_left hq.1 (ChartScales.Q_pos n).le
    convert! hh using 1; ring
  have hu : physicalScale n x ≤ 2 * ChartScales.Q n := by
    have hh := mul_le_mul_of_nonneg_left hq.2 (ChartScales.Q_pos n).le
    simpa only [physicalScale, standardRegion, SelectedSignedGeometry.standardSlowRegion, mul_comm]
        using hh
  have hp : 0 < physicalScale n x := lt_of_lt_of_le (div_pos (ChartScales.Q_pos n) (by norm_num)) hl
  exact CommonWindow.active_label_mem hp hl hu L.val.property.1
      (physicalPosition_bound standardRegion n hx) hm

end FiniteFamily

section Coefficients

open Set Function Filter
open scoped ContDiff Topology BigOperators

variable {B N0 : ℕ}

/-- A spacetime point together with the angle. -/
abbrev FullPoint := LocalSignedRequest.Point × ℝ

/-- The native slow coordinates of an absolute point in the chart of the label's band. -/
noncomputable def nativeSlow (L : Label B N0) (x : AbsolutePoint) : PhaseCalculus.Slow :=
  (x.1.1 / Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)),
    (x.1.2.1 / ChartScales.Q (BaseChartJets.cellBand L) ^ CoordinateAlgebra.D h,
      x.1.2.2 / ChartScales.Q (BaseChartJets.cellBand L)))

/-- The native slow coordinates are smooth. -/
theorem nativeSlow_smooth (L : Label B N0) : ContDiff ℝ ∞ (nativeSlow L) :=
  (contDiff_fst.fst.div_const _).prodMk
    ((contDiff_fst.snd.fst.div_const _).prodMk (contDiff_fst.snd.snd.div_const _))

/-- The native slow coordinates of an absolute point are its slow coordinates. -/
theorem nativeSlow_toAbsolute (L : Label B N0) (x : LocalSignedRequest.Point) :
    nativeSlow L (toAbsolute (BaseChartJets.cellBand L) x) =
        BaseContextAssembly.slowCoordinates x := by
  have hq := (ChartScales.Q_pos (BaseChartJets.cellBand L)).ne'
  have hs := (Real.sqrt_pos.mpr (ChartScales.Q_pos (BaseChartJets.cellBand L))).ne'
  have hd :=
      (Real.rpow_pos_of_pos (ChartScales.Q_pos (BaseChartJets.cellBand L))
        (CoordinateAlgebra.D h)).ne'
  simp [nativeSlow, toAbsolute, BaseContextAssembly.slowCoordinates_apply, hq, hs, hd]

/-- The absolute amplitude: the uncut amplitude at the native slow point, scaled by
`Q^(-A)`. -/
noncomputable def absoluteAmplitude (j : Fin 2) (L : Label B N0) (x : AbsolutePoint) :
    HarmonicCalculus.ComplexVector :=
  ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h) •
    uncutAmplitude j L (nativeSlow L x) x.2

/-- The absolute pressure: the uncut pressure at the native slow point, scaled by
`Q^(-2A)`. -/
noncomputable def absolutePressure (j : Fin 2) (L : Label B N0) (x : AbsolutePoint) : ℂ :=
  ChartScales.Q (BaseChartJets.cellBand L) ^ (-(2 * CoordinateAlgebra.A h)) •
    uncutPressure j L (nativeSlow L x) x.2

/-- The absolute phase: the angular mode times the angle plus the carrier times the
periodic phase. -/
noncomputable def absolutePhase (j : Fin 2) (L : Label B N0) (x : AbsolutePoint × ℝ) : ℝ :=
  (PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared j L : ℝ) *
      x.2 +
    ChartScales.carrier h (BaseChartJets.cellBand L) * periodicPhase j L (nativeSlow L x.1) x.1.2

/-- The chart wave coefficients of label `L` and column `j`. -/
noncomputable def chartCoefficients (j : Fin 2) (L : Label B N0) :
    LinearWaveBounds.WaveCoefficients FullPoint where
  radius _ x := x.1.1
  radialBase n x := BaseContextAssembly.radialBase certificate modulation upper B n x.1
  frequencyBase n x := BaseContextAssembly.frequencyBase certificate modulation upper B n x.1
  axialBase n x := BaseContextAssembly.axialBase certificate modulation upper B n x.1
  phase n x := absolutePhase j L (toAbsolute n x.1, x.2) / ChartScales.carrier h n
  amplitude n x :=
      ChartScales.Q n ^ CoordinateAlgebra.A h • absoluteAmplitude j L (toAbsolute n x.1)
  pressure n x :=
      ChartScales.Q n ^ (2 * CoordinateAlgebra.A h) • absolutePressure j L (toAbsolute n x.1)
  frequency n := (ChartScales.carrier h n : ℝ)

/-- The chart cutoff: the periodic Gaussian at the absolute point. -/
noncomputable def chartCutoff (j : Fin 2) (L : Label B N0) (n : ℕ) (x : FullPoint) : ℝ :=
  periodicGaussian j L (toAbsolute n x.1).2

/-- The primary piece of label `L` and column `j` on the region `U`. -/
noncomputable def piece (U : LocalSignedRequest.SlowRegion (2 * h)) (j : Fin 2) (L : Label B N0) :
    PrimaryPiece FullPoint where
  strip := HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U)
  directions := PrimaryResidualClass.directions (commonContext B)
  coefficients := chartCoefficients j L
  cutoff := chartCutoff j L

/-- The chart frequency is positive. -/
theorem chartCoefficients_frequency_pos (j : Fin 2) (L : Label B N0) (n : ℕ) :
    0 < (chartCoefficients j L).frequency n :=
  Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h n)

/-- The chart phase times its frequency is the absolute phase. -/
theorem chartCoefficients_phase (j : Fin 2) (L : Label B N0) (n : ℕ) (x : FullPoint) :
    (chartCoefficients j L).frequency n * (chartCoefficients j L).phase n x =
      absolutePhase j L (toAbsolute n x.1, x.2) := by
  exact mul_div_cancel₀ _ (chartCoefficients_frequency_pos j L n).ne'

/-- The chart coefficients and cutoff satisfy the angular data conditions. -/
theorem chartCoefficients_angular (j : Fin 2) (L : Label B N0) :
    PrimaryResidualClass.AngularData (chartCoefficients j L) (chartCutoff j L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only [chartCoefficients, chartCutoff]
    exact PrimaryResidualClass.invariant_fst (D := LocalSignedRequest.Point) _
  · intro n
    dsimp only [chartCoefficients, chartCutoff]
    exact PrimaryResidualClass.invariant_fst (D := LocalSignedRequest.Point) _
  · intro n
    dsimp only [chartCoefficients, chartCutoff]
    exact PrimaryResidualClass.invariant_fst (D := LocalSignedRequest.Point) _
  · intro n
    dsimp only [chartCoefficients, chartCutoff]
    exact PrimaryResidualClass.invariant_fst (D := LocalSignedRequest.Point) _
  · intro n
    refine ⟨(PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared j L :
        ℝ) /
      ChartScales.carrier h n, ?_⟩
    intro x t
    simp only [chartCoefficients, absolutePhase, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    ring
  · intro n x t
    simp only [chartCoefficients, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  · intro n x t
    simp only [chartCoefficients, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  · intro n x t
    simp only [chartCutoff, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]

/-- The chart carrier is the carrier of the absolute phase. -/
theorem chartCoefficients_carrier (j : Fin 2) (L : Label B N0) (n : ℕ) (x : FullPoint) :
    HarmonicCalculus.carrier ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n)
        x =
      HarmonicCalculus.carrier 1 (absolutePhase j L) (toAbsolute n x.1, x.2) := by
  unfold HarmonicCalculus.carrier HarmonicCalculus.phaseFactor
  congr 1
  have he := congrArg Complex.ofReal (chartCoefficients_phase j L n x)
  push_cast at he
  calc
    _ =
        ((chartCoefficients j L).frequency n : ℂ) * ((chartCoefficients j L).phase n x : ℂ) *
        Complex.I := by ring
    _ = _ := by rw [he]; simp; ring

/-- The absolute tangent velocity: the real vector mode of the cutoff absolute amplitude. -/
noncomputable def absoluteTangent (j : Fin 2) (L : Label B N0) (x : AbsolutePoint × ℝ) : Fin 3 →
    ℝ :=
  fun i ↦ (HarmonicCalculus.vectorMode 1 (absolutePhase j L)
    (fun z ↦ periodicGaussian j L z.1.2 • absoluteAmplitude j L z.1) x i).re

/-- The absolute pressure mode: the real mode of the cutoff absolute pressure. -/
noncomputable def absolutePressureMode (j : Fin 2) (L : Label B N0) (x : AbsolutePoint × ℝ) : ℝ :=
  (HarmonicCalculus.mode 1 (absolutePhase j L)
    (fun z ↦ periodicGaussian j L z.1.2 • absolutePressure j L z.1) x).re

/-- The tangent velocity of the piece is `Q_n^A` times the absolute tangent velocity. -/
theorem piece_tangent_representation (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) (x : FullPoint) :
    (piece U j L).tangentVelocity n x =
      ChartScales.Q n ^ CoordinateAlgebra.A h • absoluteTangent j L (toAbsolute n x.1, x.2) := by
  funext i
  simp only [PrimaryPiece.tangentVelocity, piece, HarmonicCalculus.vectorMode,
      HarmonicCalculus.mode, LinearWaveBounds.WaveCoefficients.withCutoff]
  rw [chartCoefficients_carrier]
  simp only [absoluteTangent, HarmonicCalculus.vectorMode, HarmonicCalculus.mode,
    chartCutoff, chartCoefficients, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The pressure of the piece is `Q_n^(2A)` times the absolute pressure mode. -/
theorem piece_pressure_representation (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) (x : FullPoint) :
    (piece U j L).pressure n x =
      ChartScales.Q n ^ (2 * CoordinateAlgebra.A h) *
          absolutePressureMode j L (toAbsolute n x.1, x.2) := by
  simp only [PrimaryPiece.pressure, PrimaryPiece.exactCoefficients, piece,
    LinearWaveBounds.WaveCoefficients.corrected, LinearWaveBounds.WaveCoefficients.addAmplitude,
    LinearWaveBounds.WaveCoefficients.withCutoff, HarmonicCalculus.mode]
  rw [chartCoefficients_carrier]
  simp only [absolutePressureMode, HarmonicCalculus.mode, chartCutoff, chartCoefficients,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Inside the profile radius window, the absolute tangent velocity is the physical
tangent mode. -/
theorem absoluteTangent_eq (j : Fin 2) (L : Label B N0) (x : AbsolutePoint × ℝ)
    (hx : PrimaryTargetBounds.profileRadius h (nativeSlow L x.1) ∈
      Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)) :
    absoluteTangent j L x = physicalTangentMode j L (nativeSlow L x.1) x.1.2 x.2 := by
  funext i
  simp only [absoluteTangent, absoluteAmplitude, HarmonicCalculus.vectorMode, HarmonicCalculus.mode,
    physicalTangentMode, tangentMode, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have hc := congrFun (periodic_cutoff_amplitude j L (nativeSlow L x.1) hx x.1.2) i
  simp only [Pi.smul_apply, Complex.real_smul] at hc
  unfold absolutePhase
  rw [mul_left_comm, hc]
  simp [Complex.mul_re, HarmonicCalculus.carrier]
  ring


/-- The native slow point of an absolute point is the slow change of coordinates between
stage `n` and the label's band. -/
theorem nativeSlow_toAbsolute_eq_slowChange (L : Label B N0) (n : ℕ)
    (x : LocalSignedRequest.Point) :
    nativeSlow L (toAbsolute n x) =
      SelectedSignedGeometry.slowChange h (ChartScales.Q n)
          (ChartScales.Q (BaseChartJets.cellBand L))
        (BaseContextAssembly.slowCoordinates x) := by
  simp only [nativeSlow, toAbsolute, SelectedSignedGeometry.slowChange_apply,
    PhysicalParticularWave.ratioPower, Real.rpow_one, ← Real.sqrt_eq_rpow,
    BaseContextAssembly.slowCoordinates_apply]
  ext <;> ring

/-- When the common index is at most the band's native index, the periodic clock of the absolute
point is the clock at the covering power. -/
theorem periodicClock_toAbsolute (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (Y : Plane) :
    PeriodicPhaseAssembly.periodicClock (geometry j L) (clockWindow L).cutoff
      ((CommonCoverSolve.coverPower (CommonWindow.index h n)).symm Y) =
    PeriodicPhaseAssembly.periodicClock
      (SelectedSignedGeometry.slotGeometry slots vectors_det
        (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j) 0)
      (clockWindow L).cutoff
      (CommonCoverSolve.coverPower
          (ChartScales.nativeIndex h (BaseChartJets.cellBand L) - CommonWindow.index h n) Y) := by
  have hg : geometry j L = CopySolveCompatibility.refineGeometry
      (SelectedSignedGeometry.slotGeometry slots vectors_det
        (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j) 0)
      (ChartScales.nativeIndex h (BaseChartJets.cellBand L)) := by
    rw [SelectedSignedGeometry.slotGeometry_refine]
    rfl
  rw [hg, PeriodicPhaseAssembly.periodicClock_refine]
  congr 1
  have he : ChartScales.nativeIndex h (BaseChartJets.cellBand L) =
      (ChartScales.nativeIndex h (BaseChartJets.cellBand L) - CommonWindow.index h n) +
        CommonWindow.index h n := by omega
  rw [he, CopySolveCompatibility.coverPower_add, ContinuousLinearEquiv.apply_symm_apply]
  simp only [Nat.add_sub_cancel]

/-- When the common index is at most the band's native index, the chart phase is the prepared view
phase. -/
theorem chartCoefficients_phase_view (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (x : FullPoint) :
    (chartCoefficients j L).phase n x =
      SelectedSignedGeometry.preparedViewPhase certificate modulation slots (choice B N0).prepared
        j L n (CommonWindow.index h n) (PhysicalResidualTZ.swapCylinder x) := by
  have hp :=
      PrimaryGeometryAssembly.carrier_mul_phase_p certificate modulation (choice B N0).prepared
    slots.radius_pos j L
  change (ChartScales.carrier h (BaseChartJets.cellBand L) : ℝ) *
    (phases B N0 j).phase.p L = _ at hp
  have hs := nativeSlow_toAbsolute_eq_slowChange L n x.1
  dsimp only [chartCoefficients, absolutePhase, periodicPhase]
  rw [hs]
  change (_ + (ChartScales.carrier h (BaseChartJets.cellBand L) : ℝ) *
    (_ + _ - PeriodicPhaseAssembly.periodicClock (geometry j L) (clockWindow L).cutoff
      ((CommonCoverSolve.coverPower (CommonWindow.index h n)).symm x.1.2.2) * _)) /
      (ChartScales.carrier h n : ℝ) = _
  rw [periodicClock_toAbsolute j L n hi]
  rw [← hp]
  simp only [SelectedSignedGeometry.preparedViewPhase, SelectedSignedGeometry.preparedPhase,
    SelectedSignedGeometry.periodicPhase, PhaseCalculus.phase,
    PhysicalParticularWave.cylinderChange_apply, PhysicalParticularWave.chartChange_apply,
    PhysicalResidualTZ.swapCylinder_apply, PhysicalResidualTZ.swapSlow_apply,
    SelectedSignedGeometry.slowChange_apply]
  change _ =
      ((ChartScales.carrier h (BaseChartJets.cellBand L) : ℝ) / (ChartScales.carrier h n : ℝ)) *
    ((phases B N0 j).phase.p L * x.2 +
      ((phases B N0 j).phase.pz L / (phases B N0 j).phase.epsilon L) * _ +
      (phases B N0 j).phase.x0 L * _ -
      PeriodicPhaseAssembly.periodicClock
        (SelectedSignedGeometry.slotGeometry slots vectors_det
          (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j) 0)
        (clockWindow L).cutoff
        (CommonCoverSolve.coverPower
            (ChartScales.nativeIndex h (BaseChartJets.cellBand L) - CommonWindow.index h n) x.1.2.2)
            * _)
  simp only [phases, BaseContextAssembly.slowCoordinates_apply]
  ring


/-- When the common index is at most the band's native index, each chart point is the native point
of a torus copy. -/
theorem chart_nativePoint (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (k : TorusInverse.Frequency) (x : LocalSignedRequest.Point) :
    (nativeSlow L (toAbsolute n x), (geometry j L).coordinates k (toAbsolute n x).2) =
      SelectedSignedGeometry.copyPoint slots vectors_det
        (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j)
        n (CommonWindow.index h n) k (SelectedSignedGeometry.meanEquiv.symm x) := by
  apply Prod.ext
  · exact nativeSlow_toAbsolute_eq_slowChange L n x
  · exact chartGeometry_coordinates n j L hi k x.2.2

/-- When the common index is at most the band's native index, the chart amplitude is the sum over
torus copies. -/
theorem chartCoefficients_amplitude_copies (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (x : FullPoint) :
    (chartCoefficients j L).amplitude n x =
      (ChartScales.Q n ^ CoordinateAlgebra.A h *
        ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h)) •
      (∑' k : TorusInverse.Frequency, CurlClassBounds.complexify (attachedRawVelocity j L
        (SelectedSignedGeometry.copyPoint slots vectors_det
          (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j)
          n (CommonWindow.index h n) k (SelectedSignedGeometry.meanEquiv.symm x.1)))) := by
  simp only [chartCoefficients, absoluteAmplitude, uncutAmplitude, smul_smul]
  congr 1
  apply tsum_congr
  intro k
  rw [chart_nativePoint j L n hi]

/-- When the common index is at most the band's native index, the chart pressure is the sum over
torus copies. -/
theorem chartCoefficients_pressure_copies (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (x : FullPoint) :
    (chartCoefficients j L).pressure n x =
      (ChartScales.Q n ^ (2 * CoordinateAlgebra.A h) *
        ChartScales.Q (BaseChartJets.cellBand L) ^ (-(2 * CoordinateAlgebra.A h))) •
      (∑' k : TorusInverse.Frequency, attachedRawPressure j L
        (SelectedSignedGeometry.copyPoint slots vectors_det
          (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j)
          n (CommonWindow.index h n) k (SelectedSignedGeometry.meanEquiv.symm x.1))) := by
  simp only [chartCoefficients, absolutePressure, uncutPressure, smul_smul]
  congr 1
  apply tsum_congr
  intro k
  rw [chart_nativePoint j L n hi]

end Coefficients

end SelectedPrimary

end NavierStokes.CorrectionInitialization
