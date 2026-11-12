/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Current.Physical.ModeGerms
import NavierStokes.Actual.Current.WaveSupport

/-!
# Geometry of the current-mode evaluation point

The physical wave estimates of Section 9.4 evaluate every current mode at one
point of the common-cover chart. On the dyadic band `n` of Section 6.1 the
physical scale `q` and the dyadic scale `Q_n` agree up to a factor two, and the
nominal radial interval then places the normalized Cartesian coordinates in a
fixed compact annulus `[SelectedPolarCoverage.inner, SelectedPolarCoverage.outer]`.
The chart point built from these coordinates lies in the native slow domain and
has exactly the physical profile radius. This is the geometric input for the
common domain of Lemma 9.7.
-/

noncomputable section

namespace NavierStokes.CurrentModeGeometry

open Set Function Filter ProblemStatement CorrectionInitialization
open scoped Topology ContDiff

/-- On the dyadic band `n`, the physical scale `q` and the dyadic scale `Q_n`
agree up to a factor two. -/
private theorem band_q_comparison (n : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band SelectedPrimary.h n) :
    PhysicalWaveSum.physicalQ SelectedPrimary.h w / 2 ≤ ChartScales.Q n ∧
      ChartScales.Q n ≤ 2 * PhysicalWaveSum.physicalQ SelectedPrimary.h w := by
  constructor <;> linarith [hw.2.1, hw.2.2]

/-- On the dyadic band and the nominal radial interval, the scaled radial point lies in the
annulus `[SelectedPolarCoverage.inner, SelectedPolarCoverage.outer]`. The bound uses only the
physical radius ratio, not any support or coherence assumption. -/
theorem scaledRadial_mem_annulus (n : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band SelectedPrimary.h n)
    (hr : SelectedCurrentWaveSupport.profileRadius SelectedPrimary.h w ∈
      Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    PhysicalGraphBounds.scaledRadial n w ∈
      PhysicalGraphBounds.annulus SelectedPolarCoverage.inner SelectedPolarCoverage.outer := by
  have hc := band_q_comparison n hw
  have hratio : (PhysicalMeanJetBounds.graph SelectedPrimary.h n 0 w).1 /
      VariableGaugeMean.qLength (2 * SelectedPrimary.h)
        (PhysicalMeanJetBounds.graph SelectedPrimary.h n 0 w).2.1 ∈
      Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) := by
    rw [SelectedCurrentWaveSupport.graph_profileRadius_eq SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half n 0 hw.1]
    exact hr
  exact SelectedPolarCoverage.scaledRadial_mem_annulus_of_profileRadius n hw.1 hc.1 hc.2 hratio

/-- The common-cover evaluation point used in the physical mode estimates. -/
noncomputable def point (a : ℝ) (i : PolarCharts.Index) (n : ℕ) (w : SpaceTime) :
    PhysicalParticularWave.WaveSpace :=
  CurrentPhysicalChartJets.chartMap a i
    (PhysicalWaveSum.commonLift SelectedPrimary.h n (CurrentPhysicalModeGerms.commonGap n) w)

/-- The evaluation point is the native map applied to the polar coordinates of
the scaled chart. -/
private theorem point_eq_nativeMap (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
    {w : SpaceTime} (hc : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    point a i n w = PhysicalParticularWave.nativeMap SelectedPrimary.h (ChartScales.Q n)
      (CommonWindow.index SelectedPrimary.h n)
      (PhysicalCurlCovariance.polarCoordinates (Real.sqrt (ChartScales.Q n) * a) i w) :=
  (CurrentPhysicalModeGerms.nativeMap_commonChart n ha i hc).symm

/-- On the dyadic band, the evaluation point lies in the native slow domain. -/
theorem point_mem_nativeDomain (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
    {w : SpaceTime} (hw : w ∈ ValidDyadicBandCover.band SelectedPrimary.h n)
    (hc : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    point a i n w ∈ SelectedCurrentParticularPhysical.nativeDomain := by
  rw [point_eq_nativeMap n ha i hc,
    SelectedCurrentParticularPhysical.nativeMap_polar_mem_iff]
  exact ⟨SelectedCurrentWaveSupport.nativePoint_parameterDomain n hw, mem_univ _⟩

/-- Before the terminal time, the chart radius of the evaluation point is the
physical profile radius. -/
theorem point_profileRadius (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
    {w : SpaceTime} (ht : w.1 < 1)
    (hc : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    SelectedWaveRegularityData.radius
      (SelectedWaveRegularity.particularChart.symm (point a i n w)) =
      SelectedCurrentWaveSupport.profileRadius SelectedPrimary.h w := by
  rw [point_eq_nativeMap n ha i hc, CurrentPhysicalModeGerms.physical_polarCoordinates n ha i hc]
  have he : SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm
      (PhysicalParticularWave.nativeMap SelectedPrimary.h (ChartScales.Q n)
        (CommonWindow.index SelectedPrimary.h n) (ResidualPolarGraph.cylindricalPoint a i n w))) =
      SelectedCoreSupport.radialRatio
        (SelectedCarrierTransport.associatedPoint
          (SelectedCurrentParticularPhysical.nativePoint n w).1.1
          (SelectedCurrentParticularPhysical.nativePoint n w).2) := by
    change (PhysicalParticularWave.nativeMap SelectedPrimary.h (ChartScales.Q n)
        (CommonWindow.index SelectedPrimary.h n)
            (ResidualPolarGraph.cylindricalPoint a i n w)).1.1.1 /
        VariableGaugeMean.qLength (2 * SelectedPrimary.h)
          (PhysicalParticularWave.nativeMap SelectedPrimary.h (ChartScales.Q n)
            (CommonWindow.index SelectedPrimary.h n)
                (ResidualPolarGraph.cylindricalPoint a i n w)).1.1.2 =
      (SelectedCurrentParticularPhysical.nativePoint n w).1.1.1 /
        VariableGaugeMean.qLength (2 * SelectedPrimary.h)
          (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2
    simp only [PhysicalParticularWave.nativeMap, PhysicalParticularWave.waveEquiv_apply,
      PhysicalResidualBridge.ScaledGraph.map, ResidualPolarGraph.cylindricalPoint,
      SelectedCurrentParticularPhysical.nativePoint,
          SelectedCurrentParticularPhysical.cylinderPoint,
      AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_two]
  rw [he, SelectedCurrentWaveSupport.nativePoint_profileRadius n ht]

end NavierStokes.CurrentModeGeometry
