/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Carrier.PolarCoverage
import NavierStokes.Actual.Signed.PotentialCoherence
import NavierStokes.Actual.Signed.Physical.Data

/-!
# Polar-chart geometry for the signed waves

For every band `n` whose scale ratio `physicalQ h w / Q n` lies in `(1/2, 2)`, the scaled radial
point of an active space-time point lies in the annulus `[inner, outer]` and hence in some polar
chart. Rescaling the chart radius by `Q n ^ (1/2)` identifies that scaled chart with an unscaled
chart of the same angle. The cylindrical point of the native graph is then the common graph
applied to the polar coordinates, and all these points lie in the physical domain of the band.
These are the chart facts of Section 6.1 used for the signed potentials of Section 7.
-/

noncomputable section

namespace NavierStokes.SelectedSignedPhysicalGeometry

open Set Function Filter ProblemStatement PhysicalWaveSum
open PhysicalGraphBounds PhysicalMeanJetBounds
open CorrectionInitialization CorrectionInitialization.SelectedPrimary
open scoped Topology ContDiff

/-- The scaled radial point lies in the annulus `[inner, outer]` whenever the scale ratio lies in
`(1/2, 2)`. Only comparability of the two scales is used. -/
theorem annulus_of_ratio (n : ℕ) {w : SpaceTime} (hw : w ∈ preterminal)
    (hactive : w ∈ SelectedPolarCoverage.active)
    (hq : physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2) :
    scaledRadial n w ∈ annulus SelectedPolarCoverage.inner SelectedPolarCoverage.outer := by
  have hQ := ChartScales.Q_pos n
  have hlo : physicalQ h w / 2 ≤ ChartScales.Q n := by linarith [(div_lt_iff₀ hQ).mp hq.2]
  have hhi : ChartScales.Q n ≤ 2 * physicalQ h w := by linarith [(lt_div_iff₀ hQ).mp hq.1]
  exact SelectedPolarCoverage.scaledRadial_mem_annulus_of_profileRadius n hw hlo hhi
    (SelectedPolarCoverage.graph_profileRadius_mem nominal n 0 hw hactive)

/-- The scaled radial point lies in some polar chart whenever the scale ratio lies in `(1/2, 2)`. -/
theorem chart_exists_of_ratio (n : ℕ) {w : SpaceTime} (hw : w ∈ preterminal)
    (hactive : w ∈ SelectedPolarCoverage.active)
    (hq : physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2) :
    ∃ j : PolarCharts.Index,
      scaledRadial n w ∈ PolarCharts.chartDomain SelectedPolarCoverage.inner j := by
  obtain ⟨j, hj⟩ := PolarCharts.annulus_covered SelectedPolarCoverage.inner_pos
    (annulus_of_ratio n hw hactive hq)
  exact ⟨j, PolarCharts.sector_subset_chartDomain SelectedPolarCoverage.inner_pos j hj⟩

/-- The unscaled chart radius `a * Q n ^ (1/2)` corresponding to the native chart radius `a`. -/
noncomputable def chartRadius (a : ℝ) (n : ℕ) : ℝ :=
  a / ChartScales.Q n ^ (-(1 / 2 : ℝ))

/-- The unscaled chart radius is positive. -/
theorem chartRadius_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < chartRadius a n :=
  div_pos ha (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _)

/-- The radial projection lies in the unscaled chart when the scaled radial point lies in the native
chart. -/
theorem physical_chart_mem (n : ℕ) {a : ℝ} (j : PolarCharts.Index) {w : SpaceTime}
    (hchart : scaledRadial n w ∈ PolarCharts.chartDomain a j) :
    radialProjection w ∈ PolarCharts.chartDomain (chartRadius a n) j := by
  change a / 4 < (PolarCharts.rotate j (ChartScales.Q n ^ (-(1 / 2 : ℝ)) • radialProjection w)).1
    at hchart
  rw [PolarCharts.rotate_smul, Prod.smul_fst, smul_eq_mul] at hchart
  change chartRadius a n / 4 < (PolarCharts.rotate j (radialProjection w)).1
  rw [chartRadius, div_right_comm, div_lt_iff₀ (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _)]
  linarith

/-- The scaled chart and the unscaled chart have the same angle, and radii differing by `Q n ^
(-1/2)`. -/
theorem physical_chart_scale (n : ℕ) {a : ℝ} (ha : 0 < a)
    (j : PolarCharts.Index) {w : SpaceTime}
    (hchart : scaledRadial n w ∈ PolarCharts.chartDomain a j) :
    PolarCharts.chart a j (scaledRadial n w) =
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) *
        (PolarCharts.chart (chartRadius a n) j (radialProjection w)).1,
       (PolarCharts.chart (chartRadius a n) j (radialProjection w)).2) := by
  rw [PolarCharts.chart_eq_localChart ha j hchart,
    PolarCharts.chart_eq_localChart (chartRadius_pos ha n) j (physical_chart_mem n j hchart)]
  exact PolarCharts.localChart_smul j (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) _

/-- The cylindrical point of the physical lift is the common graph applied to the unscaled polar
coordinates. No angle choice or auxiliary coordinate is discarded. -/
theorem cylinderAt_physical_chart (h : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (j : PolarCharts.Index) {w : SpaceTime}
    (hchart : scaledRadial n w ∈ PolarCharts.chartDomain a j) :
    SelectedSignedPhysicalData.cylinderAt a j (physicalLift h n w) =
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (ChartScales.nativeIndex h n)).map
          (PhysicalCurlCovariance.polarCoordinates (chartRadius a n) j w) := by
  have hb := chartRadius_pos ha n
  have hphysical := physical_chart_mem n j hchart
  have hv := SelectedSignedPhysicalData.polarCoordinates_valid hb j hphysical
  have he := SelectedSignedPhysicalData.polarCoordinates_backward hb j hphysical
  have hc : scaledRadial n
      ((PhysicalCurlCovariance.polarCoordinates (chartRadius a n) j w).1,
        CylindricalResidual.chart
          (PhysicalCurlCovariance.polarCoordinates (chartRadius a n) j w).2) ∈
        PolarCharts.chartDomain a j := by grind
  simpa only [he] using SelectedSignedPhysicalData.cylinderAt_physical_forward h n ha j
    (PhysicalCurlCovariance.polarCoordinates (chartRadius a n) j w) hv.1 hv.2.1 hc

/-- The slow coordinate of the common graph equals that of the mean graph, for every point. -/
private theorem commonGraph_slow (h : ℝ) (n i d : ℕ) (z : SpaceTime) :
    (PhysicalResidualTZ.swapCylinder
      ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).map z)).1.2.1 =
      (graph h n d (z.1, CylindricalResidual.chart z.2)).2.1 := by
  rw [graph_slow]
  change
    (((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).velocityScale *
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).radialScale *
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).epsilon) * (1 - z.1),
     ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).radialScale *
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).epsilon) * z.2 2) = _
  rw [PhysicalResidualBridge.commonGraph_slowTimeScale (ChartScales.Q_pos n),
    PhysicalResidualBridge.commonGraph_axialScale (ChartScales.Q_pos n), Real.rpow_neg_one]
  simp only [CylindricalResidual.chart, AxisymmetricResidual.pack_two]
  congr 1
  ring

/-- The slow coordinate of the band native point equals that of the mean graph. -/
theorem nativePoint_slow (n d : ℕ) (z : SpaceTime) :
    (SelectedSignedPotentialCoherence.nativePoint n z).1.2.1 =
      (graph h n d (z.1, CylindricalResidual.chart z.2)).2.1 :=
  commonGraph_slow h n (CommonWindow.index h n) d z

/-- Polar coordinates of a chart point with scale ratio in `(1/2, 2)` lie in the band physical
domain. -/
theorem polarCoordinates_mem_physicalDomain (n : ℕ) {a : ℝ} (ha : 0 < a)
    (j : PolarCharts.Index) {w : SpaceTime}
    (hchart : radialProjection w ∈ PolarCharts.chartDomain a j)
    (hw : w ∈ preterminal)
    (hq : physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2) :
    PhysicalCurlCovariance.polarCoordinates a j w ∈
      SelectedSignedPotentialCoherence.physicalDomain n := by
  have hv := SelectedSignedPhysicalData.polarCoordinates_valid ha j hchart
  have he := SelectedSignedPhysicalData.polarCoordinates_backward ha j hchart
  rw [← he] at hw hq
  refine ⟨hv.1, ?_⟩
  rw [nativePoint_slow n 0]
  refine ⟨graph_time_pos h n 0 hw, ?_⟩
  rwa [graph_q_eq outgoing.data.h_pos outgoing.data.h_lt_half n 0 hw]

/-- `polarCoordinates_mem_physicalDomain` for the unscaled chart of a native chart point. -/
theorem scaledChart_mem_physicalDomain (n : ℕ) {a : ℝ} (ha : 0 < a)
    (j : PolarCharts.Index) {w : SpaceTime}
    (hchart : scaledRadial n w ∈ PolarCharts.chartDomain a j)
    (hw : w ∈ preterminal)
    (hq : physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2) :
    PhysicalCurlCovariance.polarCoordinates (chartRadius a n) j w ∈
      SelectedSignedPotentialCoherence.physicalDomain n :=
  polarCoordinates_mem_physicalDomain n (chartRadius_pos ha n) j
    (physical_chart_mem n j hchart) hw hq

end NavierStokes.SelectedSignedPhysicalGeometry
