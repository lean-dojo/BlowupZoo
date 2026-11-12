/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Stage.InitialCopyIdentities

/-!
# The periodized initial potential and pressure

The initial state of Proposition 9.5 starts from the curls of the primary potentials. For each
signed label, the periodized copy potential and pressure are the Cartesian primary potential and
the physical primary pressure. On the annulus the comparison goes through a Cartesian
representative of each point, where the lifted potential is a single vector mode. Off the
annulus every copy coefficient vanishes on the mean graph, and so do both sides.

## Main definitions

* `scaledRepresentative`: a Cartesian point whose polar chart point is a given one.

## Main results

* `potential_periodized_eq`, `pressure_periodized_eq`: the periodized copies are the primary
  potential and pressure.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.5: the periodized initial potential and pressure are the primary ones.
-/

open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.InitialPhysicalData

open Set Function Filter WeightedClasses HarmonicCalculus
open CorrectionInitialization SelectedPrimaryBounds
open scoped Topology ContDiff BigOperators

attribute [local instance] Classical.propDecidable

section PhysicalCoordinates

/-- At positive radius, the mean graph of the chart of a Cartesian point is the slow part of
the common graph map of that point. -/
private theorem graph_cartesian_forward (h : ℝ) (n d : ℕ)
    (hd : d ≤ ChartScales.nativeIndex h n) (z : ProblemStatement.SpaceTime) (hr : 0 < z.2 0) :
    PhysicalMeanJetBounds.graph h n d (z.1, CylindricalResidual.chart z.2) =
      (PhysicalResidualTZ.swapCylinder
        ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
          (ChartScales.nativeIndex h n - d)).map z)).1 := by
  have hR : 0 < ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.2 0 :=
    mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) hr
  have hradius : PhysicalClassBounds.cartesianRadius
      (PhysicalGraphBounds.scaledRadial n (z.1, CylindricalResidual.chart z.2)) =
      ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.2 0 := by
    rw [SelectedSignedPhysicalData.scaledRadial_forward]
    exact (PolarCharts.radius_polar _ _).trans (abs_of_pos hR)
  have hp : PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2) =
      PolarCharts.polar (z.2 0, z.2 1) := by
    simp [PhysicalGraphBounds.radialProjection_apply, CylindricalResidual.chart, PolarCharts.polar]
  have hy := congrArg Prod.snd (PhysicalWaveSum.commonLift_formula h n d hd
    (z.1, CylindricalResidual.chart z.2))
  change (CommonCoverSolve.coverPower d).symm
      (PhysicalGraphBounds.nativeGraph h n (z.1, CylindricalResidual.chart z.2)) = _ at hy
  rw [PhysicalGraphBounds.radialProfile, SelectedSignedPhysicalData.radiusPower_eq_radius,
    hp, PolarCharts.radius_polar, abs_of_pos hr] at hy
  rw [PhysicalMeanJetBounds.graph, Function.comp_apply,
    PhysicalClassBounds.cylindricalMap_commonLift,
    PhysicalResidualBridge.commonGraph_map (ChartScales.Q_pos n) h _ hr, hradius, hy]
  simp only [PhysicalResidualTZ.swapCylinder_apply, PhysicalResidualTZ.swapSlow_apply,
    CylindricalResidual.chart, AxisymmetricResidual.pack_two]

/-- In a chart domain and angular window, the polar point of the common lift is the swapped
common graph image of the Cartesian point. -/
private theorem polarPoint_common_forward (h : ℝ) (n d : ℕ)
    (hd : d ≤ ChartScales.nativeIndex h n) {a : ℝ} (ha : 0 < a)
    (j : PolarCharts.Index) (z : ProblemStatement.SpaceTime) (hr : 0 < z.2 0)
    (hangle : z.2 1 - PolarCharts.offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hchart : PhysicalGraphBounds.scaledRadial n (z.1, CylindricalResidual.chart z.2) ∈
      PolarCharts.chartDomain a j) :
    polarPoint a j (PhysicalWaveSum.commonLift h n d (z.1, CylindricalResidual.chart z.2)) =
      PhysicalResidualTZ.swapCylinder
        ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
          (ChartScales.nativeIndex h n - d)).map z) := by
  apply Prod.ext
  · rw [polarPoint_fst ha j (by simpa only [PhysicalClassBounds.liftXY_commonLift] using hchart)]
    exact graph_cartesian_forward h n d hd z hr
  · have he := congrArg (fun q : PhysicalResidualBridge.Cylinder ↦ q.2)
      (SelectedSignedPhysicalData.cylinderAt_physical_forward h n ha j z hr hangle hchart)
    change (PolarCharts.chart a j (PhysicalGraphBounds.liftXY
      (PhysicalWaveSum.commonLift h n d (z.1, CylindricalResidual.chart z.2)))).2 = z.2 1
    change (PolarCharts.chart a j (PhysicalGraphBounds.liftXY
      (PhysicalGraphBounds.physicalLift h n (z.1, CylindricalResidual.chart z.2)))).2 = z.2 1 at he
    rw [PhysicalClassBounds.liftXY_commonLift]
    rw [PhysicalGraphBounds.liftXY_physicalLift] at he
    exact he

variable {B N0 : ℕ}

/-- The lifted vector potential on the common graph is a single vector mode of the potential
coefficient. -/
private theorem liftedPotential_eq_mode (l : SignedLabel B N0) (n : ℕ) (x : Point) :
    CurlClassBounds.vectorPotential ((cutCoefficients l).frequency n)
      PhysicalResidualBridge.ScaledGraph.radius
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
        (CommonWindow.index SelectedPrimary.h n)).radial
      PhysicalResidualBridge.ScaledGraph.angular
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
        (CommonWindow.index SelectedPrimary.h n)).axial
      (SelectedPrimaryCoherence.liftedPhase l.1 l.2 n)
        (SelectedPrimaryCoherence.liftedAmplitude l.1 l.2 n) x =
      HarmonicCalculus.vectorMode ((cutCoefficients l).frequency n) ((cutCoefficients l).phase n)
        (potentialCoefficient l n) (PhysicalResidualTZ.swapCylinder x) := by
  have hn := cut_normal_lifted l n x
  have ha : SelectedPrimaryCoherence.liftedAmplitude l.1 l.2 n x =
      (cutCoefficients l).amplitude n (PhysicalResidualTZ.swapCylinder x) := rfl
  have hp : SelectedPrimaryCoherence.liftedPhase l.1 l.2 n x =
      (cutCoefficients l).phase n (PhysicalResidualTZ.swapCylinder x) := rfl
  ext i
  simp only [CurlClassBounds.vectorPotential, HarmonicCalculus.vectorMode,
    HarmonicCalculus.mode, CurlClassBounds.coefficient, potentialCoefficient,
    HarmonicCalculus.carrier, ← hn, ha, hp]

/-- Before the terminal time and at positive radius, the physical potential is the scale
`Q ^ (-h)` times a vector mode on the common graph. -/
private theorem physicalPotential_eq_mode (l : SignedLabel B N0) (n : ℕ)
    {z : ProblemStatement.SpaceTime} (ht : z.1 < 1) (hr : 0 < z.2 0) :
    SelectedPrimaryCoherence.physicalPotential l.1 l.2 z =
      ChartScales.Q n ^ (-SelectedPrimary.h) •
        HarmonicCalculus.vectorMode ((cutCoefficients l).frequency n) ((cutCoefficients l).phase n)
          (potentialCoefficient l n) (PhysicalResidualTZ.swapCylinder
            ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
              (CommonWindow.index SelectedPrimary.h n)).map z)) := by
  have he := PhysicalCurlCovariance.referencePotential_eq_on (ChartScales.Q_pos n) SelectedPrimary.h
    (CommonWindow.index SelectedPrimary.h n) SelectedPrimaryCoherence.liftedDomain_open one_ne_zero
    (SelectedPrimary.chartCoefficients_frequency_pos l.1 l.2 n).ne'
    (SelectedPrimaryCoherence.liftedPhase_smooth l.1 l.2 n)
    (SelectedPrimaryCoherence.liftedAmplitude l.1 l.2 n)
    (SelectedPrimaryCoherence.physicalPhase l.1 l.2)
      (SelectedPrimaryCoherence.physicalAmplitude l.1 l.2)
    (fun z hz ↦ by
      simpa only [one_mul] using SelectedPrimaryCoherence.physicalPhase_eq l.1 l.2 n hz.1)
    (fun z hz ↦ SelectedPrimaryCoherence.physicalAmplitude_eq l.1 l.2 n hz.1)
    (SelectedPrimaryCoherence.physical_source n ht hr)
  exact he.trans (congrArg (fun v : ComplexVector ↦ ChartScales.Q n ^ (-SelectedPrimary.h) • v)
    (liftedPotential_eq_mode l n _))

/-- At its own band, the potential coefficient does not depend on the angle. -/
private theorem potentialCoefficient_angle (l : SignedLabel B N0) (x : LocalSignedRequest.Point)
    (θ : ℝ) :
    potentialCoefficient l (BaseChartJets.cellBand l.2) (x, θ) =
      potentialCoefficient l (BaseChartJets.cellBand l.2) (x, 0) := by
  rw [potentialCoefficient_self, potentialCoefficient_self]
  apply tsum_congr
  intro k
  exact InitialNativeRegularity.copyPotentialCoefficient_angle l k _ x θ

/-- Subtracting the gap from the native index gives the common window index. -/
private theorem commonIndex_gap_selected (l : SignedLabel B N0) :
    ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2) - gap (bandLabel l) =
      CommonWindow.index SelectedPrimary.h (BaseChartJets.cellBand l.2) :=
  Nat.sub_sub_self (CommonWindow.index_le_native SelectedPrimary.h _)

end PhysicalCoordinates

section PrimaryFieldIdentities

variable {B N0 : ℕ}

/-- Over the annulus, in a chart domain `j`, the common wave of a selected carrier is the same in
the chosen chart and in the chart `j`. -/
private theorem commonWave_chooseChart (l : SignedLabel B N0) (j : PolarCharts.Index)
    (w : ProblemStatement.SpaceTime)
    (hann : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w ∈
      PhysicalGraphBounds.annulus innerRadius outerRadius)
    (hj : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w ∈
      PolarCharts.chartDomain innerRadius j) (k : Frequency)
    (amp : PhysicalGraphBounds.LiftPoint → ℂ) :
    PhysicalWaveSum.commonWave innerRadius SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) SelectedPrimary.slots.radius
        ((selectedCarrier l k).withChart (PhysicalWaveSum.chooseChart innerRadius
          (PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w))) amp 1 w =
      PhysicalWaveSum.commonWave innerRadius SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) SelectedPrimary.slots.radius ((selectedCarrier l k).withChart j)
        amp 1 w := by
  obtain ⟨m, hm⟩ := carrier_integer (B := B) (N0 := N0) (bandLabel l) k
  rw [carrier_bandLabel] at hm
  exact PhysicalWaveSum.commonWave_charts_agree innerRadius_pos SelectedPrimary.h
    (BaseChartJets.cellBand l.2) (gap (bandLabel l)) SelectedPrimary.slots.radius
    (selectedCarrier l k) amp 1 w m hm _ j
    (PhysicalWaveSum.chooseChart_valid innerRadius_pos hann) hj

/-- In a chart domain over the annulus, the periodized potential is the rescaled rotated
vector mode at the polar point of the common lift. -/
private theorem potential_periodized_mode (l : SignedLabel B N0) (i : Fin 3)
    (j : PolarCharts.Index) (w : ProblemStatement.SpaceTime) (hw : w ∈ PhysicalWaveSum.preterminal)
    (hann : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w ∈
      PhysicalGraphBounds.annulus innerRadius outerRadius)
    (hj : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w ∈
      PolarCharts.chartDomain innerRadius j) :
    (potentialFamily B N0 i).periodized innerRadius SelectedPrimary.h
      SelectedPrimary.slots.radius (positiveIndex l) w =
      ChartScales.Q (BaseChartJets.cellBand l.2) ^ (-SelectedPrimary.h) •
        SelectedSignedPhysicalData.rotateCoefficient
          (PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w)
          (HarmonicCalculus.vectorMode ((cutCoefficients l).frequency (BaseChartJets.cellBand l.2))
            ((cutCoefficients l).phase (BaseChartJets.cellBand l.2))
            (potentialCoefficient l (BaseChartJets.cellBand l.2))
            (polarPoint innerRadius j
              (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
                (gap (bandLabel l)) w))) i := by
  have hc : PhysicalGraphBounds.liftXY
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w) ∈
        PolarCharts.chartDomain innerRadius j := by
          simpa only [PhysicalClassBounds.liftXY_commonLift] using hj
  have he (k : Frequency) := commonWave_chooseChart l j w hann hj k
    ((potentialFamily B N0 i).amplitude k (positiveIndex l))
  unfold PhysicalCopyBounds.CopyFamily.periodized
  simp_rw [potential_term, he, potential_commonWave l _ i j w hw,
    PhysicalClassBounds.liftXY_commonLift]
  rw [tsum_mul_right, tsum_const_smul'', potential_rotated_sum]
  have hpol : potentialCoefficient l (BaseChartJets.cellBand l.2) (polarPoint innerRadius j
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2) (gap (bandLabel l))
        w)) = potentialCoefficient l _ ((polarPoint innerRadius j
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w)).1, 0) :=
    potentialCoefficient_angle l _ _
  rw [polarPoint_fst innerRadius_pos j hc] at hpol
  rw [SelectedSignedPhysicalData.rotateCoefficient_vectorMode, hpol,
    SelectedSignedPhysicalData.cartesian_rotation]
  exact smul_mul_assoc _ _ _

/-- In a chart domain over the annulus, the periodized pressure is the rescaled mode at the
polar point of the common lift. -/
private theorem pressure_periodized_mode (l : SignedLabel B N0)
    (j : PolarCharts.Index) (w : ProblemStatement.SpaceTime) (hw : w ∈ PhysicalWaveSum.preterminal)
    (hann : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w ∈
      PhysicalGraphBounds.annulus innerRadius outerRadius)
    (hj : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w ∈
      PolarCharts.chartDomain innerRadius j) :
    (pressureFamily B N0).periodized innerRadius SelectedPrimary.h
      SelectedPrimary.slots.radius (positiveIndex l) w =
      ChartScales.Q (BaseChartJets.cellBand l.2) ^ (-(2 * CoordinateAlgebra.A SelectedPrimary.h)) •
        HarmonicCalculus.mode ((cutCoefficients l).frequency (BaseChartJets.cellBand l.2))
          ((cutCoefficients l).phase (BaseChartJets.cellBand l.2))
          ((cutCoefficients l).pressure (BaseChartJets.cellBand l.2))
          (polarPoint innerRadius j
            (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
              (gap (bandLabel l)) w)) := by
  have hc : PhysicalGraphBounds.liftXY
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w) ∈
        PolarCharts.chartDomain innerRadius j := by
          simpa only [PhysicalClassBounds.liftXY_commonLift] using hj
  have he (k : Frequency) := commonWave_chooseChart l j w hann hj k
    ((pressureFamily B N0).amplitude k (positiveIndex l))
  unfold PhysicalCopyBounds.CopyFamily.periodized
  simp_rw [pressure_term, he, pressure_commonWave l _ j w hw]
  rw [tsum_mul_right, tsum_const_smul'', ← cut_pressure_self]
  have hpol : (cutCoefficients l).pressure (BaseChartJets.cellBand l.2) (polarPoint innerRadius j
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2) (gap (bandLabel l))
        w)) = (cutCoefficients l).pressure _ ((polarPoint innerRadius j
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w)).1, 0) := rfl
  rw [polarPoint_fst innerRadius_pos j hc] at hpol
  rw [HarmonicCalculus.mode, hpol]
  exact smul_mul_assoc _ _ _

/-- In a chart domain over the annulus, the real part of the periodized potential is the
Cartesian primary potential. -/
private theorem potential_periodized_cartesian (l : SignedLabel B N0) (i : Fin 3)
    (j : PolarCharts.Index) (z : ProblemStatement.SpaceTime) (ht : z.1 < 1) (hr : 0 < z.2 0)
    (hangle : z.2 1 - PolarCharts.offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hann : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2)
      (z.1, CylindricalResidual.chart z.2) ∈
      PhysicalGraphBounds.annulus innerRadius outerRadius)
    (hj : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2)
      (z.1, CylindricalResidual.chart z.2) ∈
      PolarCharts.chartDomain innerRadius j) :
    ((potentialFamily B N0 i).periodized innerRadius SelectedPrimary.h SelectedPrimary.slots.radius
      (positiveIndex l) (z.1, CylindricalResidual.chart z.2)).re =
      SelectedPrimaryCoherence.cartesianPotential l.1 l.2
        (z.1, CylindricalResidual.chart z.2) i := by
  let w := (z.1, CylindricalResidual.chart z.2)
  have hmap := polarPoint_common_forward SelectedPrimary.h (BaseChartJets.cellBand l.2)
    (gap (bandLabel l)) (gap_native (bandLabel l)) innerRadius_pos j z hr hangle hj
  rw [commonIndex_gap_selected] at hmap
  have hc : PhysicalGraphBounds.liftXY
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w) ∈
        PolarCharts.chartDomain innerRadius j := by
          simpa only [PhysicalClassBounds.liftXY_commonLift] using hj
  have ha : (PolarCharts.chart innerRadius j
      (PhysicalGraphBounds.liftXY
        (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
          (gap (bandLabel l)) w))).2 = z.2 1 :=
    congrArg Prod.snd hmap
  have hp := physicalPotential_eq_mode l (BaseChartJets.cellBand l.2) ht hr
  have he := SelectedSignedPhysicalData.rotateCoefficient_chart_re innerRadius_pos j hc
    (ChartScales.Q (BaseChartJets.cellBand l.2) ^ (-SelectedPrimary.h) •
      HarmonicCalculus.vectorMode ((cutCoefficients l).frequency (BaseChartJets.cellBand l.2))
        ((cutCoefficients l).phase (BaseChartJets.cellBand l.2))
          (potentialCoefficient l (BaseChartJets.cellBand l.2))
        (polarPoint innerRadius j
          (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
            (gap (bandLabel l)) w))) i
  rw [SelectedSignedPhysicalData.rotateCoefficient_real_smul, Pi.smul_apply] at he
  rw [ha, hmap, ← hp] at he
  rw [potential_periodized_mode l i j (z.1, CylindricalResidual.chart z.2) ht hann hj, hmap]
  have hcart := SelectedPrimaryCoherence.globalPotential_forward
    (SelectedPrimaryCoherence.physicalAxisRadius_pos l.2)
    (SelectedPrimaryCoherence.physicalPotential l.1 l.2)
    (SelectedPrimaryCoherence.physicalPotential_periodic l.1 l.2)
    (SelectedPrimaryCoherence.physicalPotential_zero_axis l.1 l.2) (z := z) hr
  have hh := he.trans (congrArg (fun v : ℝ^3 ↦ v i) hcart).symm
  simp only [PhysicalClassBounds.liftXY_commonLift, w] at hh ⊢
  exact hh

/-- In a chart domain over the annulus, the real part of the periodized pressure is the
physical primary pressure. -/
private theorem pressure_periodized_physical (l : SignedLabel B N0)
    (j : PolarCharts.Index) (z : ProblemStatement.SpaceTime) (ht : z.1 < 1) (hr : 0 < z.2 0)
    (hangle : z.2 1 - PolarCharts.offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hann : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2)
      (z.1, CylindricalResidual.chart z.2) ∈
      PhysicalGraphBounds.annulus innerRadius outerRadius)
    (hj : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2)
      (z.1, CylindricalResidual.chart z.2) ∈
      PolarCharts.chartDomain innerRadius j) :
    ((pressureFamily B N0).periodized innerRadius SelectedPrimary.h SelectedPrimary.slots.radius
      (positiveIndex l) (z.1, CylindricalResidual.chart z.2)).re =
      SelectedPrimaryCoherence.physicalPressure l.1 l.2 z := by
  have hmap := polarPoint_common_forward SelectedPrimary.h (BaseChartJets.cellBand l.2)
    (gap (bandLabel l)) (gap_native (bandLabel l)) innerRadius_pos j z hr hangle hj
  rw [commonIndex_gap_selected] at hmap
  rw [pressure_periodized_mode l j (z.1, CylindricalResidual.chart z.2) ht hann hj, hmap]
  rw [Complex.smul_re]
  change ChartScales.Q (BaseChartJets.cellBand l.2) ^
    (-(2 * CoordinateAlgebra.A SelectedPrimary.h)) *
    (SelectedPrimary.piece region l.1 l.2).pressure (BaseChartJets.cellBand l.2)
      (PhysicalResidualTZ.swapCylinder
        ((PhysicalResidualBridge.commonGraph (ChartScales.Q (BaseChartJets.cellBand l.2))
        SelectedPrimary.h
          (CommonWindow.index SelectedPrimary.h (BaseChartJets.cellBand l.2))).map z)) = _
  rw [SelectedPrimaryCoherence.piece_physical_pressure region l.1 l.2 _ hr, ← mul_assoc,
    ← Real.rpow_add (ChartScales.Q_pos _), neg_add_cancel, Real.rpow_zero, one_mul]

end PrimaryFieldIdentities

section GlobalPrimaryPotential

/-- A Cartesian point with the same time and axial coordinate whose chart is `w`, built from
polar chart `j` at scale `Q n`. -/
noncomputable def scaledRepresentative (a : ℝ) (j : PolarCharts.Index) (n : ℕ)
    (w : ProblemStatement.SpaceTime) : ProblemStatement.SpaceTime :=
  (w.1, AxisymmetricResidual.pack
    (ChartScales.Q n ^ (1 / 2 : ℝ) *
      (PolarCharts.chart a j (PhysicalGraphBounds.scaledRadial n w)).1)
    (PolarCharts.chart a j (PhysicalGraphBounds.scaledRadial n w)).2 (w.2 2))

/-- In the chart domain, the scaled representative has time `w.1`, positive radius, angle in
the window of chart `j`, and chart `w`. -/
private theorem scaledRepresentative_spec {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) (n : ℕ)
    (w : ProblemStatement.SpaceTime)
    (hj : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a j) :
    (scaledRepresentative a j n w).1 = w.1 ∧
    0 < (scaledRepresentative a j n w).2 0 ∧
    (scaledRepresentative a j n w).2 1 - PolarCharts.offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
    ((scaledRepresentative a j n w).1, CylindricalResidual.chart
      (scaledRepresentative a j n w).2) = w := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [scaledRepresentative, AxisymmetricResidual.pack_zero]
    rw [SelectedSignedPhysicalData.chart_radius ha j hj]
    exact mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _)
      (SelectedSignedPhysicalData.chart_radius_pos ha j hj)
  · simp only [scaledRepresentative, AxisymmetricResidual.pack_one,
      PolarCharts.chart_eq_localChart ha j hj, PolarCharts.localChart_apply, add_sub_cancel_right]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  · have he := (congrArg (fun y : Plane ↦ ChartScales.Q n ^ (1 / 2 : ℝ) • y)
        (PolarCharts.polar_chart ha j hj)).trans (PhysicalGraphBounds.unscale_radial n w)
    apply Prod.ext
    · rfl
    ext i
    fin_cases i
    · simpa [scaledRepresentative, CylindricalResidual.chart,
        PhysicalGraphBounds.radialProjection_apply,
        PolarCharts.polar, mul_assoc] using congrArg Prod.fst he
    · simpa [scaledRepresentative, CylindricalResidual.chart,
        PhysicalGraphBounds.radialProjection_apply,
        PolarCharts.polar, mul_assoc] using congrArg Prod.snd he
    · simp [scaledRepresentative, CylindricalResidual.chart]

/-- Off the axis, every point has a Cartesian representative with positive radius. -/
private theorem exists_scaledRepresentative (n : ℕ) (w : ProblemStatement.SpaceTime)
    (hw : PhysicalGraphBounds.radialProjection w ≠ 0) :
    ∃ z : ProblemStatement.SpaceTime, z.1 = w.1 ∧ 0 < z.2 0 ∧
      (z.1, CylindricalResidual.chart z.2) = w := by
  have hn : PhysicalGraphBounds.scaledRadial n w ≠ 0 := by
    intro h
    apply hw
    rw [← PhysicalGraphBounds.unscale_radial n w, h, smul_zero]
  let a := ‖PhysicalGraphBounds.scaledRadial n w‖
  have ha : 0 < a := norm_pos_iff.mpr hn
  have hann : PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a a :=
    ⟨by simp only [Metric.mem_closedBall, dist_zero_right]; exact le_rfl,
      by change a ≤ ‖PhysicalGraphBounds.scaledRadial n w‖; exact le_rfl⟩
  let j := PhysicalWaveSum.chooseChart a (PhysicalGraphBounds.scaledRadial n w)
  have hj := PhysicalWaveSum.chooseChart_valid ha hann
  have hz := scaledRepresentative_spec ha j n w hj
  exact ⟨scaledRepresentative a j n w, hz.1, hz.2.1, hz.2.2.2⟩

variable {B N0 : ℕ}

/-- Off the annulus, every copy amplitude and copy pressure coefficient vanishes on the mean
graph. -/
private theorem copy_zero_off_annulus (l : SignedLabel B N0) (k : Frequency)
    {w : ProblemStatement.SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hann : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w ∉
      PhysicalGraphBounds.annulus innerRadius outerRadius) :
    copyAmplitude l k (BaseChartJets.cellBand l.2)
      (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w, 0) = 0 ∧
      copyPressureCoefficient l k (BaseChartJets.cellBand l.2)
        (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
          (gap (bandLabel l)) w, 0) = 0 := by
  have h (hne : cutNativeVelocity l
    (nativeAt (bandLabel l) k
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w)) ≠ 0 ∨
      cutNativePressure l
        (nativeAt (bandLabel l) k
          (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
            (gap (bandLabel l)) w)) ≠ 0) : False :=
    hann (by simpa only [PhysicalClassBounds.liftXY_commonLift] using (cut_pair_annulus l _ k _
      (PhysicalMeanJetBounds.graph_time_pos SelectedPrimary.h _ (gap (bandLabel l)) hw) hne).1)
  exact ⟨(copyAmplitude_nativeAt l k _).trans (not_not.1 (h ∘ Or.inl)),
    (copyPressure_nativeAt l k _).trans (not_not.1 (h ∘ Or.inr))⟩

/-- If the potential coefficient vanishes on the mean graph, the Cartesian potential vanishes. -/
private theorem cartesianPotential_zero_of_common_zero (l : SignedLabel B N0)
    (w : ProblemStatement.SpaceTime) (hw : w ∈ PhysicalWaveSum.preterminal)
    (hz : potentialCoefficient l (BaseChartJets.cellBand l.2)
      (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w, 0) = 0) :
    SelectedPrimaryCoherence.cartesianPotential l.1 l.2 w = 0 := by
  by_cases haxis : PhysicalGraphBounds.radialProjection w = 0
  · apply (PhysicalCurlCovariance.globalCartesianPotential_zero_germ
      (SelectedPrimaryCoherence.physicalAxisRadius_pos l.2)
      (SelectedPrimaryCoherence.physicalPotential_zero_axis l.1 l.2) ?_).eq_of_nhds
    simpa [haxis, PolarCharts.radius] using SelectedPrimaryCoherence.physicalAxisRadius_pos l.2
  · obtain ⟨z, ht, hr, hb⟩ := exists_scaledRepresentative (BaseChartJets.cellBand l.2) w haxis
    have hg := graph_cartesian_forward SelectedPrimary.h (BaseChartJets.cellBand l.2)
      (gap (bandLabel l)) (gap_native (bandLabel l)) z hr
    rw [commonIndex_gap_selected, hb] at hg
    have hpnt : PhysicalResidualTZ.swapCylinder
        ((PhysicalResidualBridge.commonGraph
          (ChartScales.Q (BaseChartJets.cellBand l.2)) SelectedPrimary.h
          (CommonWindow.index SelectedPrimary.h (BaseChartJets.cellBand l.2))).map z) =
        (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
          (gap (bandLabel l)) w, z.2 1) :=
      Prod.ext hg.symm rfl
    have hphys : SelectedPrimaryCoherence.physicalPotential l.1 l.2 z = 0 := by
      rw [physicalPotential_eq_mode l _ (by simp only [ht]; exact hw) hr, hpnt]
      ext i
      simp only [Pi.smul_apply, HarmonicCalculus.vectorMode, HarmonicCalculus.mode,
        potentialCoefficient_angle, hz, Pi.zero_apply, zero_mul, smul_zero]
    have he := SelectedPrimaryCoherence.globalPotential_forward
      (SelectedPrimaryCoherence.physicalAxisRadius_pos l.2)
      (SelectedPrimaryCoherence.physicalPotential l.1 l.2)
      (SelectedPrimaryCoherence.physicalPotential_periodic l.1 l.2)
      (SelectedPrimaryCoherence.physicalPotential_zero_axis l.1 l.2) (z := z) hr
    have hzero : PhysicalCurlCovariance.realVector (0 : ComplexVector) = 0 := by
      ext i
      simp
    simp only [hphys, hzero, map_zero, hb] at he
    exact he

/-- Every periodized initial potential is the
Cartesian primary potential, including the zero region and the axis. -/
theorem potential_periodized_eq (l : SignedLabel B N0) (i : Fin 3)
    (w : ProblemStatement.SpaceTime) (hw : w ∈ PhysicalWaveSum.preterminal) :
    ((potentialFamily B N0 i).periodized innerRadius SelectedPrimary.h SelectedPrimary.slots.radius
      (positiveIndex l) w).re = SelectedPrimaryCoherence.cartesianPotential l.1 l.2 w i := by
  by_cases hann : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w ∈
      PhysicalGraphBounds.annulus innerRadius outerRadius
  · let j := PhysicalWaveSum.chooseChart innerRadius
      (PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w)
    have hj := PhysicalWaveSum.chooseChart_valid innerRadius_pos hann
    let z := scaledRepresentative innerRadius j (BaseChartJets.cellBand l.2) w
    have hz : z.1 = w.1 ∧ 0 < z.2 0 ∧
        z.2 1 - PolarCharts.offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        (z.1, CylindricalResidual.chart z.2) = w :=
      scaledRepresentative_spec innerRadius_pos j (BaseChartJets.cellBand l.2) w hj
    have he := potential_periodized_cartesian l i j z
      (by simp only [hz.1]; exact hw) hz.2.1 hz.2.2.1
      (by simpa only [hz.2.2.2] using hann) (by simpa only [hz.2.2.2] using hj)
    simpa only [hz.2.2.2] using he
  · have hp : potentialCoefficient l (BaseChartJets.cellBand l.2)
      (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w, 0) = 0 := by
      apply potentialCoefficient_zero
      rw [cut_amplitude_self]
      exact (tsum_congr fun k ↦ (copy_zero_off_annulus l k hw hann).1).trans tsum_zero
    have hz := cartesianPotential_zero_of_common_zero l w hw hp
    rw [potential_periodized l i w hw, hp, hz]
    simp [map_zero, smul_zero, zero_mul, Complex.zero_re]

end GlobalPrimaryPotential

section GlobalPrimaryPressure

variable {B N0 : ℕ}

/-- The physical pressure coefficient: the periodic Gaussian times the absolute pressure at
the physical lift. -/
noncomputable def physicalPressureCoefficient (l : SignedLabel B N0)
    (z : ProblemStatement.SpaceTime) : ℂ :=
  SelectedPrimary.periodicGaussian l.1 l.2 (SelectedPrimaryCoherence.physicalLift z).1.2 •
    SelectedPrimary.absolutePressure l.1 l.2 (SelectedPrimaryCoherence.physicalLift z).1

/-- The physical pressure is the real part of a single mode of its coefficient. -/
private theorem physicalPressure_mode (l : SignedLabel B N0) (z : ProblemStatement.SpaceTime) :
    SelectedPrimaryCoherence.physicalPressure l.1 l.2 z =
      (HarmonicCalculus.mode 1 (SelectedPrimaryCoherence.physicalPhase l.1 l.2)
        (physicalPressureCoefficient l) z).re := rfl

/-- The physical pressure is `2π`-periodic in the angle. -/
private theorem physicalPressure_periodic (l : SignedLabel B N0) (t r z : ℝ) :
    Periodic (fun θ ↦ SelectedPrimaryCoherence.physicalPressure l.1 l.2
      (t, AxisymmetricResidual.pack r θ z)) (2 * Real.pi) := by
  have hinv : CopyAngularInvariance.Invariant SelectedPrimaryCoherence.physicalAngular
      (physicalPressureCoefficient l) := fun x t ↦ by
    unfold physicalPressureCoefficient
    rw [SelectedPrimaryCoherence.physicalLift_angular]
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  have hh := PhysicalParticularWave.mode_fullTurn
    (PrimaryGeometryAssembly.angularMode SelectedPrimary.certificate SelectedPrimary.modulation
      (SelectedPrimary.choice B N0).prepared l.1 l.2)
    (SelectedPrimaryCoherence.physicalPhase_angular l.1 l.2)
    hinv (one_mul _)
  intro θ
  change SelectedPrimaryCoherence.physicalPressure l.1 l.2
      (t, AxisymmetricResidual.pack r (θ + 2 * Real.pi) z) =
    SelectedPrimaryCoherence.physicalPressure l.1 l.2 (t, AxisymmetricResidual.pack r θ z)
  rw [physicalPressure_mode, physicalPressure_mode]
  apply congrArg Complex.re
  simpa only [SelectedPrimaryCoherence.physicalAngular,
    PhysicalParticularWave.angle_translate_pack] using
    hh (t, AxisymmetricResidual.pack r θ z)

/-- Packing the three coordinates of a point returns the point. -/
private theorem space_pack (q : ℝ^3) :
    AxisymmetricResidual.pack (q 0) (q 1) (q 2) = q := by
  ext i
  fin_cases i <;> simp

/-- Two positive-radius points with the same chart have the same physical pressure. -/
private theorem physicalPressure_eq_of_chart_eq (l : SignedLabel B N0)
    {z z' : ProblemStatement.SpaceTime} (hr : 0 < z.2 0) (hr' : 0 < z'.2 0)
    (he : (z.1, CylindricalResidual.chart z.2) = (z'.1, CylindricalResidual.chart z'.2)) :
    SelectedPrimaryCoherence.physicalPressure l.1 l.2 z =
      SelectedPrimaryCoherence.physicalPressure l.1 l.2 z' := by
  have ht0 := congrArg (fun w : ProblemStatement.SpaceTime ↦ w.1) he
  have ht : z.1 = z'.1 := ht0
  have hz : z.2 2 = z'.2 2 := by
    simpa [CylindricalResidual.chart] using congrArg
      (fun x : ProblemStatement.SpaceTime ↦ x.2 2) he
  have hpolar : PolarCharts.polar (z.2 0, z.2 1) = PolarCharts.polar (z'.2 0, z'.2 1) := by
    simpa [PhysicalGraphBounds.radialProjection_apply, CylindricalResidual.chart,
      PolarCharts.polar] using
      congrArg PhysicalGraphBounds.radialProjection he
  have hrad : z.2 0 = z'.2 0 := by
    have hh := congrArg PolarCharts.radius hpolar
    simpa only [PolarCharts.radius_polar, abs_of_pos hr, abs_of_pos hr'] using hh
  let f : Plane → ℝ := fun q ↦ SelectedPrimaryCoherence.physicalPressure l.1 l.2
    (z'.1, AxisymmetricResidual.pack q.1 q.2 (z'.2 2))
  have hval := SelectedPrimaryCoherence.periodic_value_of_polar_eq f
    (fun r ↦ physicalPressure_periodic l z'.1 r (z'.2 2)) hr'.ne' hrad hpolar
  calc
    _ = f (z.2 0, z.2 1) := by
      apply congrArg (SelectedPrimaryCoherence.physicalPressure l.1 l.2)
      apply Prod.ext
      · exact ht
      · change z.2 = AxisymmetricResidual.pack (z.2 0) (z.2 1) (z'.2 2)
        rw [← hz, space_pack]
    _ = f (z'.2 0, z'.2 1) := hval
    _ = _ := by
      change SelectedPrimaryCoherence.physicalPressure l.1 l.2
        (z'.1, AxisymmetricResidual.pack (z'.2 0) (z'.2 1) (z'.2 2)) = _
      rw [space_pack]

/-- If the cut pressure coefficient vanishes on the mean graph, the physical pressure
vanishes. -/
private theorem physicalPressure_zero_of_common_zero (l : SignedLabel B N0)
    (z : ProblemStatement.SpaceTime) (hr : 0 < z.2 0)
    (hz : (cutCoefficients l).pressure (BaseChartJets.cellBand l.2)
      (PhysicalMeanJetBounds.graph SelectedPrimary.h
        (BaseChartJets.cellBand l.2) (gap (bandLabel l))
        (z.1, CylindricalResidual.chart z.2), 0) = 0) :
    SelectedPrimaryCoherence.physicalPressure l.1 l.2 z = 0 := by
  have hg := graph_cartesian_forward SelectedPrimary.h (BaseChartJets.cellBand l.2)
    (gap (bandLabel l)) (gap_native (bandLabel l)) z hr
  rw [commonIndex_gap_selected] at hg
  have hpnt : PhysicalResidualTZ.swapCylinder
      ((PhysicalResidualBridge.commonGraph
        (ChartScales.Q (BaseChartJets.cellBand l.2)) SelectedPrimary.h
        (CommonWindow.index SelectedPrimary.h (BaseChartJets.cellBand l.2))).map z) =
      (PhysicalMeanJetBounds.graph SelectedPrimary.h
        (BaseChartJets.cellBand l.2) (gap (bandLabel l))
        (z.1, CylindricalResidual.chart z.2), z.2 1) := Prod.ext hg.symm rfl
  have he := SelectedPrimaryCoherence.piece_physical_pressure region l.1 l.2
    (BaseChartJets.cellBand l.2) hr
  rw [hpnt] at he
  have hp : (cutCoefficients l).pressure (BaseChartJets.cellBand l.2)
      (PhysicalMeanJetBounds.graph SelectedPrimary.h
        (BaseChartJets.cellBand l.2) (gap (bandLabel l))
        (z.1, CylindricalResidual.chart z.2), z.2 1) = 0 := hz
  change (HarmonicCalculus.mode ((cutCoefficients l).frequency (BaseChartJets.cellBand l.2))
    ((cutCoefficients l).phase (BaseChartJets.cellBand l.2))
      ((cutCoefficients l).pressure (BaseChartJets.cellBand l.2))
      _).re = _ at he
  simp only [HarmonicCalculus.mode, hp, zero_mul, Complex.zero_re] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Real.rpow_pos_of_pos (ChartScales.Q_pos _) _).ne'

/-- The periodized pressure agrees with the original cylindrical
pressure on every positive-radius physical chart, with all angular
branches identified by the proved integer harmonic periodicity. -/
theorem pressure_periodized_eq (l : SignedLabel B N0)
    (z : ProblemStatement.SpaceTime) (ht : z.1 < 1) (hr : 0 < z.2 0) :
    ((pressureFamily B N0).periodized innerRadius SelectedPrimary.h SelectedPrimary.slots.radius
      (positiveIndex l) (z.1, CylindricalResidual.chart z.2)).re =
      SelectedPrimaryCoherence.physicalPressure l.1 l.2 z := by
  let w := (z.1, CylindricalResidual.chart z.2)
  by_cases hann : PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w ∈
      PhysicalGraphBounds.annulus innerRadius outerRadius
  · let j := PhysicalWaveSum.chooseChart innerRadius
      (PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w)
    have hj := PhysicalWaveSum.chooseChart_valid innerRadius_pos hann
    let q := scaledRepresentative innerRadius j (BaseChartJets.cellBand l.2) w
    have hq : q.1 = w.1 ∧ 0 < q.2 0 ∧
        q.2 1 - PolarCharts.offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        (q.1, CylindricalResidual.chart q.2) = w :=
      scaledRepresentative_spec innerRadius_pos j (BaseChartJets.cellBand l.2) w hj
    have he := pressure_periodized_physical l j q (by simpa only [hq.1] using ht) hq.2.1 hq.2.2.1
      (by simpa only [hq.2.2.2] using hann) (by simpa only [hq.2.2.2] using hj)
    have hp := physicalPressure_eq_of_chart_eq l hq.2.1 hr hq.2.2.2
    simpa only [hq.2.2.2] using he.trans hp
  · have hp : (cutCoefficients l).pressure (BaseChartJets.cellBand l.2)
      (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w, 0) = 0 := by
      rw [cut_pressure_self]
      exact (tsum_congr fun k ↦ (copy_zero_off_annulus (w := w) l k ht hann).2).trans tsum_zero
    have hz := physicalPressure_zero_of_common_zero l z hr hp
    rw [pressure_periodized l w ht, hp, hz]
    simp only [smul_zero, zero_mul, Complex.zero_re]

end GlobalPrimaryPressure

end NavierStokes.InitialPhysicalData
