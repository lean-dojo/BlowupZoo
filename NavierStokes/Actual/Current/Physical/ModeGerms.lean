/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Current.Particular.Physical
import NavierStokes.Iteration.Uniform.PolarGraph
import NavierStokes.Actual.Current.Physical.ChartJets

/-!
# Normalized polar germs of the current particular modes

Each current particular mode is defined on the dyadic band `n` through a native point indexed by the
common cover of Section 6.3. Near every point of a valid normalized polar chart, the physical
potential and pressure modes agree with explicit germs. The germs retain the current solve, its
chosen phase and its Cartesian rotation, and are written in the common-cover lift. Ambient germ
equality is what the Cartesian derivative estimates of Section 9.4 need at every order.
-/

open NavierStokes.SelectedParticularStageControls (Label)

noncomputable section

namespace NavierStokes.CurrentPhysicalModeGerms

open Set Function Filter ProblemStatement
open CorrectionState CorrectionStep CorrectionInitialization
open scoped Topology ContDiff

/-- The exact common-lift chart is the same cylindrical graph as the
one used by the current physical solve. -/
private theorem cylinderAt_commonLift (h : ℝ) (n d : ℕ)
    (hd : d ≤ ChartScales.nativeIndex h n) {a : ℝ} (ha : 0 < a)
    (i : PolarCharts.Index) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    SelectedSignedPhysicalData.cylinderAt a i (PhysicalWaveSum.commonLift h n d w) =
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (ChartScales.nativeIndex h n - d)).map
        (ResidualPolarGraph.cylindricalPoint a i n w) := by
  have hl : PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n d w) ∈
      PolarCharts.chartDomain a i := by
    rwa [PhysicalClassBounds.liftXY_commonLift]
  apply PhysicalResidualTZ.swapCylinder.injective
  change PhysicalResidualTZ.swapCylinder
    (SelectedSignedPhysicalData.cylinderAt a i (PhysicalWaveSum.commonLift h n d w)) =
      PhysicalResidualTZ.graphMapTZ
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
          (ChartScales.nativeIndex h n - d)) (ResidualPolarGraph.cylindricalPoint a i n w)
  rw [ResidualPolarGraph.graphMapTZ_cylindricalPoint ha h i n d hd hw]
  apply Prod.ext
  · change PhysicalResidualTZ.swapSlow
      (SelectedSignedPhysicalData.cylinderAt a i (PhysicalWaveSum.commonLift h n d w)).1 =
        PhysicalMeanJetBounds.graph h n d w
    rw [SelectedSignedPhysicalData.cylinderAt_fst ha i hl]
    rfl
  · change (PolarCharts.chart a i
      (PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n d w))).2 =
        (PolarCharts.chart a i (PhysicalGraphBounds.scaledRadial n w)).2
    rw [PhysicalClassBounds.liftXY_commonLift]

/-- Taking real parts commutes with real scalar multiplication. -/
private theorem realVector_smul (c : ℝ) (v : HarmonicCalculus.ComplexVector) :
    PhysicalCurlCovariance.realVector (c • v) =
      c • PhysicalCurlCovariance.realVector v := by
  ext i
  fin_cases i <;> simp [PhysicalCurlCovariance.realVector, Complex.real_smul]

/-- The radial projection is `√Q_n` times the scaled radial point. -/
private theorem radialProjection_eq_sqrt_smul (n : ℕ) (w : SpaceTime) :
    PhysicalGraphBounds.radialProjection w =
      Real.sqrt (ChartScales.Q n) • PhysicalGraphBounds.scaledRadial n w := by
  have hscale : Real.sqrt (ChartScales.Q n) * ChartScales.Q n ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (ChartScales.Q_pos n)]
    norm_num
  change PhysicalGraphBounds.radialProjection w =
    Real.sqrt (ChartScales.Q n) •
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) • PhysicalGraphBounds.radialProjection w)
  rw [smul_smul, hscale, one_smul]

/-- A point whose scaled radial point lies in a polar chart domain lies in the
Cartesian domain of the rescaled chart. -/
private theorem physical_chart_mem (n : ℕ) {a : ℝ} (i : PolarCharts.Index) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    w ∈ SelectedMeanPotentialRealization.cartesianDomain (Real.sqrt (ChartScales.Q n) * a) i := by
  change PhysicalGraphBounds.radialProjection w ∈
    PolarCharts.chartDomain (Real.sqrt (ChartScales.Q n) * a) i
  rw [radialProjection_eq_sqrt_smul n w]
  exact CurrentPhysicalChartJets.chartDomain_smul (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) i hw

/-- The angle of the rescaled polar chart at the radial projection is the polar
graph angle. -/
private theorem physical_chart_angle (n : ℕ) {a : ℝ} (ha : 0 < a)
    (i : PolarCharts.Index) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    (PolarCharts.chart (Real.sqrt (ChartScales.Q n) * a) i
      (PhysicalGraphBounds.radialProjection w)).2 = ResidualPolarGraph.angle a i n w := by
  rw [radialProjection_eq_sqrt_smul n w]
  have hh := CurrentPhysicalChartJets.chart_smul ha
    (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) i hw
  have he := congrArg Prod.snd hh
  simpa only [ResidualPolarGraph.angle] using he

/-- The physical chart uses the same angular branch as the normalized
chart, with the physical radius restored. -/
theorem physical_polarCoordinates (n : ℕ) {a : ℝ} (ha : 0 < a)
    (i : PolarCharts.Index) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    PhysicalCurlCovariance.polarCoordinates (Real.sqrt (ChartScales.Q n) * a) i w =
      ResidualPolarGraph.cylindricalPoint a i n w := by
  have hp : PolarCharts.chart (Real.sqrt (ChartScales.Q n) * a) i
      (PhysicalGraphBounds.radialProjection w) =
        (PolarCharts.radius (PhysicalGraphBounds.radialProjection w),
            ResidualPolarGraph.angle a i n w) :=
    Prod.ext (SelectedSignedPhysicalData.chart_radius
      (mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) ha) i (physical_chart_mem n i hw))
      (physical_chart_angle n ha i hw)
  simp only [PhysicalCurlCovariance.polarCoordinates, PhysicalCurlCovariance.polarInput,
    hp, ResidualPolarGraph.cylindricalPoint]

/-- The current native map uses the common index, as opposed to the
larger native index of the unmodified lift. -/
theorem nativeMap_commonChart (n : ℕ) {a : ℝ} (ha : 0 < a)
    (i : PolarCharts.Index) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    PhysicalParticularWave.nativeMap SelectedPrimary.h (ChartScales.Q n)
      (CommonWindow.index SelectedPrimary.h n)
      (PhysicalCurlCovariance.polarCoordinates (Real.sqrt (ChartScales.Q n) * a) i w) =
        PhysicalParticularWave.waveEquiv
          (SelectedSignedPhysicalData.cylinderAt a i
            (PhysicalWaveSum.commonLift SelectedPrimary.h n (commonGap n) w)) := by
  rw [physical_polarCoordinates n ha i hw, PhysicalParticularWave.nativeMap,
    ← commonGap_index n]
  exact congrArg PhysicalParticularWave.waveEquiv
    (cylinderAt_commonLift SelectedPrimary.h n (commonGap n) (Nat.sub_le _ _) ha i hw).symm

/-- The Cartesian rotation at the radial projection equals the rotation at the
common lift. -/
private theorem rotation_commonLift (h : ℝ) (n d : ℕ) (w : SpaceTime) :
    CartesianCopySource.rotationMap (PhysicalGraphBounds.radialProjection w) =
      CartesianCopySource.rotationMap
        (PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n d w)) := by
  rw [PhysicalClassBounds.liftXY_commonLift]
  exact (CurrentPhysicalChartJets.rotationMap_smul
    (Real.rpow_pos_of_pos (ChartScales.Q_pos n) (-(1 / 2 : ℝ)))
    (PhysicalGraphBounds.radialProjection w)).symm

variable {B N0 : ℕ}

/-- Pointwise equality to the current potential on a valid
normalized polar chart. -/
private theorem localPotentialMode_eq (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier SelectedPrimary.h n)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    SelectedCurrentParticularPhysical.localPotentialMode x l j n w =
      ChartScales.Q n ^ (-SelectedPrimary.h) • PhysicalCurlCovariance.realVector
        (CartesianCopySource.rotationMap
          (PhysicalGraphBounds.liftXY
            (PhysicalWaveSum.commonLift SelectedPrimary.h n (commonGap n) w))
          (SelectedCurrentParticularPhysical.nativePotential x l j n
            (PhysicalParticularWave.waveEquiv (SelectedSignedPhysicalData.cylinderAt a i
              (PhysicalWaveSum.commonLift SelectedPrimary.h n (commonGap n) w))))) := by
  unfold SelectedCurrentParticularPhysical.localPotentialMode
  rw [SelectedCurrentParticularPhysical.periodic_cylinderPoint_eq_chart
    (SelectedCurrentParticularPhysical.cylindricalPotential_periodic x l j hf n)
    (mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) ha) i (physical_chart_mem n i hw)]
  unfold SelectedCurrentParticularPhysical.cylindricalPotential
  rw [nativeMap_commonChart n ha i hw, rotation_commonLift SelectedPrimary.h n (commonGap n) w,
    map_smul, realVector_smul]

/-- Pointwise formula for the physical pressure mode on a valid normalized polar chart. -/
private theorem localPressureMode_eq (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier SelectedPrimary.h n)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    SelectedCurrentParticularPhysical.localPressureMode x l j n w =
      ChartScales.Q n ^ (-2 * CoordinateAlgebra.A SelectedPrimary.h) *
        (SelectedCurrentParticularPhysical.nativePressure x l j n
          (PhysicalParticularWave.waveEquiv (SelectedSignedPhysicalData.cylinderAt a i
            (PhysicalWaveSum.commonLift SelectedPrimary.h n (commonGap n) w)))).re := by
  rw [SelectedCurrentParticularPhysical.localPressureMode_eq_chart x l j hf n
    (mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) ha) i (physical_chart_mem n i hw)]
  unfold SelectedCurrentParticularPhysical.cylindricalPressure
  rw [nativeMap_commonChart n ha i hw]

/-- Ambient germ equality, suitable for ordinary Cartesian derivatives
of every order, with the common-cover lift. -/
theorem localPotentialMode_germ (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier SelectedPrimary.h n)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    SelectedCurrentParticularPhysical.localPotentialMode x l j n =ᶠ[𝓝 w] fun y ↦
      ChartScales.Q n ^ (-SelectedPrimary.h) • PhysicalCurlCovariance.realVector
        (CartesianCopySource.rotationMap
          (PhysicalGraphBounds.liftXY
            (PhysicalWaveSum.commonLift SelectedPrimary.h n (commonGap n) y))
          (SelectedCurrentParticularPhysical.nativePotential x l j n
            (PhysicalParticularWave.waveEquiv (SelectedSignedPhysicalData.cylinderAt a i
              (PhysicalWaveSum.commonLift SelectedPrimary.h n (commonGap n) y))))) := by
  filter_upwards [ResidualPolarGraph.eventually_chartDomain i n hw] with y hy
  exact localPotentialMode_eq x l j hf n ha i hy

/-- Ambient germ formula for the physical pressure mode on a valid normalized polar chart. -/
theorem localPressureMode_germ (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier SelectedPrimary.h n)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    SelectedCurrentParticularPhysical.localPressureMode x l j n =ᶠ[𝓝 w] fun y ↦
      ChartScales.Q n ^ (-2 * CoordinateAlgebra.A SelectedPrimary.h) *
        (SelectedCurrentParticularPhysical.nativePressure x l j n
          (PhysicalParticularWave.waveEquiv (SelectedSignedPhysicalData.cylinderAt a i
            (PhysicalWaveSum.commonLift SelectedPrimary.h n (commonGap n) y)))).re := by
  filter_upwards [ResidualPolarGraph.eventually_chartDomain i n hw] with y hy
  exact localPressureMode_eq x l j hf n ha i hy

end NavierStokes.CurrentPhysicalModeGerms
