/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Stage.InitialCharts

/-!
# Cartesian copy identities for the initial stage

Part of the initial stage in the proof of Proposition 9.5. On the positive index of a signed
label, the physical wave sums of the potential and pressure copy families are the rescaled cut
coefficients times the cut carrier at the polar point. Both sums vanish where the similarity
variable `physicalX` leaves the active interval.

## Main definitions

* `positiveIndex`: the positive wave index of a signed label.
* `polarPoint`: the full point of a lifted chart point in a polar chart.
* `physicalX`: the similarity variable of a space-time point.

## Main results

* `potential_periodized`, `pressure_periodized`: the periodized copy sums on the positive index.
* `potential_zero_exterior`, `pressure_zero_exterior`: both sums vanish outside the active
  interval.
* `cut_normal_lifted`: the normal of the cut coefficients is the phase normal of the lifted
  phase.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.5: the physical sums of the initial potential and pressure copies.
-/

open NavierStokes.PhysicalGraphBounds (LiftPoint)
open NavierStokes.SelectedSignedGeometry (Native)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.InitialPhysicalData

open Set Function Filter WeightedClasses HarmonicCalculus
open CorrectionInitialization SelectedPrimaryBounds
open scoped Topology ContDiff BigOperators

attribute [local instance] Classical.propDecidable

section CartesianCopies

variable {B N0 : ℕ}

/-- The wave index of a signed primary label with harmonic `1`. -/
noncomputable def positiveIndex (l : SignedLabel B N0) : PhysicalWaveSum.WaveIndex 1 :=
  SelectedSignedPhysicalData.positiveIndex (bandLabel l)

/-- The band of the positive index is the cell band of the label. -/
theorem positiveIndex_band (l : SignedLabel B N0) :
    (positiveIndex l).1.val.1 = BaseChartJets.cellBand l.2 := rfl

/-- At each point only finitely many copies of a label have nonzero amplitude, so the copy
amplitudes are summable. -/
private theorem copyAmplitude_summable (l : SignedLabel B N0) (n : ℕ) (x : Point) :
    Summable (fun k ↦ copyAmplitude l k n x) := by
  let hfin := ((copyCells l).locallyFinite n).point_finite (nativeOfFull x)
  apply summable_of_ne_finset_zero (s := hfin.toFinset)
  intro k hk
  by_contra hn
  apply hk
  exact hfin.mem_toFinset.mpr (copied_support _ _ cut_native_velocity_support l n k hn)

/-- On its own band, the cut amplitude of a label is the sum of its copy amplitudes. -/
theorem cut_amplitude_self (l : SignedLabel B N0) (x : Point) :
    (cutCoefficients l).amplitude (BaseChartJets.cellBand l.2) x =
      ∑' k, copyAmplitude l k (BaseChartJets.cellBand l.2) x := by
  let m := BaseChartJets.cellBand l.2
  have hn : Near l m := near_self l
  have hs (l : SignedLabel B N0) (y : Native)
      (hy : CurlClassBounds.complexify (SelectedPrimary.attachedRawVelocity l.1 l.2 y) ≠ 0) :
      y.2 ∈ (SelectedPrimary.clockWindow l.2).core := by
    apply SelectedPrimary.mem_core_of_attachedRawVelocity_ne_zero l.1 l.2 y
    intro hz
    exact hy (by rw [hz, map_zero])
  have hu : periodized (CoordinateAlgebra.A SelectedPrimary.h)
      (fun l : SignedLabel B N0 ↦ fun y ↦ CurlClassBounds.complexify
        (SelectedPrimary.attachedRawVelocity l.1 l.2 y)) l m (nativeOfFull x) =
      (SelectedPrimary.chartCoefficients l.1 l.2).amplitude m x := by
    rw [SelectedPrimary.chartCoefficients_amplitude_copies l.1 l.2 m (CommonWindow.index_le hn.2)]
    simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_left
      hn, ← tsum_const_smul'']
    rw [coefficientScale_eq]
    rfl
  have he := periodized_cut_eq (CoordinateAlgebra.A SelectedPrimary.h)
    (fun l : SignedLabel B N0 ↦ fun y ↦ CurlClassBounds.complexify
      (SelectedPrimary.attachedRawVelocity l.1 l.2 y)) hs l m (nativeOfFull x) x.2
  change _ = SelectedPrimary.chartCutoff l.1 l.2 m x • _ at he
  rw [hu] at he
  exact he.symm

/-- On its own band, the cut pressure coefficient of a label is the sum of its copy
pressure coefficients. -/
theorem cut_pressure_self (l : SignedLabel B N0) (x : Point) :
    (cutCoefficients l).pressure (BaseChartJets.cellBand l.2) x =
      ∑' k, copyPressureCoefficient l k (BaseChartJets.cellBand l.2) x := by
  let m := BaseChartJets.cellBand l.2
  have hn : Near l m := near_self l
  have hu : periodized (2 * CoordinateAlgebra.A SelectedPrimary.h)
      (fun l : SignedLabel B N0 ↦ SelectedPrimary.attachedRawPressure l.1 l.2)
      l m (nativeOfFull x) = (SelectedPrimary.chartCoefficients l.1 l.2).pressure m x := by
    rw [SelectedPrimary.chartCoefficients_pressure_copies l.1 l.2 m (CommonWindow.index_le hn.2)]
    simp only [periodized, PeriodizedWaveBounds.copySum, copied, ite_eq_left
      hn, ← tsum_const_smul'']
    rw [coefficientScale_eq]
    rfl
  have he := periodized_cut_eq (2 * CoordinateAlgebra.A SelectedPrimary.h)
    (fun l : SignedLabel B N0 ↦ SelectedPrimary.attachedRawPressure l.1 l.2)
    (fun l y ↦ SelectedPrimary.mem_core_of_attachedRawPressure_ne_zero l.1 l.2 y) l m
        (nativeOfFull x) x.2
  change _ = SelectedPrimary.chartCutoff l.1 l.2 m x • _ at he
  rw [hu] at he
  exact he.symm

/-- On its own band, the potential coefficient of a label is the sum of its copy potential
coefficients. -/
theorem potentialCoefficient_self (l : SignedLabel B N0) (x : Point) :
    potentialCoefficient l (BaseChartJets.cellBand l.2) x =
      ∑' k, copyPotentialCoefficient l k (BaseChartJets.cellBand l.2) x := by
  let m := BaseChartJets.cellBand l.2
  let A := SelectedSignedPhysicalData.potentialMap ((cutCoefficients l).frequency m)
    ((cutCoefficients l).normal fullStrip (directions B) m x)
  change A ((cutCoefficients l).amplitude m x) = ∑' k, A (copyAmplitude l k m x)
  rw [cut_amplitude_self, ContinuousLinearMap.map_tsum _ (copyAmplitude_summable l m x)]

/-- On its own band, a source family at the positive index and copy `k` is the value for
`(l, k)`. -/
private theorem sourceFamily_positiveIndex {E : Type} [Zero E]
    (f : (SignedLabel B N0 × Frequency) → ℕ → LocalSignedRequest.Point → E)
    (l : SignedLabel B N0) (k : Frequency) :
    sourceFamily f (positiveIndex l, k) (BaseChartJets.cellBand l.2) =
      f (l, k) (BaseChartJets.cellBand l.2) := by
  have hl : bandLabel l ∈ active (B := B) (N0 := N0) := ⟨l, rfl⟩
  apply sourceFamily_eq_some _ _ _ rfl (l, k)
  simp only [sourceChoice, positiveIndex, SelectedSignedPhysicalData.positiveIndex,
    dite_eq_left hl, selected_eq, ite_true]

/-- On its own band, the dynamics copy point is the native point with its fast coordinates
moved to copy `k`. -/
private theorem dynamics_copyPoint_self (l : SignedLabel B N0) (k : Frequency) (x : Point) :
    SelectedPrimaryDynamics.copyPoint l.1 l.2 (BaseChartJets.cellBand l.2) k x =
      ((nativeOfFull x).1, (geometry (bandLabel l)).coordinates k (nativeOfFull x).2) := by
  change (SelectedPrimary.nativeSlow l.2
    (SelectedPrimary.toAbsolute (BaseChartJets.cellBand l.2) x.1),
    (SelectedPrimary.geometry l.1 l.2).coordinates k
      (SelectedPrimary.toAbsolute (BaseChartJets.cellBand l.2) x.1).2) = _
  rw [SelectedPrimary.chart_nativePoint l.1 l.2 _ (CommonWindow.index_le (near_self l).2)]
  exact copyPoint_self l k (nativeOfFull x)

/-- The full point of a lifted chart point in polar chart `j`. -/
noncomputable def polarPoint (a : ℝ) (j : PolarCharts.Index) (x : LiftPoint) : Point :=
  PhysicalResidualTZ.swapCylinder (SelectedSignedPhysicalData.cylinderAt a j x)

/-- Inside the chart domain, the slow part of the polar point is the cylindrical map. -/
theorem polarPoint_fst {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) {x : LiftPoint}
    (hx : PhysicalGraphBounds.liftXY x ∈ PolarCharts.chartDomain a j) :
    (polarPoint a j x).1 = PhysicalClassBounds.cylindricalMap x :=
  congrArg PhysicalResidualTZ.swapSlow (SelectedSignedPhysicalData.cylinderAt_fst ha j hx)

/-- In the core of the clock window, the cut phase at a polar point is the phase of the
selected carrier in chart `j`. -/
private theorem phase_polar (l : SignedLabel B N0) (k : Frequency)
    (a : ℝ) (j : PolarCharts.Index) (x : LiftPoint)
    (hc : (geometry (bandLabel l)).coordinates k x.2 ∈ (SelectedPrimary.clockWindow l.2).core) :
    (cutCoefficients l).phase (BaseChartJets.cellBand l.2) (polarPoint a j x) =
      ((selectedCarrier l k).withChart j).phase a SelectedPrimary.h (BaseChartJets.cellBand l.2)
        SelectedPrimary.slots.radius (PhysicalWaveSum.upLift (gap (bandLabel l)) x) := by
  have hk : (SelectedPrimaryDynamics.copyPoint l.1 l.2 (BaseChartJets.cellBand l.2) k
      (polarPoint a j x)).2 ∈ (SelectedPrimary.clockWindow l.2).core := by
    rw [dynamics_copyPoint_self]
    exact hc
  have he :=
    (SelectedPrimaryDynamics.phase_germ l.1 l.2 (BaseChartJets.cellBand l.2) k hk).eq_of_nhds
  rw [div_self (PartitionedCovariance.carrierFrequency_ne_zero _ _), one_mul,
    SelectedPrimaryDynamics.slotPoint, dynamics_copyPoint_self] at he
  rw [show ((selectedCarrier l k).withChart j).phase a SelectedPrimary.h
    (BaseChartJets.cellBand l.2)
      SelectedPrimary.slots.radius (PhysicalWaveSum.upLift (gap (bandLabel l)) x) =
      SelectedPrimaryDynamics.nativePhase l.1 l.2
        (SelectedSignedGeometry.slotCoordinates (geometry (bandLabel l)) k
          (SelectedSignedPhysicalData.cylinderAt a j x)) from
    SelectedSignedPhysicalData.carrier_phase_eq_native SelectedPrimary.slots (spatialLabel l)
      (gap (bandLabel l)) k _ _ _ _ _ a j x]
  exact he

end CartesianCopies

section PhysicalCopyIdentities

variable {B N0 : ℕ}

/-- The potential family amplitude at the positive index: the rescaled rotated copy potential
coefficient. -/
private theorem potential_amplitude_active (l : SignedLabel B N0) (k : Frequency) (i : Fin 3)
    (x : LiftPoint) (ht : 0 < x.1.1) :
    (potentialFamily B N0 i).amplitude k (positiveIndex l) x =
      ChartScales.Q (BaseChartJets.cellBand l.2) ^ (-SelectedPrimary.h) •
        (CartesianCopySource.rotationMap (PhysicalGraphBounds.liftXY x)
          (copyPotentialCoefficient l k (BaseChartJets.cellBand l.2)
            (PhysicalClassBounds.cylindricalMap x, 0))) i := by
  simp only [potentialFamily, ite_eq_left ht, CartesianCopySource.rotatedSource,
    positiveIndex_band, nativePotentialSource, sourceFamily_positiveIndex]

/-- The pressure family amplitude at the positive index: the rescaled copy pressure
coefficient. -/
private theorem pressure_amplitude_active (l : SignedLabel B N0) (k : Frequency)
    (x : LiftPoint) (ht : 0 < x.1.1) :
    (pressureFamily B N0).amplitude k (positiveIndex l) x =
      ChartScales.Q (BaseChartJets.cellBand l.2) ^ (-(2 * CoordinateAlgebra.A SelectedPrimary.h)) •
        copyPressureCoefficient l k (BaseChartJets.cellBand l.2)
          (PhysicalClassBounds.cylindricalMap x, 0) := by
  simp only [pressureFamily, ite_eq_left ht, positiveIndex_band, nativePressureSource,
    sourceFamily_positiveIndex]

/-- A term of the potential copy sum is a common wave in the chart chosen at the point. -/
theorem potential_term (l : SignedLabel B N0) (k : Frequency) (i : Fin 3)
    (w : ProblemStatement.SpaceTime) :
    (potentialFamily B N0 i).term innerRadius SelectedPrimary.h
      SelectedPrimary.slots.radius (positiveIndex l) k w =
      PhysicalWaveSum.commonWave innerRadius SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) SelectedPrimary.slots.radius
        ((selectedCarrier l k).withChart
          (PhysicalWaveSum.chooseChart innerRadius
            (PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w)))
        ((potentialFamily B N0 i).amplitude k (positiveIndex l)) 1 w := by
  change PhysicalWaveSum.globalWave innerRadius SelectedPrimary.h (BaseChartJets.cellBand l.2)
    (gap (bandLabel l)) SelectedPrimary.slots.radius (carrier (bandLabel l) k) _ 1 w = _
  rw [carrier_bandLabel]
  rfl

/-- A term of the pressure copy sum is a common wave in the chart chosen at the point. -/
theorem pressure_term (l : SignedLabel B N0) (k : Frequency) (w : ProblemStatement.SpaceTime) :
    (pressureFamily B N0).term innerRadius SelectedPrimary.h
      SelectedPrimary.slots.radius (positiveIndex l) k w =
      PhysicalWaveSum.commonWave innerRadius SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) SelectedPrimary.slots.radius
        ((selectedCarrier l k).withChart
          (PhysicalWaveSum.chooseChart innerRadius
            (PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w)))
        ((pressureFamily B N0).amplitude k (positiveIndex l)) 1 w := by
  change PhysicalWaveSum.globalWave innerRadius SelectedPrimary.h (BaseChartJets.cellBand l.2)
    (gap (bandLabel l)) SelectedPrimary.slots.radius (carrier (bandLabel l) k) _ 1 w = _
  rw [carrier_bandLabel]
  rfl

/-- A common wave in chart `j` whose amplitude vanishes unless the fast coordinates lie in the
core of the clock window is the amplitude times the cut carrier at the polar point. -/
private theorem commonWave_polar (l : SignedLabel B N0) (k : Frequency) (j : PolarCharts.Index)
    (w : ProblemStatement.SpaceTime) (amp : LiftPoint → ℂ)
    (hamp : amp
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w) ≠ 0 →
      nativeOfFull
        (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
          (gap (bandLabel l)) w, 0) ∈ (copyCells l).carrier (BaseChartJets.cellBand l.2) k) :
    PhysicalWaveSum.commonWave innerRadius SelectedPrimary.h (BaseChartJets.cellBand l.2)
      (gap (bandLabel l)) SelectedPrimary.slots.radius ((selectedCarrier l k).withChart j) amp 1 w =
      amp (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w) *
      HarmonicCalculus.carrier ((cutCoefficients l).frequency (BaseChartJets.cellBand l.2))
        ((cutCoefficients l).phase (BaseChartJets.cellBand l.2))
        (polarPoint innerRadius j
          (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
            (gap (bandLabel l)) w)) := by
  rw [PhysicalWaveSum.commonWave]
  simp only [Int.cast_one, mul_one]
  by_cases hz : amp
    (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
      (gap (bandLabel l)) w) = 0
  · rw [hz, zero_mul, zero_mul]
  · have hp := phase_polar l k innerRadius j _ (hamp hz)
    rw [show PhysicalWaveSum.upLift (gap (bandLabel l))
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w) =
      PhysicalGraphBounds.physicalLift SelectedPrimary.h (BaseChartJets.cellBand l.2) w from
      PhysicalWaveSum.upLift_downLift _ _] at hp
    rw [← hp]
    rfl

/-- The potential common wave in chart `j`: rescaled rotated copy coefficient times the cut
carrier at the polar point. -/
theorem potential_commonWave (l : SignedLabel B N0) (k : Frequency) (i : Fin 3)
    (j : PolarCharts.Index) (w : ProblemStatement.SpaceTime)
      (hw : w ∈ PhysicalWaveSum.preterminal) :
    PhysicalWaveSum.commonWave innerRadius SelectedPrimary.h (BaseChartJets.cellBand l.2)
      (gap (bandLabel l)) SelectedPrimary.slots.radius ((selectedCarrier l k).withChart j)
      ((potentialFamily B N0 i).amplitude k (positiveIndex l)) 1 w =
      (ChartScales.Q (BaseChartJets.cellBand l.2) ^ (-SelectedPrimary.h) •
        (CartesianCopySource.rotationMap (PhysicalGraphBounds.liftXY
          (PhysicalWaveSum.commonLift SelectedPrimary.h
            (BaseChartJets.cellBand l.2) (gap (bandLabel l)) w))
          (copyPotentialCoefficient l k (BaseChartJets.cellBand l.2)
            (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
              (gap (bandLabel l)) w, 0))) i) *
      HarmonicCalculus.carrier ((cutCoefficients l).frequency (BaseChartJets.cellBand l.2))
        ((cutCoefficients l).phase (BaseChartJets.cellBand l.2))
        (polarPoint innerRadius j
          (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
            (gap (bandLabel l)) w)) := by
  have ha := potential_amplitude_active l k i
    (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2) (gap (bandLabel l))
      w) (PhysicalMeanJetBounds.graph_time_pos
    SelectedPrimary.h (BaseChartJets.cellBand l.2) (gap (bandLabel l)) hw)
  rw [commonWave_polar l k j w _ fun hz ↦ ?_, ha]
  · rfl
  by_contra hc
  rw [ha] at hz
  exact hz (by
    simp only [show PhysicalClassBounds.cylindricalMap
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w) =
      (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w) from rfl,
    (copyPotential_zero_germ l k _ hc).eq_of_nhds, map_zero, Pi.zero_apply, smul_zero])

/-- The pressure common wave in chart `j`: rescaled copy coefficient times the cut carrier at
the polar point. -/
theorem pressure_commonWave (l : SignedLabel B N0) (k : Frequency)
    (j : PolarCharts.Index) (w : ProblemStatement.SpaceTime)
      (hw : w ∈ PhysicalWaveSum.preterminal) :
    PhysicalWaveSum.commonWave innerRadius SelectedPrimary.h (BaseChartJets.cellBand l.2)
      (gap (bandLabel l)) SelectedPrimary.slots.radius ((selectedCarrier l k).withChart j)
      ((pressureFamily B N0).amplitude k (positiveIndex l)) 1 w =
      (ChartScales.Q (BaseChartJets.cellBand l.2) ^ (-(2 * CoordinateAlgebra.A SelectedPrimary.h)) •
        copyPressureCoefficient l k (BaseChartJets.cellBand l.2)
          (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
            (gap (bandLabel l)) w, 0)) *
      HarmonicCalculus.carrier ((cutCoefficients l).frequency (BaseChartJets.cellBand l.2))
        ((cutCoefficients l).phase (BaseChartJets.cellBand l.2))
        (polarPoint innerRadius j
          (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
            (gap (bandLabel l)) w)) := by
  have ha := pressure_amplitude_active l k
    (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2) (gap (bandLabel l))
      w) (PhysicalMeanJetBounds.graph_time_pos
    SelectedPrimary.h (BaseChartJets.cellBand l.2) (gap (bandLabel l)) hw)
  rw [commonWave_polar l k j w _ fun hz ↦ ?_, ha]
  · rfl
  by_contra hc
  rw [ha] at hz
  exact hz (by
    simp only [show PhysicalClassBounds.cylindricalMap
      (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w) =
      (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
        (gap (bandLabel l)) w) from rfl,
    (copyPressure_zero_germ l k _ hc).eq_of_nhds, smul_zero])

/-- Summing the rotated copy potential coefficients gives the rotated potential coefficient. -/
theorem potential_rotated_sum (l : SignedLabel B N0) (x : Point)
    (Y : Plane) (i : Fin 3) :
    (∑' k, (CartesianCopySource.rotationMap Y
      (copyPotentialCoefficient l k (BaseChartJets.cellBand l.2) x)) i) =
      (CartesianCopySource.rotationMap Y
        (potentialCoefficient l (BaseChartJets.cellBand l.2) x)) i := by
  let A := SelectedSignedPhysicalData.potentialMap
    ((cutCoefficients l).frequency (BaseChartJets.cellBand l.2))
    ((cutCoefficients l).normal fullStrip (directions B) (BaseChartJets.cellBand l.2) x)
  have hs : Summable (fun k ↦ copyPotentialCoefficient l k (BaseChartJets.cellBand l.2) x) :=
    A.summable (copyAmplitude_summable l _ x)
  let R : ComplexVector →L[ℝ] ℂ := (ContinuousLinearMap.proj i).comp
    (CartesianCopySource.rotationMap Y)
  rw [potentialCoefficient_self]
  exact (R.map_tsum hs).symm

/-- The periodized potential at the positive index is the rescaled rotated potential
coefficient times the cut carrier. -/
theorem potential_periodized (l : SignedLabel B N0) (i : Fin 3)
    (w : ProblemStatement.SpaceTime) (hw : w ∈ PhysicalWaveSum.preterminal) :
    (potentialFamily B N0 i).periodized innerRadius SelectedPrimary.h
      SelectedPrimary.slots.radius (positiveIndex l) w =
      (ChartScales.Q (BaseChartJets.cellBand l.2) ^ (-SelectedPrimary.h) •
        (CartesianCopySource.rotationMap
          (PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w)
          (potentialCoefficient l (BaseChartJets.cellBand l.2)
            (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
              (gap (bandLabel l)) w, 0))) i) *
      HarmonicCalculus.carrier ((cutCoefficients l).frequency (BaseChartJets.cellBand l.2))
        ((cutCoefficients l).phase (BaseChartJets.cellBand l.2))
        (polarPoint innerRadius
          (PhysicalWaveSum.chooseChart innerRadius
            (PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w))
          (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
            (gap (bandLabel l)) w)) := by
  unfold PhysicalCopyBounds.CopyFamily.periodized
  simp_rw [potential_term, potential_commonWave l _ i _ w hw, PhysicalClassBounds.liftXY_commonLift]
  rw [tsum_mul_right, tsum_const_smul'', potential_rotated_sum]

/-- The periodized pressure at the positive index is the rescaled cut pressure coefficient
times the cut carrier. -/
theorem pressure_periodized (l : SignedLabel B N0)
    (w : ProblemStatement.SpaceTime) (hw : w ∈ PhysicalWaveSum.preterminal) :
    (pressureFamily B N0).periodized innerRadius SelectedPrimary.h
      SelectedPrimary.slots.radius (positiveIndex l) w =
      (ChartScales.Q (BaseChartJets.cellBand l.2) ^ (-(2 * CoordinateAlgebra.A SelectedPrimary.h)) •
        (cutCoefficients l).pressure (BaseChartJets.cellBand l.2)
          (PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2)
            (gap (bandLabel l)) w, 0)) *
      HarmonicCalculus.carrier ((cutCoefficients l).frequency (BaseChartJets.cellBand l.2))
        ((cutCoefficients l).phase (BaseChartJets.cellBand l.2))
        (polarPoint innerRadius
          (PhysicalWaveSum.chooseChart innerRadius
            (PhysicalGraphBounds.scaledRadial (BaseChartJets.cellBand l.2) w))
          (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2)
            (gap (bandLabel l)) w)) := by
  unfold PhysicalCopyBounds.CopyFamily.periodized
  simp_rw [pressure_term, pressure_commonWave l _ _ w hw]
  rw [tsum_mul_right, tsum_const_smul'', ← cut_pressure_self]

end PhysicalCopyIdentities

section ExactExteriorSupport

variable {B N0 : ℕ}

/-- The physical similarity variable `X` of a space-time point. -/
noncomputable def physicalX (w : ProblemStatement.SpaceTime) : ℝ :=
  PhysicalWaveSum.physicalPosition w 0 ^ 2 / (2 * PhysicalWaveSum.physicalQ SelectedPrimary.h w)

/-- Where a cut velocity or pressure coefficient is nonzero, the physical `X` lies in the
open active interval of the nominal cone. -/
theorem cut_pair_physicalX (l : SignedLabel B N0) (L : PhysicalWaveSum.BandLabel)
    (k : Frequency) (w : ProblemStatement.SpaceTime) (hw : w ∈ PhysicalWaveSum.preterminal)
    (hne : cutNativeVelocity l (nativeAt L k
        (PhysicalWaveSum.commonLift SelectedPrimary.h L.val.1 (gap L) w)) ≠ 0 ∨
      cutNativePressure l (nativeAt L k
        (PhysicalWaveSum.commonLift SelectedPrimary.h L.val.1 (gap L) w)) ≠ 0) :
    physicalX w ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
      (NominalConeAssembly.activeRight SelectedPrimary.nominal) := by
  let x := PhysicalWaveSum.commonLift SelectedPrimary.h L.val.1 (gap L) w
  have ht : 0 < x.1.1 := PhysicalMeanJetBounds.graph_time_pos SelectedPrimary.h L.val.1 (gap L) hw
  have hd := cut_pair_support l (nativeAt L k x) hne
  have hx := cut_pair_domain l L k x ht hne
  have hX := SelectedPrimaryCovariance.physicalPosition_normalized L.val.1 hx
  change SelectedPrimary.physicalPosition L.val.1
    (PhysicalMeanJetBounds.graph SelectedPrimary.h L.val.1 (gap L) w) 0 ^ 2 /
      (2 * SelectedPrimary.physicalScale L.val.1
        (PhysicalMeanJetBounds.graph SelectedPrimary.h L.val.1 (gap L) w)) = _ at hX
  rw [physicalPosition_graph, physicalScale_graph _ _ hw] at hX
  have hr := PrimaryTargetBounds.profileRadius_sq (F := SelectedPrimary.outgoing)
    (p := slowInput x) ht
  change WaveEdgeExtension.nativeRadius SelectedPrimary.h (nativeAt L k x) ^ 2 / 2 = _ at hr
  have he : physicalX w = WaveEdgeExtension.nativeRadius SelectedPrimary.h
    (nativeAt L k x) ^ 2 / 2 :=
    hX.trans hr.symm
  have ha := PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal
  have hb := PrimaryTargetBounds.rightRadius_pos SelectedPrimary.nominal
  have hrad := ha.trans hd.1.1
  have hla : (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal) ^ 2 =
      2 * NominalConeAssembly.activeLeft SelectedPrimary.nominal :=
    Real.sq_sqrt
      (mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal).le)
  have hlb : (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ^ 2 =
      2 * NominalConeAssembly.activeRight SelectedPrimary.nominal :=
    Real.sq_sqrt
      (mul_nonneg (by norm_num) (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
  have hlo := mul_pos (sub_pos.mpr hd.1.1) (add_pos hrad ha)
  have hhi := mul_pos (sub_pos.mpr hd.1.2) (add_pos hb hrad)
  rw [he]
  constructor <;> nlinarith

/-- A copy sum vanishes where all its amplitudes vanish. -/
private theorem copy_sum_zero_of_amplitudes_zero {N : ℕ} {K : Type}
    (f : PhysicalCopyBounds.CopyFamily N K) (a h r : ℝ) (w : ProblemStatement.SpaceTime)
    (hz : ∀ I k, f.amplitude k I (PhysicalWaveSum.commonLift h I.1.val.1 (f.gap I.1) w) = 0) :
    f.sum a h r w = 0 := by
  have ht : ∀ I k, f.term a h r I k w = 0 := fun I k ↦ PhysicalWaveSum.globalWave_eq_zero (hz I k)
  simp only [PhysicalCopyBounds.CopyFamily.sum, PhysicalCopyBounds.CopyFamily.periodized,
    ht, tsum_zero, finsum_zero]

/-- Outside the active interval the initial potential vanishes. -/
theorem potential_zero_exterior (B N0 : ℕ) {w : ProblemStatement.SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (hX : physicalX w ∉ Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
      (NominalConeAssembly.activeRight SelectedPrimary.nominal)) : potential B N0 w = 0 := by
  have hz (i : Fin 3) := copy_sum_zero_of_amplitudes_zero (potentialFamily B N0 i)
    innerRadius SelectedPrimary.h SelectedPrimary.slots.radius w
    fun I k ↦ by
      by_contra hn
      obtain ⟨l, _, _, _, hraw⟩ := potential_amplitude_data i k I _ hn
      have hx := cut_pair_physicalX l I.1 k w hw (Or.inl hraw)
      exact hX ⟨hx.1.le, hx.2.le⟩
  simp only [potential, PhysicalCopyBounds.vectorSum, hz, map_zero, Finset.sum_const_zero]

/-- Outside the active interval the initial pressure vanishes. -/
theorem pressure_zero_exterior (B N0 : ℕ) {w : ProblemStatement.SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (hX : physicalX w ∉ Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
      (NominalConeAssembly.activeRight SelectedPrimary.nominal)) : pressure B N0 w = 0 := by
  have hz := copy_sum_zero_of_amplitudes_zero (pressureFamily B N0)
    innerRadius SelectedPrimary.h SelectedPrimary.slots.radius w
    fun I k ↦ by
      by_contra hn
      obtain ⟨l, _, _, _, hraw⟩ := pressure_amplitude_data k I _ hn
      have hx := cut_pair_physicalX l I.1 k w hw (Or.inr hraw)
      exact hX ⟨hx.1.le, hx.2.le⟩
  exact congrArg Complex.re hz

end ExactExteriorSupport

/-- The cutoff does not change the phase normal. -/
private theorem normal_withCutoff {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (a : LinearWaveBounds.WaveCoefficients D) (χ : ℕ → D → ℝ)
    (s : StripData D) (d : LinearWaveBounds.GraphDirections D) (n : ℕ) :
    (a.withCutoff χ).normal s d n = a.normal s d n := rfl

/-- The normal of the cut coefficients is the phase normal of the lifted phase on the common
graph. -/
theorem cut_normal_lifted {B N0 : ℕ} (l : SignedLabel B N0) (n : ℕ) (x : Point) :
    (cutCoefficients l).normal fullStrip (directions B) n (PhysicalResidualTZ.swapCylinder x) =
      phaseNormal PhysicalResidualBridge.ScaledGraph.radius
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
          (CommonWindow.index SelectedPrimary.h n)).radial
        PhysicalResidualBridge.ScaledGraph.angular
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
          (CommonWindow.index SelectedPrimary.h n)).axial
        (SelectedPrimaryCoherence.liftedPhase l.1 l.2 n) x := by
  change ((SelectedPrimary.chartCoefficients l.1 l.2).withCutoff
    (SelectedPrimary.chartCutoff l.1 l.2)).normal fullStrip (directions B) n _ = _
  rw [normal_withCutoff]
  exact SelectedPrimaryCoherence.chart_normal_lifted region l.1 l.2 n x

end NavierStokes.InitialPhysicalData
