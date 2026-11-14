/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Native.PeriodizedRealization
import NavierStokes.Iteration.Context.PreparedChartGeometry
import NavierStokes.Actual.Stage.Bounds
import NavierStokes.Iteration.Mixed.AxisPreservation
import NavierStokes.Waves.Native.Copies.CartesianCopySource

/-!
# Physical data of the native signed copies

The primitive signed quotient is unchanged. Its compact auxiliary cutoff is repartitioned
exactly, and the physical carrier uses the midpoint of each lattice-translated slot, so the
physical clock recovers the native clock. A signed family stores a primary,
view and state only for active labels, and every omitted label contributes zero. The physical
potential and pressure copy families have one positive harmonic, amplitudes
`Q ^ (-h)` and `Q ^ (-2A)` times the masked native coefficients rotated to Cartesian components,
and support in the clock cores. Under the reference geometry the raw coefficients are angularly
invariant, and the periodized copies equal the reference mode of the periodized primary. The
last sections give the native sources, the localized cells and carrier bounds, and the Cartesian
germs used by the signed pulses of Lemma 7.4 and the amplitudes of Proposition 7.6.

## Main definitions

* `geometry`, `center`, `layout`: the slot geometry, carrier center and native layout of a slot.
* `SignedFamily`: primaries, views and states stored for the active labels only.
* `potentialFamily`, `pressureFamily`: the physical potential and pressure copy families.
* `ReferenceGeometry`: the primitive reference identities of a signed family.
* `NativeProfiles`: the profile functions on their prepared native regions.

## Main results

* `carrier_phase_eq_native`: the physical carrier phase is the phase of Lemma 7.1 at the native
  slot coordinates.
* `potential_periodized_of_chart`, `pressure_periodized_of_chart`: on a polar chart the periodized
  potential and pressure copies are the reference modes, scaled by `Q ^ (-h)` and `Q ^ (-2A)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.7: the physical potentials and pressures, the chart ones times `Q^{1/2−A}` and `Q^{−2A}`;
  (7.35): the physical sums `Q^{−A} ηβ Lβ(Q^{2A} σ)`.
-/

open NavierStokes.PhysicalGraphBounds (LiftPoint)
open NavierStokes.PhysicalResidualBridge (Cylinder)
open NavierStokes.TorusInverse (Frequency)
open NavierStokes.CartesianCopySource (Native)

noncomputable section

namespace NavierStokes.SelectedSignedPhysicalData

open Set Function Filter ProblemStatement HarmonicCalculus LinearWaveBounds WeightedClasses
open scoped Topology ContDiff BigOperators InnerProductSpace

attribute [local instance] Classical.propDecidable

section Geometry

variable {D h : ℝ}
  (sys : PartitionedCovariance.SlotSystem D h SelectedSignedGeometry.radialVector
    SelectedSignedGeometry.temporalVector)

/-- The slot geometry of a slot label at cover gap `gap` in the torus frame. -/
noncomputable def geometry (label : SlotColoring.Label) (gap : ℕ) : CommonCoverSolve.Geometry :=
  SelectedSignedGeometry.slotGeometry sys SelectedSignedGeometry.vectors_det label gap

/-- The carrier center: the midpoint of the physical slot plus the lattice translation of the
copy. -/
noncomputable def center (label : SlotColoring.Label) (k : Frequency) : Plane :=
  PartitionedCovariance.slotCenter h label + TorusAverages.latticePoint k

/-- The carrier center is the native center shifted by `radius` along the temporal vector. -/
private theorem center_eq_anchor (label : SlotColoring.Label) (gap : ℕ) (k : Frequency) :
    center (h := h) label k = PhysicalCopyBounds.nativeCenter (geometry sys label gap) k +
      sys.radius • SelectedSignedGeometry.temporalVector := by
  change _ =
    (PartitionedCovariance.slotCenter h label - sys.radius • SelectedSignedGeometry.temporalVector +
    TorusAverages.latticePoint k) + sys.radius • SelectedSignedGeometry.temporalVector
  unfold center
  abel

/-- The eta coordinate of the slot basis is the time coefficient times the second coordinate. -/
private theorem eta_basis (label : SlotColoring.Label) (gap : ℕ) (z : Plane) :
    PhysicalGraphBounds.etaCoordinate ((geometry sys label gap).basis z) =
      ChartScales.timeCoefficient h label.1 * z.2 := by
  rw [geometry, SelectedSignedGeometry.slotGeometry_basis, map_add, map_smul, map_smul]
  change z.1 * PhysicalGraphBounds.etaCoordinate PhysicalGraphBounds.radialDirection +
    (ChartScales.timeCoefficient h label.1 * z.2) *
      PhysicalGraphBounds.etaCoordinate PhysicalGraphBounds.timeDirection = _
  rw [PhysicalGraphBounds.etaCoordinate_radial, PhysicalGraphBounds.etaCoordinate_time]
  ring

/-- The eta coordinate of a point relative to the center is the scaled native clock minus the
radius. -/
private theorem eta_offset (label : SlotColoring.Label) (gap : ℕ) (k : Frequency) (Y : Plane) :
    PhysicalGraphBounds.etaCoordinate
        (CommonCoverSolve.coverPower gap Y - center (h := h) label k) =
      ChartScales.timeCoefficient h label.1 * ((geometry sys label gap).coordinates k Y).2 -
        sys.radius := by
  rw [center_eq_anchor sys label gap k, ← sub_sub, map_sub, map_smul]
  have he := PhysicalCopyBounds.native_offset (geometry sys label gap) k Y
  change CommonCoverSolve.coverPower gap Y - _ = _ at he
  rw [he, eta_basis]
  change _ - sys.radius * PhysicalGraphBounds.etaCoordinate PhysicalGraphBounds.timeDirection = _
  rw [PhysicalGraphBounds.etaCoordinate_time, mul_one]

/-- The physical `+ radius` convention recovers the native clock exactly. Using the lower endpoint
as carrier center would count this shift twice. -/
private theorem clock_eq_native (label : SlotColoring.Label) (gap : ℕ) (k : Frequency) (Y : Plane) :
    (PhysicalGraphBounds.etaCoordinate
        (CommonCoverSolve.coverPower gap Y - center (h := h) label k) + sys.radius) /
      ChartScales.timeCoefficient h label.1 = ((geometry sys label gap).coordinates k Y).2 := by
  rw [eta_offset]
  field_simp [(ChartScales.timeCoefficient_pos h label.1).ne'] ; ring

/-- On the clock core the eta offset from the center is at most the radius. -/
theorem width_on_core (label : SlotColoring.Label) (gap : ℕ) (k : Frequency) (Y : Plane)
    (hy : (geometry sys label gap).coordinates k Y ∈
      (SelectedSignedGeometry.clockWindow sys label.1).core) :
    |PhysicalGraphBounds.etaCoordinate
        (CommonCoverSolve.coverPower gap Y - center (h := h) label k)| ≤ sys.radius := by
  rw [eta_offset sys]
  have hci := ChartScales.timeCoefficient_pos h label.1
  have hv : 0 ≤ ((geometry sys label gap).coordinates k Y).2 ∧
      ((geometry sys label gap).coordinates k Y).2 ≤ ChartScales.slotLength sys.radius h label.1 :=
    hy.2
  have hb := (le_div_iff₀' hci).mp hv.2
  exact abs_le.mpr ⟨by linarith [mul_nonneg hci.le hv.1], by linarith⟩

/-- The compact native mask: radial cutoff times the outer cutoff of `v / L`. -/
noncomputable def nativeMask (label : SlotColoring.Label) (z : Plane) : ℝ :=
  PartitionedCovariance.cutoff sys.radius z.1 *
    PrimaryCopyBounds.pulseCutoff (z.2 / ChartScales.slotLength sys.radius h label.1)

/-- The native mask is supported in the clock core. -/
theorem nativeMask_support (label : SlotColoring.Label) :
    support (nativeMask sys label) ⊆ (SelectedSignedGeometry.clockWindow sys label.1).core := by
  intro z hz
  have hn := mul_ne_zero_iff.mp hz
  have hu : z.1 ∈ Ioo (-sys.radius) sys.radius := by
    rw [← PartitionedCovariance.cutoff_support sys.radius_pos]
    exact hn.1
  have hv := PrimaryCopyBounds.pulseCutoff_support
    (subset_tsupport PrimaryCopyBounds.pulseCutoff hn.2)
  have hL : 0 < ChartScales.slotLength sys.radius h label.1 :=
    div_pos (mul_pos (by norm_num) sys.radius_pos) (ChartScales.timeCoefficient_pos _ _)
  have hv0 : 0 ≤ z.2 := by
    have he := (le_div_iff₀ hL).mp (show 0 ≤ z.2 / _ by linarith [hv.1])
    simpa only [zero_mul] using he
  have hv1 : z.2 ≤ ChartScales.slotLength sys.radius h label.1 :=
    (div_le_one hL).mp (by linarith [hv.2])
  exact ⟨⟨hu.1.le, hu.2.le⟩, hv0, hv1⟩

/-- The compact native layout used to periodize the signed reference. Its geometry is the selected
slot geometry. -/
noncomputable def layout (hh : 0 ≤ h) (label : SlotColoring.Label) (hl : 4 ≤ label.1)
    (gap : ℕ) : SelectedPeriodizedSignedRealization.Layout where
  geometry _ := geometry sys label gap
  window _ := SelectedSignedGeometry.clockWindow sys label.1
  length _ := ChartScales.slotLength sys.radius h label.1
  cutoff _ := nativeMask sys label
  cutoff_support _ := nativeMask_support sys label
  injective _ :=
    SelectedSignedGeometry.clockWindow_injective sys SelectedSignedGeometry.vectors_det hh hl gap

/-- The native carrier, keeping the lattice midpoint of the copy. -/
noncomputable def carrier (label : SlotColoring.Label) (k : Frequency)
    (p pz x0 : ℝ) (F G : PhaseCalculus.Slow → ℝ) : PhysicalWaveSum.CarrierData where
  chart := 0
  center := center (h := h) label k
  angular := p
  axial := pz
  radial := x0
  F := F
  G := G

/-- The cylinder point of a lift point in polar chart `chart`. Polar coordinates are only a chart
for the Cartesian lift, and the free torus coordinate is unchanged. -/
noncomputable def cylinderAt (a : ℝ) (chart : PolarCharts.Index) (x : LiftPoint) : Cylinder :=
  (((PolarCharts.chart a chart (PhysicalGraphBounds.liftXY x)).1,
    (PhysicalGraphBounds.liftZT x, x.2)),
      (PolarCharts.chart a chart (PhysicalGraphBounds.liftXY x)).2)

/-- The physical slot map of a lifted point is the native slot coordinates of its cylinder point. -/
private theorem slotMap_eq_native (label : SlotColoring.Label) (gap : ℕ) (k : Frequency)
    (a : ℝ) (chart : PolarCharts.Index) (x : LiftPoint) :
    PhysicalGraphBounds.slotMap (PolarCharts.chart a chart)
      (ChartScales.timeCoefficient h label.1) (center (h := h) label k) sys.radius
      (PhysicalWaveSum.upLift gap x) =
        SelectedSignedGeometry.slotCoordinates (geometry sys label gap) k
            (cylinderAt a chart x) := by
  rw [PhysicalGraphBounds.slotMap_formula]
  change (((PolarCharts.chart a chart (PhysicalGraphBounds.liftXY x)).1,
    PhysicalGraphBounds.liftZT x),
    ((PolarCharts.chart a chart (PhysicalGraphBounds.liftXY x)).2,
      (PhysicalGraphBounds.etaCoordinate (CommonCoverSolve.coverPower gap x.2 - center label k) +
        sys.radius) /
        ChartScales.timeCoefficient h label.1)) = _
  rw [clock_eq_native]
  rfl

/-- The physical carrier phase is the phase of Lemma 7.1 at the native slot coordinates. -/
theorem carrier_phase_eq_native (label : SlotColoring.Label) (gap : ℕ) (k : Frequency)
    (p pz x0 : ℝ) (F G : PhaseCalculus.Slow → ℝ)
    (a : ℝ) (chart : PolarCharts.Index) (x : LiftPoint) :
    ((carrier (h := h) label k p pz x0 F G).withChart chart).phase a h label.1 sys.radius
        (PhysicalWaveSum.upLift gap x) =
      PhaseCalculus.phase (ChartScales.epsilon h label.1) p pz x0 F G
        (SelectedSignedGeometry.slotCoordinates (geometry sys label gap) k
            (cylinderAt a chart x)) := by
  change PhaseCalculus.phase (ChartScales.epsilon h label.1) p pz x0 F G
    (PhysicalGraphBounds.slotMap (PolarCharts.chart a chart)
      (ChartScales.timeCoefficient h label.1) (center label k) sys.radius
        (PhysicalWaveSum.upLift gap x)) = _
  rw [slotMap_eq_native]

end Geometry

section Copies

variable {D h : ℝ}
  (sys : PartitionedCovariance.SlotSystem D h SelectedSignedGeometry.radialVector
    SelectedSignedGeometry.temporalVector)
  (hh : 0 ≤ h) (label : SlotColoring.Label) (hl : 4 ≤ label.1) (gap : ℕ)
  {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow} (B : PhysicalSignedWave.PrimaryData U)
  {reference : ℕ} (V : B.Views reference)

/-- The periodized signed coefficients of a label and sign at copy `k`. -/
noncomputable def dynamicCoefficients (request : ℕ → Cylinder → Vec2) (j : Fin 2) (k : Frequency) :
    WaveCoefficients Cylinder :=
  SelectedPeriodizedSignedRealization.coefficientsWith B (layout sys hh label hl gap) V request j
    (SelectedPeriodizedSignedRealization.sharedMask B V)
    (SelectedPeriodizedSignedRealization.nativeUnit B (layout sys hh label hl gap) V j k)

/-- The periodized copy data. The raw mask carries only the slow cutoff, and the transverse mask and
Gaussian together form the compact native cutoff. -/
noncomputable def dynamicCopyData (request : ℕ → Cylinder → Vec2) (j : Fin 2) :
    PeriodizedWaveBounds.CopyData Cylinder Frequency where
  background :=
    (SelectedPeriodizedSignedRealization.periodizedPrimary B (layout sys hh label hl gap)).viewBase
    V.background V.frequency (fun n ↦ V.map n) reference
  amplitude n k := (dynamicCoefficients sys hh label hl gap B V request j k).amplitude n
  pressure n k := (dynamicCoefficients sys hh label hl gap B V request j k).pressure n
  cutoff n k x := PartitionedCovariance.cutoff sys.radius
    ((geometry sys label gap).coordinates k (V.map n x).1.2.2).1 *
      (layout sys hh label hl gap).nativeGaussian reference k (V.map n x).1.2.2
  source := fun _ _ ↦ 0

end Copies

/-! ## Physical copies of the same signed reference data -/

/-- An active label, keeping the slot label and its band bound without choosing data for omitted
labels. -/
structure NativeLabel (active : Set PhysicalWaveSum.BandLabel) where
  /-- The underlying slot label. -/
  val : SlotColoring.Label
  /-- The underlying slot label has band index at least four. -/
  property : 4 ≤ val.1
  /-- The underlying band label belongs to the specified active set. -/
  mem : (⟨val, property⟩ : PhysicalWaveSum.BandLabel) ∈ active

/-- A native label coerces to its band label. -/
instance {active : Set PhysicalWaveSum.BandLabel} :
    CoeOut (NativeLabel active) PhysicalWaveSum.BandLabel := ⟨fun L ↦ ⟨L.val, L.property⟩⟩

/-- A primary, view and state stored for active labels only. Omitted labels contribute zero. -/
structure SignedFamily (U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow) where
  /-- The active band labels. -/
  active : Set PhysicalWaveSum.BandLabel
  /-- The primary data of each active label. -/
  primary : NativeLabel active → PhysicalSignedWave.PrimaryData U
  /-- The views of the primary data at the band of each active label. -/
  view : (L : NativeLabel active) → (primary L).Views L.val.1
  /-- The state data of the chosen view. -/
  state : (L : NativeLabel active) → (view L).StateData
  /-- The column of the pulse used by each active label. -/
  column : NativeLabel active → Fin 2

/-- The positive harmonic of a band label. -/
noncomputable def positiveIndex (L : PhysicalWaveSum.BandLabel) : PhysicalWaveSum.WaveIndex 1 :=
  (L, ⟨1, by decide⟩)

/-- The cylinder point of a lift point at angle zero. -/
noncomputable def cylinderZero (x : LiftPoint) : Cylinder :=
  ((PolarCharts.radius (PhysicalGraphBounds.liftXY x), (PhysicalGraphBounds.liftZT x, x.2)), 0)

/-- Rotation of cylindrical components into Cartesian components by the Cartesian coordinates. No
choice of angular branch appears. -/
noncomputable def rotateCoefficient (Y : Plane) (v : ComplexVector) : ComplexVector :=
  ![(Y.1 / PolarCharts.radius Y : ℝ) • v 0 - (Y.2 / PolarCharts.radius Y : ℝ) • v 1,
    (Y.2 / PolarCharts.radius Y : ℝ) • v 0 + (Y.1 / PolarCharts.radius Y : ℝ) • v 1,
    v 2]

/-- Rotation of zero is zero. -/
theorem rotateCoefficient_zero (Y : Plane) : rotateCoefficient Y 0 = 0 := by
  ext i
  fin_cases i <;> simp [rotateCoefficient]

/-- The rotation as a continuous linear map. -/
noncomputable def rotationMap (Y : Plane) : ComplexVector →L[ℝ] ComplexVector :=
  ContinuousLinearMap.pi ![
    (Y.1 / PolarCharts.radius Y) • ContinuousLinearMap.proj 0 -
      (Y.2 / PolarCharts.radius Y) • ContinuousLinearMap.proj 1,
    (Y.2 / PolarCharts.radius Y) • ContinuousLinearMap.proj 0 +
      (Y.1 / PolarCharts.radius Y) • ContinuousLinearMap.proj 1,
    ContinuousLinearMap.proj 2]

/-- `rotationMap` is `rotateCoefficient`. -/
private theorem rotationMap_apply (Y : Plane) (v : ComplexVector) : rotationMap Y v =
    rotateCoefficient Y v := by
  ext i
  fin_cases i <;> simp [rotationMap, rotateCoefficient]

/-- Rotation commutes with scalar multiples. -/
theorem rotateCoefficient_real_smul (Y : Plane) (c : ℝ) (v : ComplexVector) :
    rotateCoefficient Y (c • v) = c • rotateCoefficient Y v := by
  simpa only [rotationMap_apply] using (rotationMap Y).map_smul c v

/-- Rotation of a vector mode is the rotated amplitude times the carrier. -/
theorem rotateCoefficient_vectorMode (Y : Plane) (K : ℝ) (Phi : Cylinder → ℝ)
    (v : Cylinder → ComplexVector) (x : Cylinder) (i : Fin 3) :
    rotateCoefficient Y (HarmonicCalculus.vectorMode K Phi v x) i =
      rotateCoefficient Y (v x) i * HarmonicCalculus.carrier K Phi x := by
  fin_cases i <;> simp [rotateCoefficient, HarmonicCalculus.vectorMode, HarmonicCalculus.mode,
    Complex.real_smul] <;> ring

/-- The chart radius on a chart domain is the polar radius. -/
theorem chart_radius {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) {Y : Plane}
    (hY : Y ∈ PolarCharts.chartDomain a j) :
    (PolarCharts.chart a j Y).1 = PolarCharts.radius Y := by
  rw [PolarCharts.chart_eq_localChart ha j hY, PolarCharts.localChart_apply]

/-- The polar radius is positive on a chart domain. -/
theorem chart_radius_pos {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) {Y : Plane}
    (hY : Y ∈ PolarCharts.chartDomain a j) : 0 < PolarCharts.radius Y := by
  have hp : 0 < (PolarCharts.rotate j Y).1 := lt_trans (by positivity : (0 : ℝ) < a / 4) hY
  simpa only [PolarCharts.radius_rotate] using PolarCharts.radius_pos_of_fst_pos hp

/-- The real part of the rotated coefficient is the cylindrical frame applied to
`realVector v`. -/
theorem rotateCoefficient_chart_re {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) {Y : Plane}
    (hY : Y ∈ PolarCharts.chartDomain a j) (v : ComplexVector) (i : Fin 3) :
    (rotateCoefficient Y v i).re =
      CylindricalResidual.frame (PolarCharts.chart a j Y).2
        (PhysicalCurlCovariance.realVector v) i := by
  have hc := congrArg Prod.fst (PolarCharts.polar_chart ha j hY)
  have hs := congrArg Prod.snd (PolarCharts.polar_chart ha j hY)
  simp only [PolarCharts.polar, chart_radius ha j hY] at hc hs
  have hr := (chart_radius_pos ha j hY).ne'
  have hcos : Y.1 / PolarCharts.radius Y = Real.cos (PolarCharts.chart a j Y).2 := by grind
  have hsin : Y.2 / PolarCharts.radius Y = Real.sin (PolarCharts.chart a j Y).2 := by grind
  fin_cases i <;> simp [rotateCoefficient, hcos, hsin, CylindricalResidual.frame_apply,
    PhysicalCurlCovariance.realVector, AxisymmetricResidual.pack, coordinateVector,
    -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- On a chart domain the slow part of `cylinderAt` is that of `cylinderZero`. -/
theorem cylinderAt_fst {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) {x : LiftPoint}
    (hx : PhysicalGraphBounds.liftXY x ∈ PolarCharts.chartDomain a j) :
    (cylinderAt a j x).1 = (cylinderZero x).1 := by
  simp only [cylinderAt, cylinderZero, chart_radius ha j hx]

/-- `radiusPower d Y = radius Y ^ d`. -/
theorem radiusPower_eq_radius (d : ℝ) (Y : Plane) :
    PhysicalGraphBounds.radiusPower d Y = PolarCharts.radius Y ^ d := by
  unfold PhysicalGraphBounds.radiusPower PolarCharts.radius
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ Y.1 ^ 2 + Y.2 ^ 2)]
  congr 1
  ring

/-- The scaled radial point of a cylindrical point in polar form. -/
theorem scaledRadial_forward (n : ℕ) (z : SpaceTime) :
    PhysicalGraphBounds.scaledRadial n (z.1, CylindricalResidual.chart z.2) =
      PolarCharts.polar (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.2 0, z.2 1) := by
  ext <;> simp [PhysicalGraphBounds.scaledRadial, PhysicalGraphBounds.radialProjection_apply,
    CylindricalResidual.chart, PolarCharts.polar, AxisymmetricResidual.pack, coordinateVector] <;>
      ring

/-- The physical Cartesian lift and the common cylindrical graph have identical coordinates. No fast
variable is discarded. -/
theorem cylinderAt_physical_forward (h : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (j : PolarCharts.Index) (z : SpaceTime) (hr : 0 < z.2 0)
    (hangle : z.2 1 - PolarCharts.offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hchart : PhysicalGraphBounds.scaledRadial n (z.1, CylindricalResidual.chart z.2) ∈
      PolarCharts.chartDomain a j) :
    cylinderAt a j (PhysicalGraphBounds.physicalLift h n (z.1, CylindricalResidual.chart z.2)) =
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (ChartScales.nativeIndex h n)).map z := by
  have hQ := ChartScales.Q_pos n
  have hR : 0 < ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.2 0 :=
    mul_pos (Real.rpow_pos_of_pos hQ _) hr
  have hp : PolarCharts.chart a j
      (PhysicalGraphBounds.scaledRadial n (z.1, CylindricalResidual.chart z.2)) =
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.2 0, z.2 1) := by
    rw [scaledRadial_forward] at hchart ⊢
    exact PolarCharts.chart_polar ha j hR hangle hchart
  have hax : ChartScales.Q n ^ (-(1 / 2 : ℝ)) * ChartScales.Q n ^ h =
      ChartScales.Q n ^ (-CoordinateAlgebra.D h) := by
    rw [← Real.rpow_add hQ, CoordinateAlgebra.D]
    ring_nf
  have ht : ChartScales.Q n ^ (-CoordinateAlgebra.A h) *
      ChartScales.Q n ^ (-(1 / 2 : ℝ)) * ChartScales.Q n ^ h = ChartScales.Q n ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hQ, ← Real.rpow_add hQ, CoordinateAlgebra.A]
    ring_nf
  have hf : ChartScales.Q n ^ (-CoordinateAlgebra.A h) *
      ChartScales.Q n ^ (-(1 / 2 : ℝ)) *
        (ChartScales.Tg ^ ChartScales.nativeIndex h n * ChartScales.Q n ^ (1 + h)) =
        ChartScales.Tg ^ ChartScales.nativeIndex h n := by
    rw [mul_comm (ChartScales.Tg ^ _), ← mul_assoc, ← Real.rpow_add hQ, ← Real.rpow_add hQ,
      CoordinateAlgebra.A]
    ring_nf
    rw [Real.rpow_zero, one_mul]
  have hn := PhysicalGraphBounds.nativeGraph_normalized h n (z.1, CylindricalResidual.chart z.2)
  rw [PhysicalGraphBounds.radialProfile, radiusPower_eq_radius, scaledRadial_forward,
    PolarCharts.radius_polar, abs_of_pos hR] at hn
  have hc :
      cylinderAt a j (PhysicalGraphBounds.physicalLift h n (z.1, CylindricalResidual.chart z.2)) =
      ((ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.2 0,
        ((ChartScales.Q n ^ (-CoordinateAlgebra.D h) * z.2 2,
          ChartScales.Q n ^ (-1 : ℝ) * (1 - z.1)),
          PhysicalGraphBounds.nativeGraph h n (z.1, CylindricalResidual.chart z.2))), z.2 1) := by
    unfold cylinderAt
    rw [PhysicalGraphBounds.liftXY_physicalLift, hp]
    ext <;> simp [PhysicalGraphBounds.liftZT, PhysicalGraphBounds.physicalLift,
      PhysicalGraphBounds.physicalChart, PhysicalGraphBounds.chartLinear_apply,
      CylindricalResidual.chart, AxisymmetricResidual.pack, coordinateVector]
    ring
  rw [hc, hn]
  simp only [PhysicalResidualBridge.ScaledGraph.map, PhysicalResidualBridge.commonGraph,
    hax, ht, hf, ChartScales.radialCoefficient, smul_smul]

section PhysicalFamilies

variable {D h : ℝ}
  (sys : PartitionedCovariance.SlotSystem D h SelectedSignedGeometry.radialVector
    SelectedSignedGeometry.temporalVector)
  (hh : 0 ≤ h) {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow} (f : SignedFamily U)

/-- The wave mask: radial cutoff times the Gaussian profile of `v / L`. -/
noncomputable def waveMask (label : SlotColoring.Label) (z : Plane) : ℝ :=
  PartitionedCovariance.cutoff sys.radius z.1 *
    GaussianTailFlat.profile (z.2 / ChartScales.slotLength sys.radius h label.1)

/-- The wave mask is the compact native mask times the Gaussian profile. -/
theorem waveMask_eq_compact (label : SlotColoring.Label) (z : Plane) :
    waveMask sys label z = nativeMask sys label z *
      GaussianTailFlat.profile (z.2 / ChartScales.slotLength sys.radius h label.1) := by
  unfold waveMask nativeMask
  calc
    _ = PartitionedCovariance.cutoff sys.radius z.1 *
        (GaussianTailFlat.profile (z.2 / ChartScales.slotLength sys.radius h label.1) *
          PrimaryCopyBounds.pulseCutoff (z.2 / ChartScales.slotLength sys.radius h label.1)) := by
      rw [PrimaryCopyBounds.profile_mul_pulseCutoff]
    _ = _ := by ring

/-- The wave mask is supported in the clock core. -/
private theorem waveMask_support (label : SlotColoring.Label) :
    support (waveMask sys label) ⊆ (SelectedSignedGeometry.clockWindow sys label.1).core := by
  intro z hz
  apply nativeMask_support sys label
  intro hn
  exact hz (by rw [waveMask_eq_compact, hn, zero_mul])

/-- The carrier of an active label at copy `k`, with the phase data of its pulse. -/
noncomputable def selectedCarrier (L : NativeLabel f.active) (k : Frequency) :
    PhysicalWaveSum.CarrierData :=
  carrier (h := h) L.val k
    (((f.primary L).pulse (f.column L)).phase.p L.val.1)
    (((f.primary L).pulse (f.column L)).phase.pz L.val.1)
    (((f.primary L).pulse (f.column L)).phase.x0 L.val.1)
    (((f.primary L).pulse (f.column L)).phase.F L.val.1)
    (((f.primary L).pulse (f.column L)).phase.G L.val.1)

/-- The carrier extended to all band labels, with zero phase data off the active set. -/
noncomputable def extendedCarrier (L : PhysicalWaveSum.BandLabel) (k : Frequency) :
    PhysicalWaveSum.CarrierData :=
  if hL : L ∈ f.active then
    selectedCarrier (h := h) f ⟨L.val, L.property, hL⟩ k
  else carrier (h := h) L.val k 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0)

/-- On active labels the extended carrier is the selected carrier. -/
private theorem extendedCarrier_active (L : NativeLabel f.active) (k : Frequency) :
    extendedCarrier (h := h) f L k = selectedCarrier (h := h) f L k := by
  simp only [extendedCarrier, dite_eq_left L.mem]

/-- The center of the extended carrier is the copy center. -/
theorem extendedCarrier_center (L : PhysicalWaveSum.BandLabel) (k : Frequency) :
    (extendedCarrier (h := h) f L k).center = center (h := h) L.val k := by
  unfold extendedCarrier
  split_ifs <;> rfl

/-- The raw signed amplitude: reference scalar times the complexified native unit. -/
noncomputable def rawSignedAmplitude (L : NativeLabel f.active) (k : Frequency) (x : Cylinder) :
    ComplexVector :=
  SelectedPeriodizedSignedRealization.referenceScalar (f.primary L) (f.state L).referenceRequest
    (f.column L) L.val.1 x • CurlClassBounds.complexify
      (SelectedPeriodizedSignedRealization.referenceNativeUnit (f.primary L)
        (layout sys hh L.val L.property 0) (f.column L) L.val.1 k x)

/-- The raw potential: inverse carrier times the normal coefficient of the raw amplitude. -/
noncomputable def rawPotential (L : NativeLabel f.active) (k : Frequency) (x : Cylinder) :
    ComplexVector :=
  CurlClassBounds.inverseCarrier ((f.primary L).base.frequency L.val.1) •
    CurlClassBounds.normalCoefficient
      ((f.primary L).base.normal (f.primary L).strip (f.primary L).directions L.val.1 x)
      (rawSignedAmplitude sys hh f L k x)

/-- The raw pressure: reference scalar times the homogeneous pressure. -/
noncomputable def rawPressure (L : NativeLabel f.active) (k : Frequency) (x : Cylinder) : ℂ :=
  SelectedPeriodizedSignedRealization.referenceScalar (f.primary L) (f.state L).referenceRequest
    (f.column L) L.val.1 x •
      SelectedPeriodizedSignedRealization.homogeneousPressure ((f.primary L).base.frequency L.val.1)
        ((f.primary L).base.normal (f.primary L).strip (f.primary L).directions L.val.1 x)
        ((f.primary L).normalMotion L.val.1 x) ((f.primary L).action L.val.1 x)
        (SelectedPeriodizedSignedRealization.referenceNativeUnit (f.primary L)
          (layout sys hh L.val L.property 0) (f.column L) L.val.1 k x)

/-- The potential copy family, component `i`. One positive harmonic suffices because the physical
field takes the real part, and each native copy keeps its own center and phase. -/
noncomputable def potentialFamily (i : Fin 3) : PhysicalCopyBounds.CopyFamily 1 Frequency where
  gap _ := 0
  carrier k L := extendedCarrier (h := h) f L k
  amplitude k I x := if hL : I.1 ∈ f.active then
    if I.2.val = 1 then
    ((ChartScales.Q I.1.val.1 ^ (-h) : ℝ) : ℂ) *
      (waveMask sys I.1.val ((geometry sys I.1.val 0).coordinates k x.2) : ℂ) *
      rotateCoefficient (PhysicalGraphBounds.liftXY x)
        (rawPotential sys hh f ⟨I.1.val, I.1.property, hL⟩ k (cylinderZero x)) i
    else 0
  else 0

/-- The pressure copy family, with amplitude `Q ^ (-2A)` times the masked raw pressure. -/
noncomputable def pressureFamily : PhysicalCopyBounds.CopyFamily 1 Frequency where
  gap _ := 0
  carrier k L := extendedCarrier (h := h) f L k
  amplitude k I x := if hL : I.1 ∈ f.active then
    if I.2.val = 1 then
    ((ChartScales.Q I.1.val.1 ^ (-(2 * CoordinateAlgebra.A h)) : ℝ) : ℂ) *
      (waveMask sys I.1.val ((geometry sys I.1.val 0).coordinates k x.2) : ℂ) *
      rawPressure sys hh f ⟨I.1.val, I.1.property, hL⟩ k (cylinderZero x)
    else 0
  else 0

/-- A nonzero potential amplitude lies in the clock core of its copy. -/
theorem potential_amplitude_mem (i : Fin 3) (k : Frequency)
    (I : PhysicalWaveSum.WaveIndex 1) (x : LiftPoint)
    (hx : (potentialFamily sys hh f i).amplitude k I x ≠ 0) :
    (geometry sys I.1.val 0).coordinates k x.2 ∈
        (SelectedSignedGeometry.clockWindow sys I.1.val.1).core := by
  by_cases hL : I.1 ∈ f.active
  · apply waveMask_support sys I.1.val
    intro hz
    apply hx
    simp only [potentialFamily, dite_eq_left hL, hz, Complex.ofReal_zero, mul_zero, zero_mul,
      ite_self]
  · exact False.elim (hx (by simp [potentialFamily, hL]))

/-- A nonzero pressure amplitude lies in the clock core of its copy. -/
theorem pressure_amplitude_mem (k : Frequency) (I : PhysicalWaveSum.WaveIndex 1) (x : LiftPoint)
    (hx : (pressureFamily sys hh f).amplitude k I x ≠ 0) :
    (geometry sys I.1.val 0).coordinates k x.2 ∈
        (SelectedSignedGeometry.clockWindow sys I.1.val.1).core := by
  by_cases hL : I.1 ∈ f.active
  · apply waveMask_support sys I.1.val
    intro hz
    apply hx
    simp only [pressureFamily, dite_eq_left hL, hz, Complex.ofReal_zero, mul_zero, zero_mul,
      ite_self]
  · exact False.elim (hx (by simp [pressureFamily, hL]))

/-- Native support cells of the potential family. -/
noncomputable def potentialCells (i : Fin 3) :
    PhysicalCopyBounds.SupportCells (potentialFamily sys hh f i) :=
  PhysicalCopyBounds.nativeSupportCells
    (fun L ↦ geometry sys L.val 0) (fun L ↦ (SelectedSignedGeometry.clockWindow sys L.val.1).core)
    (fun L ↦ (SelectedSignedGeometry.clockWindow sys L.val.1).core_compact)
    (fun L ↦
      (SelectedSignedGeometry.clockWindow_injective sys SelectedSignedGeometry.vectors_det hh
        L.property 0).mono
      (Set.image_mono (SelectedSignedGeometry.clockWindow sys L.val.1).core_subset_outer))
    (potential_amplitude_mem sys hh f i)

/-- Native support cells of the pressure family. -/
noncomputable def pressureCells : PhysicalCopyBounds.SupportCells (pressureFamily sys hh f) :=
  PhysicalCopyBounds.nativeSupportCells
    (fun L ↦ geometry sys L.val 0) (fun L ↦ (SelectedSignedGeometry.clockWindow sys L.val.1).core)
    (fun L ↦ (SelectedSignedGeometry.clockWindow sys L.val.1).core_compact)
    (fun L ↦
      (SelectedSignedGeometry.clockWindow_injective sys SelectedSignedGeometry.vectors_det hh
        L.property 0).mono
      (Set.image_mono (SelectedSignedGeometry.clockWindow sys L.val.1).core_subset_outer))
    (pressure_amplitude_mem sys hh f)

/-- Finite native support lets any continuous linear map pass through the copy sum. -/
private theorem waveMask_summable_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : PhysicalWaveSum.BandLabel) (Y : Plane) (v : Frequency → E) :
    Summable (fun k ↦ waveMask sys L.val ((geometry sys L.val 0).coordinates k Y) • v k) := by
  obtain ⟨J, hJ⟩ := (geometry sys L.val 0).finite_copy_cutoffs
    (HasCompactSupport.of_support_subset_isCompact
      (SelectedSignedGeometry.clockWindow sys L.val.1).core_compact (nativeMask_support sys L.val))
        ‖Y‖
  apply summable_of_ne_finset_zero (s := J)
  intro k hk
  have hz : nativeMask sys L.val ((geometry sys L.val 0).coordinates k Y) = 0 := hJ Y le_rfl k hk
  rw [waveMask_eq_compact, hz, zero_mul, zero_smul]

/-- The periodized raw signed amplitude is the masked sum of the raw amplitudes. -/
private theorem signed_raw_eq_sum (L : NativeLabel f.active) (x : Cylinder) :
    (SelectedPeriodizedSignedRealization.periodizedPrimary (f.primary L)
      (layout sys hh L.val L.property 0)).raw (f.state L).referenceRequest (f.column L) L.val.1 x =
      ∑' k, waveMask sys L.val ((geometry sys L.val 0).coordinates k x.1.2.2) •
        rawSignedAmplitude sys hh f L k x := by
  rw [SelectedPeriodizedSignedRealization.reference_raw_eq_sum]
  apply tsum_congr
  intro k
  rw [waveMask_eq_compact, mul_smul]
  rfl

/-- The potential map: inverse carrier times the normal coefficient. -/
noncomputable def potentialMap (K : ℝ) (N : ℝ^3) : ComplexVector →L[ℝ] ComplexVector :=
  CurlClassBounds.inverseCarrier K •
    ((‖N‖ ^ 2)⁻¹ • CurlClassBounds.complexCrossLinear (CurlClassBounds.complexify N))

/-- Value of the potential map. -/
theorem potentialMap_apply (K : ℝ) (N : ℝ^3) (v : ComplexVector) :
    potentialMap K N v = CurlClassBounds.inverseCarrier K • CurlClassBounds.normalCoefficient N v :=
      rfl

/-- The periodized raw pressure is the masked sum of the raw pressures. -/
private theorem signed_pressure_eq_sum (L : NativeLabel f.active) (x : Cylinder) :
    (SelectedPeriodizedSignedRealization.periodizedPrimary (f.primary L)
      (layout sys hh L.val L.property 0)).rawPressure (f.state L).referenceRequest (f.column L)
        L.val.1 x =
      ∑' k, waveMask sys L.val ((geometry sys L.val 0).coordinates k x.1.2.2) •
        rawPressure sys hh f L k x := by
  let l := layout sys hh L.val L.property 0
  let B := f.primary L
  have hs : SignedWaveUpdate.signedScalar
      (SelectedPeriodizedSignedRealization.periodizedPrimary B l).strip
      (SelectedPeriodizedSignedRealization.periodizedPrimary B l).matrix
      (SelectedPeriodizedSignedRealization.periodizedPrimary B l).target
      (f.state L).referenceRequest
      (SelectedPeriodizedSignedRealization.periodizedPrimary B l).mask (f.column L) L.val.1 x =
      l.mask L.val.1 x.1.2.2 * SelectedPeriodizedSignedRealization.referenceScalar B
        (f.state L).referenceRequest (f.column L) L.val.1 x :=
    SelectedPeriodizedSignedRealization.signedScalar_mul_mask _ _ _ _ _ _ _ _ _
  change l.gaussian L.val.1 x.1.2.2 •
    ((SelectedPeriodizedSignedRealization.periodizedPrimary B l).coefficients
      (f.state L).referenceRequest (f.column L)).pressure L.val.1 x = _
  rw [PhysicalSignedWave.PrimaryData.coefficients,
    SelectedPeriodizedSignedRealization.coefficients_pressure_at, hs, mul_smul]
  rw [← l.gaussian_mask_sum]
  apply tsum_congr
  intro k
  by_cases hk : l.nativeMask L.val.1 k x.1.2.2 = 0
  · have hk' : nativeMask sys L.val ((geometry sys L.val 0).coordinates k x.1.2.2) = 0 := hk
    simp only [hk, zero_smul, smul_zero, waveMask_eq_compact, hk', zero_mul]
  · rw [SelectedPeriodizedSignedRealization.referenceUnit_eq_native B l _ _ _ _ hk]
    rw [waveMask_eq_compact, mul_smul, smul_comm]
    rfl

/-- Primitive reference identities. The selected phase is the periodic clock phase, and all
geometric and angular statements concern the uncorrected inputs, never the output potential or
velocity. -/
structure ReferenceGeometry where
  /-- The primary reference frequency equals the canonical carrier frequency. -/
  frequency : ∀ L, (f.primary L).base.frequency L.val.1 = (ChartScales.carrier h L.val.1 : ℝ)
  /-- The primary reference phase is the selected periodic phase of its slot and pulse. -/
  phase : ∀ L, (f.primary L).base.phase L.val.1 =
    SelectedSignedGeometry.periodicPhase sys L.val 0 (ChartScales.epsilon h L.val.1)
      (((f.primary L).pulse (f.column L)).phase.p L.val.1)
      (((f.primary L).pulse (f.column L)).phase.pz L.val.1)
      (((f.primary L).pulse (f.column L)).phase.x0 L.val.1)
      (((f.primary L).pulse (f.column L)).phase.F L.val.1)
      (((f.primary L).pulse (f.column L)).phase.G L.val.1)
  /-- The angular data of each primary at its reference request. -/
  angular : ∀ L, (f.primary L).Angular (f.state L).referenceRequest L.val.1
  /-- Each primary reference frame agrees with its common physical graph frame. -/
  chart : ∀ L, PhysicalSignedWave.ChartGeometry (f.primary L).base (f.primary L).strip
    (f.primary L).directions L.val.1 h (ChartScales.Q L.val.1) (ChartScales.nativeIndex h L.val.1)

variable (G : ReferenceGeometry sys f)

include G hh

/-- The raw potential is angularly invariant. -/
private theorem rawPotential_invariant (L : NativeLabel f.active) (k : Frequency) :
    CopyAngularInvariance.Invariant ((0, 1) : Cylinder) (rawPotential sys hh f L k) := by
  intro x t
  have hm : (f.primary L).matrix L.val.1 (x + t • (0, 1)) = (f.primary L).matrix L.val.1 x := by
    simp only [PhysicalSignedWave.PrimaryData.matrix, SignedWaveUpdate.phaseMatrix,
      PrimaryPulseBounds.chartCovariance, (G.angular L).coordinate x t]
  simp only [rawPotential, rawSignedAmplitude, SelectedPeriodizedSignedRealization.referenceScalar,
    SignedWaveUpdate.signedScalar, hm, (G.angular L).target x t, (G.angular L).request x t,
    (G.angular L).mask x t, SelectedPeriodizedSignedRealization.referenceNativeUnit,
    (G.angular L).coordinate x t, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero,
    (G.chart L).normal_invariant (G.angular L).phase x t]

/-- The raw pressure is angularly invariant. -/
private theorem rawPressure_invariant (L : NativeLabel f.active) (k : Frequency) :
    CopyAngularInvariance.Invariant ((0, 1) : Cylinder) (rawPressure sys hh f L k) := by
  intro x t
  have hm : (f.primary L).matrix L.val.1 (x + t • (0, 1)) = (f.primary L).matrix L.val.1 x := by
    simp only [PhysicalSignedWave.PrimaryData.matrix, SignedWaveUpdate.phaseMatrix,
      PrimaryPulseBounds.chartCovariance, (G.angular L).coordinate x t]
  simp only [rawPressure, SelectedPeriodizedSignedRealization.referenceScalar,
    SignedWaveUpdate.signedScalar, hm, (G.angular L).target x t, (G.angular L).request x t,
    (G.angular L).mask x t, SelectedPeriodizedSignedRealization.referenceNativeUnit,
    (G.angular L).coordinate x t, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero,
    (G.chart L).normal_invariant (G.angular L).phase x t,
    (G.angular L).normalMotion x t, (G.angular L).action x t]

omit sys hh f G in
/-- On a chart domain an angularly invariant function takes the same value at `cylinderAt` and at
`cylinderZero`. -/
private theorem invariant_cylinderAt {E : Type} {F : Cylinder → E}
    (hF : CopyAngularInvariance.Invariant ((0, 1) : Cylinder) F) {a : ℝ} (ha : 0 < a)
    (j : PolarCharts.Index) {x : LiftPoint}
    (hx : PhysicalGraphBounds.liftXY x ∈ PolarCharts.chartDomain a j) :
    F (cylinderAt a j x) = F (cylinderZero x) := by
  have he : ((cylinderZero x).1, (0 : ℝ)) + (cylinderAt a j x).2 • ((0, 1) : Cylinder) =
      cylinderAt a j x := by
    ext <;> simp [cylinderAt_fst ha j hx]
  rw [← he, hF]
  rfl

/-- On the clock core the primary phase at the cylinder point is the selected carrier phase. -/
private theorem phase_eq_native (L : NativeLabel f.active) (k : Frequency)
    (a : ℝ) (chart : PolarCharts.Index) (x : LiftPoint)
    (hx : (geometry sys L.val 0).coordinates k x.2 ∈
      (SelectedSignedGeometry.clockWindow sys L.val.1).core) :
    (f.primary L).base.phase L.val.1 (cylinderAt a chart x) =
      ((selectedCarrier (h := h) f L k).withChart chart).phase a h L.val.1 sys.radius x := by
  rw [G.phase L]
  have he := (SelectedSignedGeometry.periodicPhase_germ sys hh L.property 0
    (ChartScales.epsilon h L.val.1)
    (((f.primary L).pulse (f.column L)).phase.p L.val.1)
    (((f.primary L).pulse (f.column L)).phase.pz L.val.1)
    (((f.primary L).pulse (f.column L)).phase.x0 L.val.1)
    (((f.primary L).pulse (f.column L)).phase.F L.val.1)
    (((f.primary L).pulse (f.column L)).phase.G L.val.1) k (x := cylinderAt a chart x)
      hx).eq_of_nhds
  exact he.trans (carrier_phase_eq_native sys L.val 0 k
    (((f.primary L).pulse (f.column L)).phase.p L.val.1)
    (((f.primary L).pulse (f.column L)).phase.pz L.val.1)
    (((f.primary L).pulse (f.column L)).phase.x0 L.val.1)
    (((f.primary L).pulse (f.column L)).phase.F L.val.1)
    (((f.primary L).pulse (f.column L)).phase.G L.val.1) a chart x).symm

omit sys hh f G in
/-- The common lift at gap zero is the physical lift. -/
theorem commonLift_zero (h : ℝ) (n : ℕ) (w : SpaceTime) :
    PhysicalWaveSum.commonLift h n 0 w = PhysicalGraphBounds.physicalLift h n w := by rfl

omit G in
/-- The reference potential coefficient of the periodized primary. -/
noncomputable def referencePotentialCoefficient (L : NativeLabel f.active) (x : Cylinder) :
    ComplexVector :=
  CurlClassBounds.inverseCarrier ((f.primary L).base.frequency L.val.1) •
    CurlClassBounds.normalCoefficient
      ((f.primary L).base.normal (f.primary L).strip (f.primary L).directions L.val.1 x)
      ((SelectedPeriodizedSignedRealization.periodizedPrimary (f.primary L)
        (layout sys hh L.val L.property 0)).raw (f.state L).referenceRequest (f.column L) L.val.1 x)

omit G in
/-- The rotated raw potentials sum to the rotated reference potential coefficient. -/
private theorem rotatedPotential_sum (L : NativeLabel f.active) (x : Cylinder) (Y : Plane)
    (i : Fin 3) :
    (∑' k, waveMask sys L.val ((geometry sys L.val 0).coordinates k x.1.2.2) •
      rotateCoefficient Y (rawPotential sys hh f L k x) i) =
        rotateCoefficient Y (referencePotentialCoefficient sys hh f L x) i := by
  let A : ComplexVector →L[ℝ] ℂ := (ContinuousLinearMap.proj i).comp ((rotationMap Y).comp
    (potentialMap ((f.primary L).base.frequency L.val.1)
      ((f.primary L).base.normal (f.primary L).strip (f.primary L).directions L.val.1 x)))
  have he := A.map_tsum
    (waveMask_summable_smul sys L x.1.2.2 (fun k ↦ rawSignedAmplitude sys hh f L k x))
  rw [← signed_raw_eq_sum] at he
  simp only [map_smul, A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    rotationMap_apply] at he
  exact he.symm

omit hh in
/-- The carrier times the angular frequency of a selected carrier is the prepared angular mode. -/
theorem angular_integer (L : NativeLabel f.active) (k : Frequency) :
    (ChartScales.carrier h L.val.1 : ℝ) * (selectedCarrier (h := h) f L k).angular =
      ((G.angular L).mode : ℝ) := by
  have he := (G.angular L).phase (0 : Cylinder) 1
  rw [G.phase L] at he
  simp only [SelectedSignedGeometry.periodicPhase, PhaseCalculus.phase, Prod.fst_zero,
    Prod.snd_zero, one_smul, zero_add, mul_zero, mul_one, add_zero] at he
  have hp : ((f.primary L).pulse (f.column L)).phase.p L.val.1 =
      (G.angular L).mode / (f.primary L).base.frequency L.val.1 := by linarith
  change (ChartScales.carrier h L.val.1 : ℝ) *
    ((f.primary L).pulse (f.column L)).phase.p L.val.1 = _
  rw [hp, G.frequency L]
  field_simp [PartitionedCovariance.carrierFrequency_ne_zero h L.val.1]

/-- On a chart the periodized wave of a copy family with the selected carriers and amplitude
`Q ^ e` times the masked native coefficient `g k` is `Q ^ e` times the masked copy sum of `g` times
the reference carrier. Equality of the copy phase with the common periodic phase is used only where
the mask is nonzero. -/
private theorem periodized_of_chart (L : NativeLabel f.active)
    (F : PhysicalCopyBounds.CopyFamily 1 Frequency)
    (hgap : F.gap = fun _ ↦ 0) (hcar : F.carrier = fun k L ↦ extendedCarrier (h := h) f L k)
    (e : ℝ) (g : Frequency → LiftPoint → ℂ)
    (hamp : ∀ k x, F.amplitude k (positiveIndex L) x = ((ChartScales.Q L.val.1 ^ e : ℝ) : ℂ) *
      (waveMask sys L.val ((geometry sys L.val 0).coordinates k x.2) : ℂ) * g k x)
    {a b : ℝ} (ha : 0 < a) (w : SpaceTime)
    (hw : PhysicalGraphBounds.scaledRadial L.val.1 w ∈ PhysicalGraphBounds.annulus a b)
    (j : PolarCharts.Index)
    (hj : PhysicalGraphBounds.scaledRadial L.val.1 w ∈ PolarCharts.chartDomain a j) :
    F.periodized a h sys.radius (positiveIndex L) w =
      (ChartScales.Q L.val.1 ^ e : ℝ) •
        (∑' k, waveMask sys L.val ((geometry sys L.val 0).coordinates k
          (PhysicalGraphBounds.physicalLift h L.val.1 w).2) •
            g k (PhysicalGraphBounds.physicalLift h L.val.1 w)) *
        HarmonicCalculus.carrier ((f.primary L).base.frequency L.val.1)
          ((f.primary L).base.phase L.val.1)
          (cylinderAt a j (PhysicalGraphBounds.physicalLift h L.val.1 w)) := by
  obtain ⟨gap, car, amp⟩ := F
  subst hgap hcar
  dsimp only at hamp
  rw [← tsum_const_smul'', ← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  change PhysicalWaveSum.commonWave a h L.val.1 0 sys.radius
    ((extendedCarrier (h := h) f L k).withChart
      (PhysicalWaveSum.chooseChart a (PhysicalGraphBounds.scaledRadial L.val.1 w)))
    (amp k (positiveIndex L)) 1 w = _
  rw [extendedCarrier_active,
    PhysicalWaveSum.commonWave_charts_agree ha h L.val.1 0 sys.radius _ _ 1 w (G.angular L).mode
      (angular_integer sys f G L k) _ j (PhysicalWaveSum.chooseChart_valid ha hw) hj]
  simp only [PhysicalWaveSum.commonWave, commonLift_zero, hamp, Int.cast_one, mul_one]
  by_cases hz : waveMask sys L.val ((geometry sys L.val 0).coordinates k
      (PhysicalGraphBounds.physicalLift h L.val.1 w).2) = 0
  · simp [hz]
  · rw [← phase_eq_native sys hh f G L k a j _ (waveMask_support sys L.val hz), G.frequency L]
    simp only [PhysicalGraphBounds.character, HarmonicCalculus.carrier,
      HarmonicCalculus.phaseFactor, PhysicalGraphBounds.phaseFactor, Complex.real_smul]
    ring

/-- On a chart the periodized pressure at the positive harmonic is `Q ^ (-2A)` times the reference
pressure mode. -/
theorem pressure_periodized_of_chart (L : NativeLabel f.active) {a b : ℝ} (ha : 0 < a)
    (w : SpaceTime)
    (hw : PhysicalGraphBounds.scaledRadial L.val.1 w ∈ PhysicalGraphBounds.annulus a b)
    (j : PolarCharts.Index)
    (hj : PhysicalGraphBounds.scaledRadial L.val.1 w ∈ PolarCharts.chartDomain a j) :
    (pressureFamily sys hh f).periodized a h sys.radius (positiveIndex L) w =
      (ChartScales.Q L.val.1 ^ (-(2 * CoordinateAlgebra.A h)) : ℝ) •
        HarmonicCalculus.mode ((f.primary L).base.frequency L.val.1)
          ((f.primary L).base.phase L.val.1)
          ((SelectedPeriodizedSignedRealization.periodizedPrimary (f.primary L)
            (layout sys hh L.val L.property 0)).rawPressure (f.state L).referenceRequest
              (f.column L) L.val.1)
          (cylinderAt a j (PhysicalGraphBounds.physicalLift h L.val.1 w)) := by
  have hc : PhysicalGraphBounds.liftXY (PhysicalGraphBounds.physicalLift h L.val.1 w) ∈
      PolarCharts.chartDomain a j := by
    simpa only [PhysicalGraphBounds.liftXY_physicalLift] using hj
  rw [periodized_of_chart sys hh f G L _ rfl rfl (-(2 * CoordinateAlgebra.A h))
    (fun k x ↦ rawPressure sys hh f L k (cylinderZero x))
    (fun k x ↦ by simp only [pressureFamily, positiveIndex, dite_eq_left L.mem, ite_true])
    ha w hw j hj,
    HarmonicCalculus.mode, signed_pressure_eq_sum sys hh f L]
  simp_rw [invariant_cylinderAt (rawPressure_invariant sys hh f G L _) ha j hc]
  exact smul_mul_assoc _ _ _

/-- On a chart the periodized potential at the positive harmonic is `Q ^ (-h)` times the rotated
reference coefficient times the carrier. -/
theorem potential_periodized_of_chart (L : NativeLabel f.active) (i : Fin 3)
    {a b : ℝ} (ha : 0 < a) (w : SpaceTime)
    (hw : PhysicalGraphBounds.scaledRadial L.val.1 w ∈ PhysicalGraphBounds.annulus a b)
    (j : PolarCharts.Index)
    (hj : PhysicalGraphBounds.scaledRadial L.val.1 w ∈ PolarCharts.chartDomain a j) :
    (potentialFamily sys hh f i).periodized a h sys.radius (positiveIndex L) w =
      (ChartScales.Q L.val.1 ^ (-h) : ℝ) •
        (rotateCoefficient
          (PhysicalGraphBounds.liftXY (PhysicalGraphBounds.physicalLift h L.val.1 w))
          (referencePotentialCoefficient sys hh f L
            (cylinderAt a j (PhysicalGraphBounds.physicalLift h L.val.1 w))) i *
        HarmonicCalculus.carrier ((f.primary L).base.frequency L.val.1)
          ((f.primary L).base.phase L.val.1)
          (cylinderAt a j (PhysicalGraphBounds.physicalLift h L.val.1 w))) := by
  have hc : PhysicalGraphBounds.liftXY (PhysicalGraphBounds.physicalLift h L.val.1 w) ∈
      PolarCharts.chartDomain a j := by
    simpa only [PhysicalGraphBounds.liftXY_physicalLift] using hj
  rw [periodized_of_chart sys hh f G L _ rfl rfl (-h)
    (fun k x ↦
      rotateCoefficient (PhysicalGraphBounds.liftXY x)
        (rawPotential sys hh f L k (cylinderZero x)) i)
    (fun k x ↦ by simp only [potentialFamily, positiveIndex, dite_eq_left L.mem, ite_true])
    ha w hw j hj,
    ← rotatedPotential_sum sys hh f L
      (cylinderAt a j (PhysicalGraphBounds.physicalLift h L.val.1 w))]
  simp_rw [invariant_cylinderAt (rawPotential_invariant sys hh f G L _) ha j hc]
  exact smul_mul_assoc _ _ _

end PhysicalFamilies

/-! ## Explicit native sources and their physical class adapter -/

/-- Source indices: a one-harmonic wave index and a lattice frequency. -/
abbrev SourceIndex := PhysicalWaveSum.WaveIndex 1 × Frequency

/-- The cylinder point of a native point at angle zero. -/
noncomputable def nativeCylinder (y : Native) : Cylinder :=
  ((y.1, ((y.2.1.2, y.2.1.1), y.2.2)), 0)

/-- `nativeCylinder` of the cylindrical map is `cylinderZero`. -/
theorem nativeCylinder_map (x : LiftPoint) :
    nativeCylinder (PhysicalClassBounds.cylindricalMap x) = cylinderZero x := rfl

/-- The rotation of `CartesianCopySource` is `rotateCoefficient`. -/
theorem cartesian_rotation (Y : Plane) (v : ComplexVector) :
    CartesianCopySource.rotationMap Y v = rotateCoefficient Y v := by
  rw [CartesianCopySource.rotationMap_apply]
  rfl

section NativeSources

variable {D h : ℝ}
  (sys : PartitionedCovariance.SlotSystem D h SelectedSignedGeometry.radialVector
    SelectedSignedGeometry.temporalVector)
  (hh : 0 ≤ h) {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow} (f : SignedFamily U)

/-- The native potential source: masked raw potential at the positive harmonic and own band, zero
otherwise. -/
noncomputable def nativePotentialSource (I : SourceIndex) (n : ℕ) (y : Native) : ComplexVector :=
  if hL : I.1.1 ∈ f.active then
    if I.1.2.val = 1 ∧ n = I.1.1.val.1 then
      waveMask sys I.1.1.val ((geometry sys I.1.1.val 0).coordinates I.2 y.2.2) •
        rawPotential sys hh f ⟨I.1.1.val, I.1.1.property, hL⟩ I.2 (nativeCylinder y)
    else 0
  else 0

/-- The native pressure source: masked raw pressure at the positive harmonic and own band, zero
otherwise. -/
noncomputable def nativePressureSource (I : SourceIndex) (n : ℕ) (y : Native) : ℂ :=
  if hL : I.1.1 ∈ f.active then
    if I.1.2.val = 1 ∧ n = I.1.1.val.1 then
      waveMask sys I.1.1.val ((geometry sys I.1.1.val 0).coordinates I.2 y.2.2) •
        rawPressure sys hh f ⟨I.1.1.val, I.1.1.property, hL⟩ I.2 (nativeCylinder y)
    else 0
  else 0

/-- Each potential amplitude is `Q ^ (-h)` times the rotated native source. -/
theorem potential_amplitude_eq_source (i : Fin 3) (k : Frequency)
    (I : PhysicalWaveSum.WaveIndex 1) (x : LiftPoint) :
    (potentialFamily sys hh f i).amplitude k I x =
      (ChartScales.Q I.1.val.1 ^ (-h) : ℝ) •
        CartesianCopySource.rotatedSource (nativePotentialSource sys hh f) (I, k) I.1.val.1 x
          i := by
  unfold CartesianCopySource.rotatedSource
  rw [cartesian_rotation]
  by_cases hL : I.1 ∈ f.active
  · by_cases hI : I.2.val = 1
    · simp only [potentialFamily, nativePotentialSource, dite_eq_left hL, hI, and_self,
        ite_true, nativeCylinder_map, rotateCoefficient_real_smul, Pi.smul_apply]
      simp only [Complex.real_smul, mul_assoc]
      rfl
    · simp [potentialFamily, nativePotentialSource, hL, hI, rotateCoefficient_zero]
  · simp [potentialFamily, nativePotentialSource, hL, rotateCoefficient_zero]

/-- Each pressure amplitude is `Q ^ (-2A)` times the native pressure source. -/
theorem pressure_amplitude_eq_source (k : Frequency) (I : PhysicalWaveSum.WaveIndex 1)
    (x : LiftPoint) :
    (pressureFamily sys hh f).amplitude k I x =
      (ChartScales.Q I.1.val.1 ^ (-(2 * CoordinateAlgebra.A h)) : ℝ) •
        nativePressureSource sys hh f (I, k) I.1.val.1 (PhysicalClassBounds.cylindricalMap x) := by
  by_cases hL : I.1 ∈ f.active
  · by_cases hI : I.2.val = 1
    · simp only [pressureFamily, nativePressureSource, dite_eq_left hL, hI, and_self,
        ite_true, nativeCylinder_map]
      simp only [Complex.real_smul, mul_assoc]
      rfl
    · simp [pressureFamily, nativePressureSource, hL, hI]
  · simp [pressureFamily, nativePressureSource, hL]

omit sys hh f in
/-- The signed increment vanishes at zero target. -/
private theorem increment_zero_target (H : Mat2) (R : Vec2) (j : Fin 2) :
    SignedCovariance.increment H 0 R j = 0 := by
  fin_cases j <;>
    simp [SignedCovariance.increment, SmoothCovariance.amplitudes, SmoothCovariance.weights,
      SmoothCovariance.cramerNumerator]

omit sys hh in
/-- A nonzero reference scalar has nonzero mask and target. -/
private theorem mask_target_ne_zero (L : NativeLabel f.active) (x : Cylinder)
    (hr : SelectedPeriodizedSignedRealization.referenceScalar (f.primary L)
      (f.state L).referenceRequest (f.column L) L.val.1 x ≠ 0) :
    (f.primary L).mask L.val.1 x ≠ 0 ∧ (f.primary L).target L.val.1 x ≠ 0 := by
  refine ⟨fun hm ↦ hr ?_, fun ht ↦ hr ?_⟩
  · simp [SelectedPeriodizedSignedRealization.referenceScalar, SignedWaveUpdate.signedScalar, hm]
  · simp [SelectedPeriodizedSignedRealization.referenceScalar, SignedWaveUpdate.signedScalar, ht,
      increment_zero_target]

/-- A nonzero potential amplitude comes from an active label at the positive harmonic with nonzero
mask and target. -/
theorem potential_amplitude_inputs (i : Fin 3) (k : Frequency)
    (I : PhysicalWaveSum.WaveIndex 1) (x : LiftPoint)
    (hx : (potentialFamily sys hh f i).amplitude k I x ≠ 0) :
    ∃ hL : I.1 ∈ f.active, I.2.val = 1 ∧
      (f.primary ⟨I.1.val, I.1.property, hL⟩).mask I.1.val.1 (cylinderZero x) ≠ 0 ∧
      (f.primary ⟨I.1.val, I.1.property, hL⟩).target I.1.val.1 (cylinderZero x) ≠ 0 := by
  by_cases hL : I.1 ∈ f.active
  · by_cases hI : I.2.val = 1
    · refine ⟨hL, hI, mask_target_ne_zero f _ _ fun hr ↦ hx ?_⟩
      simp [potentialFamily, hL, hI, rawPotential, rawSignedAmplitude, hr,
        CurlClassBounds.normalCoefficient, CurlClassBounds.normalCross, rotateCoefficient_zero]
    · simp [potentialFamily, hL, hI] at hx
  · simp [potentialFamily, hL] at hx

/-- A nonzero pressure amplitude comes from an active label at the positive harmonic with nonzero
mask and target. -/
theorem pressure_amplitude_inputs (k : Frequency) (I : PhysicalWaveSum.WaveIndex 1) (x : LiftPoint)
    (hx : (pressureFamily sys hh f).amplitude k I x ≠ 0) :
    ∃ hL : I.1 ∈ f.active, I.2.val = 1 ∧
      (f.primary ⟨I.1.val, I.1.property, hL⟩).mask I.1.val.1 (cylinderZero x) ≠ 0 ∧
      (f.primary ⟨I.1.val, I.1.property, hL⟩).target I.1.val.1 (cylinderZero x) ≠ 0 := by
  by_cases hL : I.1 ∈ f.active
  · by_cases hI : I.2.val = 1
    · refine ⟨hL, hI, mask_target_ne_zero f _ _ fun hr ↦ hx ?_⟩
      simp [pressureFamily, hL, hI, rawPressure, hr]
    · simp [pressureFamily, hL, hI] at hx
  · simp [pressureFamily, hL] at hx

omit sys hh f in
/-- On the standard slow region with positive time the slow point has norm at most `2`. -/
theorem normalized_slow_norm {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {p : Plane}
    (ht : 0 < p.1) (hlo : 1 / 2 ≤ SimilarityCoordinates.coordinateQ (2 * h) p)
    (hhi : SimilarityCoordinates.coordinateQ (2 * h) p ≤ 2) : ‖p‖ ≤ 2 := by
  have he := SimilarityCoordinates.coordinateQ_spec (by linarith : 0 < 2 * h)
    (by linarith : 2 * h < 1) ht
  have hq : 0 < SimilarityCoordinates.coordinateQ (2 * h) p := he.1
  dsimp only [SimilarityCoordinates.forwardScalar] at he
  have hp : 1 / 2 ≤ SimilarityCoordinates.coordinateQ (2 * h) p ^ (2 * h) := by
    by_cases h1 : SimilarityCoordinates.coordinateQ (2 * h) p ≤ 1
    · calc
        1 / 2 ≤ SimilarityCoordinates.coordinateQ (2 * h) p := hlo
        _ = SimilarityCoordinates.coordinateQ (2 * h) p ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hq h1 (by linarith)
    · exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans
        (Real.one_le_rpow (le_of_not_ge h1) (by positivity))
  have hprod : 0 ≤ p.2 ^ 2 * SimilarityCoordinates.coordinateQ (2 * h) p ^ (2 * h) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hq.le _)
  have hT : |p.1| ≤ 2 := by rw [abs_of_pos ht]; linarith [he.2]
  have hZ : |p.2| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [he.2, sq_nonneg p.2]) (by norm_num)
  simpa only [Prod.norm_def, Real.norm_eq_abs] using max_le hT hZ

end NativeSources

/-! ## A fixed native region for the selected carrier profiles -/

/-- Support of one native carrier gives closed label membership, including the edge of the
zero-extended coefficient. -/
theorem term_tsupport_labelRegion {H : ℕ} {K : Type*}
    {f : PhysicalCopyBounds.CopyFamily H K} {a b h r0 Z : ℝ} {gap : ℕ}
    (hr : LocalPhysicalCopyBounds.SupportData f a b h r0 Z gap)
    (I : PhysicalWaveSum.WaveIndex H) (k : K)
    {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (ht : w ∈ tsupport (f.term a h r0 I k)) :
    PhysicalWaveSum.physicalParams h w ∈
        PhysicalWaveSum.labelRegion (CoordinateAlgebra.D h) I.1.val := by
  apply PhysicalWaveSum.closed_property_on_tsupport PhysicalWaveSum.preterminal_open hw
    (PhysicalWaveSum.physicalParams_continuousAt hw)
    (PhysicalWaveSum.labelRegion_closed _ _) ?_ ht
  intro y hy hny
  exact PhysicalWaveSum.physicalMask_support_subset _ _
    (hr.mask_support k I y hy (PhysicalWaveSum.globalWave_ne_zero_amp hny))

/-- The slow part of a native point, in the order `(R, (Z, T))`. -/
noncomputable def nativeSlow (y : Native) : PhaseCalculus.Slow := (y.1, (y.2.1.2, y.2.1.1))

/-- The slot slow point of a carrier is the native slow point of the graph point. -/
theorem slotSlow_eq_nativeSlow {a : ℝ} (ha : 0 < a) (c : PhysicalWaveSum.CarrierData)
    (h : ℝ) (n : ℕ) (r0 : ℝ) (j : PolarCharts.Index) (w : SpaceTime)
    (hj : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a j) :
    LocalPhysicalCopyBounds.slotSlow (c.withChart j) a h n r0 w =
      nativeSlow (PhysicalMeanJetBounds.graph h n 0 w) := by
  have hxy : PhysicalGraphBounds.liftXY (PhysicalGraphBounds.physicalLift h n w) ∈
      PolarCharts.chartDomain a j := by
    simpa only [PhysicalGraphBounds.liftXY_physicalLift] using hj
  unfold LocalPhysicalCopyBounds.slotSlow
  rw [PhysicalGraphBounds.slotMap_formula]
  rw [PhysicalMeanJetBounds.graph, Function.comp_apply, commonLift_zero]
  change
    ((PolarCharts.chart a j
      (PhysicalGraphBounds.liftXY (PhysicalGraphBounds.physicalLift h n w))).1,
    PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n w)) = _
  rw [chart_radius ha j hxy]
  rfl

/-- The native points with positive time coordinate. -/
noncomputable def nativePast : Set Native := {y | 0 < y.2.1.1}

/-- `nativePast` is open. -/
theorem isOpen_nativePast : IsOpen nativePast := isOpen_lt continuous_const continuous_snd.fst.fst

/-- Intersecting native cells with one closed slow support keeps their local finiteness and
disjointness. -/
noncomputable def restrictCells {E K : Type*} [TopologicalSpace E]
    (c : PeriodizedWaveBounds.Cells E K) (s : Set E) (hs : IsClosed s) :
    PeriodizedWaveBounds.Cells E K where
  carrier n k := c.carrier n k ∩ s
  closed n k := (c.closed n k).inter hs
  locallyFinite n := (c.locallyFinite n).subset (fun _ ↦ inter_subset_left)
  unique n i j x hi hj := c.unique n i j x hi.1 hj.1

/-- The lift points where the primary of an active label has nonzero mask and target. -/
noncomputable def primitiveCore {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow}
    (f : SignedFamily U) (L : PhysicalWaveSum.BandLabel) : Set LiftPoint :=
  {x | ∃ hL : L ∈ f.active,
    (f.primary ⟨L.val, L.property, hL⟩).mask L.val.1 (cylinderZero x) ≠ 0 ∧
    (f.primary ⟨L.val, L.property, hL⟩).target L.val.1 (cylinderZero x) ≠ 0}

section NativeBounds

variable {D h : ℝ}
  (sys : PartitionedCovariance.SlotSystem D h SelectedSignedGeometry.radialVector
    SelectedSignedGeometry.temporalVector)
  (hh : 0 ≤ h) {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow} (f : SignedFamily U)

/-- Potential cells narrowed by the support of the original mask and target. This avoids phase
estimates outside the prepared region and changes no coefficient. -/
noncomputable def localizedPotentialCells (i : Fin 3) :
    PhysicalCopyBounds.SupportCells (potentialFamily sys hh f i) where
  cells L := restrictCells ((potentialCells sys hh f i).cells L)
    (closure (primitiveCore f L)) isClosed_closure
  support I k x hx := by
    obtain ⟨hL, _, hm, ht⟩ := potential_amplitude_inputs sys hh f i k I x hx
    exact ⟨(potentialCells sys hh f i).support I k hx,
      subset_closure ⟨hL, hm, ht⟩⟩

/-- Pressure cells narrowed by the support of the original mask and target. -/
noncomputable def localizedPressureCells :
    PhysicalCopyBounds.SupportCells (pressureFamily sys hh f) where
  cells L := restrictCells ((pressureCells sys hh f).cells L)
    (closure (primitiveCore f L)) isClosed_closure
  support I k x hx := by
    obtain ⟨hL, _, hm, ht⟩ := pressure_amplitude_inputs sys hh f k I x hx
    exact ⟨(pressureCells sys hh f).support I k hx,
      subset_closure ⟨hL, hm, ht⟩⟩

/-- The selected profile functions on their prepared native regions. Only the slow coordinate cover
and the native polynomial jets are stored. -/
structure NativeProfiles where
  /-- The open slow region prepared for each band label. -/
  region : PhysicalWaveSum.BandLabel → Set PhaseCalculus.Slow
  /-- The prepared slow region of every band label is open. -/
  region_open : ∀ L, IsOpen (region L)
  /-- The extended normalized angular and axial carrier profiles have polynomial jet bounds. -/
  jets : PhaseJetBounds.PolynomialJets
    (PhysicalCopyBounds.copyBandDomain (fun (_ : Frequency) L ↦ region L)
      (fun _ L ↦ region_open L))
    (fun I p ↦
      ((extendedCarrier (h := h) f I.2 I.1).F p, (extendedCarrier (h := h) f I.2 I.1).G p))
  /-- Every relevant physical support point maps into its prepared native slow region. -/
  covers : ∀ L w, w ∈ PhysicalWaveSum.preterminal →
    PhysicalWaveSum.physicalParams h w ∈ PhysicalWaveSum.labelRegion (CoordinateAlgebra.D h) L.val →
    PhysicalGraphBounds.physicalLift h L.val.1 w ∈ closure (primitiveCore f L) →
    nativeSlow (PhysicalMeanJetBounds.graph h L.val.1 0 w) ∈ region L

/-- Smoothness of the native cut sources on `nativePast`. The moving edge construction supplies it
before any physical pullback. -/
structure NativeRegular : Prop where
  /-- Every native potential source is smooth on the native past domain. -/
  potential : ∀ I n, ContDiffOn ℝ ∞ (nativePotentialSource sys hh f I n) nativePast
  /-- Every native pressure source is smooth on the native past domain. -/
  pressure : ∀ I n, ContDiffOn ℝ ∞ (nativePressureSource sys hh f I n) nativePast

variable {a b : ℝ} (ha : 0 < a) (hp : NativeProfiles (h := h) f)

/-- The lift points of the cylindrical domain on `(a/4, 2b)` whose native point has positive
time. -/
noncomputable def liftedNativePast (a b : ℝ) : Set LiftPoint :=
  PhysicalClassBounds.cylindricalDomain (a / 4) (2 * b) ∩
    PhysicalClassBounds.cylindricalMap ⁻¹' nativePast

/-- `liftedNativePast` is open. -/
theorem isOpen_liftedNativePast (a b : ℝ) : IsOpen (liftedNativePast a b) :=
  (PhysicalClassBounds.cylindricalDomain_open _ _).inter
    (isOpen_nativePast.preimage CartesianCopySource.cylindricalMap_continuous)

variable (hn : NativeRegular sys hh f)

include hn ha

/-- The potential amplitudes are smooth on `liftedNativePast`. -/
theorem potential_amplitude_smooth (i : Fin 3) (k : Frequency) (I : PhysicalWaveSum.WaveIndex 1) :
    ContDiffOn ℝ ∞ ((potentialFamily sys hh f i).amplitude k I) (liftedNativePast a b) := by
  have hm : ContDiffOn ℝ ∞ PhysicalClassBounds.cylindricalMap (liftedNativePast a b) :=
    (PhysicalClassBounds.cylindricalMap_smooth (div_pos ha (by norm_num))).mono inter_subset_left
  have hsrc := (hn.potential (I, k) I.1.val.1).comp hm (fun _ hx ↦ hx.2)
  have hrot : ContDiffOn ℝ ∞
      (fun x : LiftPoint ↦ CartesianCopySource.rotationMap (PhysicalGraphBounds.liftXY x))
      (liftedNativePast a b) :=
    CartesianCopySource.rotationMap_smooth.comp PhysicalGraphBounds.liftXY.contDiff.contDiffOn
      (fun _ hx ↦ PhysicalClassBounds.cylindricalDomain_axisFree (div_pos ha (by norm_num)) hx.1)
  have hv := (ContinuousLinearMap.proj i : ComplexVector →L[ℝ] ℂ).contDiff.comp_contDiffOn
    (hrot.clm_apply hsrc)
  apply (hv.const_smul (ChartScales.Q I.1.val.1 ^ (-h))).congr
  intro x _
  exact potential_amplitude_eq_source sys hh f i k I x

/-- The pressure amplitudes are smooth on `liftedNativePast`. -/
theorem pressure_amplitude_smooth (k : Frequency) (I : PhysicalWaveSum.WaveIndex 1) :
    ContDiffOn ℝ ∞ ((pressureFamily sys hh f).amplitude k I) (liftedNativePast a b) := by
  have hm : ContDiffOn ℝ ∞ PhysicalClassBounds.cylindricalMap (liftedNativePast a b) :=
    (PhysicalClassBounds.cylindricalMap_smooth (div_pos ha (by norm_num))).mono inter_subset_left
  have hsrc := (hn.pressure (I, k) I.1.val.1).comp hm (fun _ hx ↦ hx.2)
  apply (hsrc.const_smul (ChartScales.Q I.1.val.1 ^ (-(2 * CoordinateAlgebra.A h)))).congr
  intro x _
  exact pressure_amplitude_eq_source sys hh f k I x

omit sys hh f hp hn in
/-- Before the terminal time, a common lift on the annulus lies in `liftedNativePast`. -/
theorem commonLift_mem_liftedNativePast (n : ℕ) {w : SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (hann : PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus (a / 4) (2 * b)) :
    PhysicalWaveSum.commonLift h n 0 w ∈ liftedNativePast a b := by
  constructor
  · change a / 4 / 2 < ‖PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n 0 w)‖ ∧
      ‖PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n 0 w)‖ < 2 * b + 1
    rw [commonLift_zero, PhysicalGraphBounds.liftXY_physicalLift]
    have hb' : ‖PhysicalGraphBounds.scaledRadial n w‖ ≤ 2 * b := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hann.1
    have ha' : a / 4 ≤ ‖PhysicalGraphBounds.scaledRadial n w‖ := hann.2
    exact ⟨by linarith, by linarith⟩
  · exact PhysicalMeanJetBounds.graph_time_pos h n 0 hw

end NativeBounds

/-! ## From native source estimates to physical wave data -/

/-- Taking all three components keeps one constant before the component, label, copy and band
indices. -/
theorem localSourceBounds_components {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : StripData X} {w : ι → ℕ → X → ℝ} {h α : ℝ}
    {f : ι → ℕ → X → ComplexVector}
    (hf : LocalPhysicalCopyBounds.LocalSourceBounds s h α w f) :
    LocalPhysicalCopyBounds.LocalSourceBounds s h α (fun q : Fin 3 × ι ↦ w q.2)
      (fun q n x ↦ f q.2 n x q.1) := by
  refine ⟨⟨fun q ↦ hf.uniform.weight_nonneg q.2,
    fun q n ↦ (ContinuousLinearMap.proj q.1 : ComplexVector →L[ℝ] ℂ).contDiff.comp_contDiffOn
      (hf.uniform.smooth q.2 n), ?_⟩,
    hf.flat_geometry, ?_, hf.epsilon_eq, hf.slow_le⟩
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.uniform.bounds m
    refine ⟨C, hC, p, ?_⟩
    intro q n x hx j hj
    have hc := ((hf.uniform.smooth q.2 n).contDiffAt (s.isOpen_domain.mem_nhds hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    have hproj : ‖(ContinuousLinearMap.proj q.1 : ComplexVector →L[ℝ] ℂ)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      simp only [one_mul]
      exact norm_le_pi_norm v q.1
    exact (ContinuousLinearMap.norm_iteratedFDeriv_comp_left
      (ContinuousLinearMap.proj q.1 : ComplexVector →L[ℝ] ℂ) hc le_rfl).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hproj).trans (hb q.2 n x hx j hj))
  · obtain ⟨c, hc, hb⟩ := hf.weight_le
    exact ⟨c, hc, fun q ↦ hb q.2⟩

section WaveData

variable {h : ℝ} {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow} (f : SignedFamily U)

/-- Frequency bounds of the pulses bound every extended carrier frequency. -/
theorem carrier_frequencies {P : ℝ} (hP : 1 ≤ P)
    (hf : ∀ L : NativeLabel f.active,
      |((f.primary L).pulse (f.column L)).phase.p L.val.1| ≤ P ∧
      |((f.primary L).pulse (f.column L)).phase.pz L.val.1| ≤ P ∧
      |((f.primary L).pulse (f.column L)).phase.x0 L.val.1| ≤ P)
    (k : Frequency) (L : PhysicalWaveSum.BandLabel) :
    |(extendedCarrier (h := h) f L k).angular| ≤ P ∧
    |(extendedCarrier (h := h) f L k).axial| ≤ P ∧
    |(extendedCarrier (h := h) f L k).radial| ≤ P := by
  by_cases hL : L ∈ f.active
  · simpa only [extendedCarrier, dite_eq_left hL, selectedCarrier, carrier] using
      hf ⟨L.val, L.property, hL⟩
  · simp only [extendedCarrier, dite_eq_right hL, carrier, abs_zero]
    exact ⟨le_trans zero_le_one hP, le_trans zero_le_one hP, le_trans zero_le_one hP⟩

end WaveData

/-! ## Cartesian germs of the original reference fields -/

/-- Polar coordinates followed by the cylindrical chart return the original point. -/
theorem polarCoordinates_backward {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index)
    {x : SpaceTime} (hx : PhysicalGraphBounds.radialProjection x ∈ PolarCharts.chartDomain a j) :
    ((PhysicalCurlCovariance.polarCoordinates a j x).1,
      CylindricalResidual.chart (PhysicalCurlCovariance.polarCoordinates a j x).2) = x := by
  have hp := PolarCharts.polar_chart ha j hx
  refine Prod.ext rfl ?_
  ext i
  fin_cases i
  · simpa [PhysicalCurlCovariance.polarCoordinates, PhysicalCurlCovariance.polarInput,
      CylindricalResidual.chart, AxisymmetricResidual.pack, coordinateVector,
      PiLp.single_apply, PolarCharts.polar, PhysicalGraphBounds.radialProjection_apply]
      using congrArg Prod.fst hp
  · simpa [PhysicalCurlCovariance.polarCoordinates, PhysicalCurlCovariance.polarInput,
      CylindricalResidual.chart, AxisymmetricResidual.pack, coordinateVector,
      PiLp.single_apply, PolarCharts.polar, PhysicalGraphBounds.radialProjection_apply]
      using congrArg Prod.snd hp
  · simp [PhysicalCurlCovariance.polarCoordinates, CylindricalResidual.chart]

/-- Polar coordinates of a point in a chart domain are valid cylindrical coordinates. -/
theorem polarCoordinates_valid {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index)
    {x : SpaceTime} (hx : PhysicalGraphBounds.radialProjection x ∈ PolarCharts.chartDomain a j) :
    PhysicalCurlCovariance.polarCoordinates a j x ∈
        PhysicalCurlCovariance.validCylindrical a j := by
  have hr := chart_radius_pos ha j hx
  change 0 < (PhysicalCurlCovariance.polarCoordinates a j x).2 0 ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rwa [PhysicalCurlCovariance.polarCoordinates_radius ha j hx]
  · simp only [PhysicalCurlCovariance.polarCoordinates, AxisymmetricResidual.pack_one,
      PhysicalCurlCovariance.polarInput, PolarCharts.chart_eq_localChart ha j hx,
      PolarCharts.localChart_apply, add_sub_cancel_right]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  · simpa only [PhysicalCurlCovariance.polarCoordinates, AxisymmetricResidual.pack_zero,
      AxisymmetricResidual.pack_one, PhysicalCurlCovariance.polarInput, Prod.eta,
      PolarCharts.polar_chart ha j hx] using hx

end NavierStokes.SelectedSignedPhysicalData
