/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Cycle.ResidualBounds
import NavierStokes.Actual.Mean.PotentialRealization
import NavierStokes.Mean.Gauge.Potential.Tail
import NavierStokes.Actual.Iteration.ExteriorPrefix
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Physical residual fields of the finite prefixes

The residual bounds of a cycle need the velocity and pressure prefixes after `J` cycles as
cylindrical germs on each band source `source n`. The stages are given on Cartesian polar charts
(`StageRealizations`): the curl of each potential stage, each direct stage and each pressure stage
agrees with the chart model on `cartesianChartDomain`. Pulling back along `cartesianCylinder`, the
cylindrical chart, turns this into a germ identity once the chart angle and the cylindrical angle
are matched; that uses the 2π-periodicity in the angle of the stored harmonic representation
(`represented_components_periodic`, `pressure_periodic`). Together with the exterior identities of
`SelectedExteriorPrefix` this gives the five fields of `SelectedCycleResidualBounds.PhysicalData`.

## Main definitions

* `AngularPeriodic`: `2π`-periodicity in the angle.
* `StageRealizations`: Cartesian polar realizations of the stages of a finite prefix.

## Main results

* `velocity_pullback_germ`, `pressure_pullback_germ`: the pulled-back germ identities.
* `physicalFields_all`: the physical fields of every finite prefix.
-/

open NavierStokes.PhysicalMeanJetBounds (Point)
open NavierStokes.PhysicalResidualBridge (Cylinder ScaledGraph)

noncomputable section

namespace NavierStokes.SelectedPhysicalPrefixFields

open Set Function Filter ProblemStatement CorrectionState CorrectionStep
open scoped Topology ContDiff BigOperators
open SelectedBaseResidual (cartesianCylinder cartesianCylinder_smooth)

/-- The point with the same radius, height and time as `z` and angle `theta`. -/
noncomputable def replaceAngle (z : SpaceTime) (theta : ℝ) : SpaceTime :=
  (z.1, AxisymmetricResidual.pack (z.2 0) theta (z.2 2))

/-- Replacing the angle of `z` by its own angle gives `z`. -/
@[simp] private theorem replaceAngle_self (z : SpaceTime) : replaceAngle z (z.2 1) = z := by
  unfold replaceAngle
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> simp

/-- `f` is 2π-periodic in the cylindrical angle. -/
def AngularPeriodic {E : Type*} (f : SpaceTime → E) : Prop :=
  ∀ z, Function.Periodic (fun theta ↦ f (replaceAngle z theta)) (2 * Real.pi)

/-- A 2π-periodic function takes the same value at two angles with equal cosine and
sine. -/
private theorem periodic_eq_of_cos_sin {E : Type*} {f : ℝ → E}
    (hf : Function.Periodic f (2 * Real.pi)) {alpha beta : ℝ}
    (hc : Real.cos alpha = Real.cos beta) (hs : Real.sin alpha = Real.sin beta) :
    f alpha = f beta := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  have he : alpha = beta + (k : ℝ) * (2 * Real.pi) := by nlinarith [hk]
  rw [he]
  exact hf.int_mul k beta

/-- On a Cartesian chart, the polar coordinates of `cartesianCylinder z` are `z` with the chart
angle in place of the cylindrical angle. -/
private theorem polarCoordinates_shape {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
    {z : SpaceTime} (hr : 0 < z.2 0)
    (hc : cartesianCylinder z ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    PhysicalCurlCovariance.polarCoordinates a i (cartesianCylinder z) =
      replaceAngle z (PhysicalCurlCovariance.polarInput a i (cartesianCylinder z)).2 := by
  have hrad := PhysicalCurlCovariance.polarCoordinates_radius ha i hc
  simp only [cartesianCylinder] at hrad
  rw [SelectedMeanPotentialRealization.projection_forward, PolarCharts.radius_polar,
    abs_of_pos hr] at hrad
  unfold PhysicalCurlCovariance.polarCoordinates replaceAngle
  apply Prod.ext
  · rfl
  · ext j
    fin_cases j
    · simpa [PhysicalCurlCovariance.polarCoordinates, cartesianCylinder] using hrad
    · simp
    · simp [cartesianCylinder, CylindricalResidual.chart]

/-- The chart angle and the cylindrical angle of `z` have equal cosine and sine. -/
private theorem polarInput_cos_sin {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
    {z : SpaceTime} (hr : 0 < z.2 0)
    (hc : cartesianCylinder z ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    Real.cos (PhysicalCurlCovariance.polarInput a i (cartesianCylinder z)).2 = Real.cos (z.2 1) ∧
      Real.sin (PhysicalCurlCovariance.polarInput a i (cartesianCylinder z)).2 =
        Real.sin (z.2 1) := by
  have hb := SelectedMeanPotentialRealization.polarCoordinates_back ha i hc
  rw [polarCoordinates_shape ha i hr hc] at hb
  have h0 := congrArg (fun w : SpaceTime ↦ w.2 0) hb
  have h1 := congrArg (fun w : SpaceTime ↦ w.2 1) hb
  simp only [replaceAngle, cartesianCylinder, CylindricalResidual.chart,
    AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one] at h0 h1
  exact ⟨mul_left_cancel₀ hr.ne' h0, mul_left_cancel₀ hr.ne' h1⟩

/-- A velocity equal to a periodic polar velocity map on an open set pulls back along
`cartesianCylinder` to the framed field, as germs. -/
private theorem velocity_pullback_germ {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
    {u f : VelocityField} (hf : AngularPeriodic f) {V : Set SpaceTime} (hV : IsOpen V)
    (hu : EqOn u (CyclePhysicalPrefixes.polarVelocityMap a i f) V)
    {z : SpaceTime} (hr : 0 < z.2 0) (hz : cartesianCylinder z ∈ V)
    (hc : cartesianCylinder z ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    (u ∘ cartesianCylinder) =ᶠ[𝓝 z] (fun y ↦ CylindricalResidual.frame (y.2 1) (f y)) := by
  filter_upwards [cartesianCylinder_smooth.continuous.continuousAt (hV.mem_nhds hz),
    cartesianCylinder_smooth.continuous.continuousAt
      ((SelectedMeanPotentialRealization.cartesianDomain_open a i).mem_nhds hc),
    (isOpen_lt continuous_const
      (PhysicalGraphBounds.coordinateProjection 0).continuous).mem_nhds hr]
    with y hy hyc hyr
  refine (hu hy).trans ?_
  change CylindricalResidual.frame (PhysicalCurlCovariance.polarInput a i (cartesianCylinder y)).2
    (f (PhysicalCurlCovariance.polarCoordinates a i (cartesianCylinder y))) = _
  have hcs := polarInput_cos_sin ha i hyr hyc
  rw [polarCoordinates_shape ha i hyr hyc, periodic_eq_of_cos_sin (hf y) hcs.1 hcs.2,
    replaceAngle_self]
  simp only [CylindricalResidual.frame_apply, hcs.1, hcs.2]

/-- A pressure equal to a periodic polar pressure map on an open set pulls back along
`cartesianCylinder` to the field, as germs. -/
private theorem pressure_pullback_germ {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
    {P f : PressureField} (hf : AngularPeriodic f) {V : Set SpaceTime} (hV : IsOpen V)
    (hP : EqOn P (CyclePhysicalPrefixes.polarPressureMap a i f) V)
    {z : SpaceTime} (hr : 0 < z.2 0) (hz : cartesianCylinder z ∈ V)
    (hc : cartesianCylinder z ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    CylindricalResidual.pressurePullback P =ᶠ[𝓝 z] f := by
  filter_upwards [cartesianCylinder_smooth.continuous.continuousAt (hV.mem_nhds hz),
    cartesianCylinder_smooth.continuous.continuousAt
      ((SelectedMeanPotentialRealization.cartesianDomain_open a i).mem_nhds hc),
    (isOpen_lt continuous_const
      (PhysicalGraphBounds.coordinateProjection 0).continuous).mem_nhds hr]
    with y hy hyc hyr
  refine (hP hy).trans ?_
  change f (PhysicalCurlCovariance.polarCoordinates a i (cartesianCylinder y)) = f y
  have hcs := polarInput_cos_sin ha i hyr hyc
  rw [polarCoordinates_shape ha i hyr hyc]
  simpa only [replaceAngle_self] using periodic_eq_of_cos_sin (hf y) hcs.1 hcs.2

/-! ## Periodicity from the harmonic representation -/

/-- Base plus increment components of a represented state are 2π-periodic. -/
private theorem represented_components_periodic {ι : Type} {v : CycleCoefficients ι}
    {s : State Point} {axis : AxisymmetricAlias} (H : CycleRepresentation v s axis)
    (c : Context Point) (n : ℕ) (x : Point) :
    Function.Periodic (fun theta ↦ (PhysicalResidualBridge.baseComponents c n +
      PhysicalResidualBridge.incrementComponents s n) (x, theta)) (2 * Real.pi) := by
  intro theta
  funext j
  have hp (k : Fin 3) : s.oscillation n (x, theta + 2 * Real.pi) k =
      s.oscillation n (x, theta) k := by
    rw [H.velocity, H.velocity]
    exact Finset.sum_congr rfl (fun l _ ↦ congrArg Complex.re
      (HarmonicFields.field_angular_periodic _ _ _ _ _ theta))
  fin_cases j <;> simp [PhysicalResidualBridge.baseComponents,
    PhysicalResidualBridge.incrementComponents, hp]

/-- The band graph map keeps the angle and ignores it in the slow coordinates. -/
private theorem graphMapTZ_replaceAngle (G : ScaledGraph) (z : SpaceTime) (theta : ℝ) :
    PhysicalResidualTZ.graphMapTZ G (replaceAngle z theta) =
      ((PhysicalResidualTZ.graphMapTZ G z).1, theta) := by
  simp [PhysicalResidualTZ.graphMapTZ, replaceAngle, PhysicalResidualBridge.ScaledGraph.map,
    PhysicalResidualTZ.swapCylinder_apply, PhysicalResidualTZ.swapSlow_apply]

/-- The physical velocity of a periodic cylinder field is angle-periodic. -/
private theorem velocityTZ_periodic (G : ScaledGraph) (a : Cylinder → Fin 3 → ℝ)
    (ha : ∀ x : Point, Function.Periodic (fun theta ↦ a (x, theta)) (2 * Real.pi)) :
    AngularPeriodic (PhysicalResidualTZ.velocityTZ G a) := by
  intro z theta
  ext j
  simp only [PhysicalResidualTZ.velocityTZ, PhysicalResidualBridge.ScaledGraph.velocity_apply]
  change G.velocityScale * a (PhysicalResidualTZ.graphMapTZ G
    (replaceAngle z (theta + 2 * Real.pi))) j =
    G.velocityScale * a (PhysicalResidualTZ.graphMapTZ G (replaceAngle z theta)) j
  rw [graphMapTZ_replaceAngle, graphMapTZ_replaceAngle]
  exact congrArg (fun v : Fin 3 → ℝ ↦ G.velocityScale * v j) (ha _ theta)

/-- The physical pressure of a periodic cylinder field is angle-periodic. -/
private theorem pressureTZ_periodic (G : ScaledGraph) (a : Cylinder → ℝ)
    (ha : ∀ x : Point, Function.Periodic (fun theta ↦ a (x, theta)) (2 * Real.pi)) :
    AngularPeriodic (PhysicalResidualTZ.pressureTZ G a) := by
  intro z theta
  change G.velocityScale ^ 2 *
    a (PhysicalResidualTZ.graphMapTZ G (replaceAngle z (theta + 2 * Real.pi))) =
    G.velocityScale ^ 2 * a (PhysicalResidualTZ.graphMapTZ G (replaceAngle z theta))
  rw [graphMapTZ_replaceAngle, graphMapTZ_replaceAngle]
  exact congrArg (G.velocityScale ^ 2 * ·) (ha _ theta)

/-! ## Stage agreement passes to the prefixes -/

/-- Stagewise equality on `V` gives equality of all prefixes on `V`. -/
private theorem uncutPrefix_eqOn {E : Type*} [NormedAddCommGroup E]
    {V : Set SpaceTime} {f g : ℕ → SpaceTime → E}
    (hf : ∀ k, EqOn (f k) (g k) V) (J : ℕ) :
    EqOn (DiagonalJetBounds.uncutPrefix f J) (DiagonalJetBounds.uncutPrefix g J) V :=
  fun _ hz ↦ Finset.sum_congr rfl (fun k _ ↦ hf k hz)

/-! ## Band sources and their Cartesian charts -/

open CorrectionInitialization.SelectedPrimary

/-- The source of band `n`: points off the axis whose band graph lands in the native
domain. -/
noncomputable def source (n : ℕ) : Set SpaceTime :=
  PhysicalResidualTZ.graphSourceTZ (SelectedCandidateConstruction.graph n)
    SelectedPolarCoverage.nativeDomain

/-- Points of the sublevel `{q < qbig}` in the chart `(a, i)` whose polar coordinates
lie in the source of band `n`. -/
noncomputable def cartesianChartDomain (qbig : ℝ) (n : ℕ) (a : ℝ) (i : PolarCharts.Index) :
    Set SpaceTime :=
  CutStageEstimates.physicalSublevel h qbig ∩
    (SelectedMeanPotentialRealization.cartesianDomain a i ∩
      (PhysicalCurlCovariance.polarCoordinates a i) ⁻¹' source n)

/-- The band source is open. -/
private theorem source_open (n : ℕ) : IsOpen (source n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let G := SelectedCandidateConstruction.graph n
  have hg : ContinuousAt (PhysicalResidualTZ.graphMapTZ G) z :=
    PhysicalResidualTZ.swapCylinder.continuous.continuousAt.comp (G.map_smoothAt
      (mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) hz.1).ne').continuousAt
  exact Filter.inter_mem ((isOpen_lt continuous_const
    (PhysicalGraphBounds.coordinateProjection 0).continuous).mem_nhds hz.1)
    (hg (SelectedPolarCoverage.nativeDomain_open.mem_nhds hz.2))

/-- The chart domain is open. -/
theorem cartesianChartDomain_open (qbig : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    IsOpen (cartesianChartDomain qbig n a i) :=
  (CutStageEstimates.physicalSublevel_open outgoing.data.h_pos outgoing.data.h_lt_half qbig).inter
    ((SelectedMeanPotentialRealization.cartesianDomain_open a i).inter
      ((source_open n).preimage (PhysicalCurlCovariance.polarCoordinates_smooth ha i).continuous))

/-- For `n ≥ Nr` and `2 Q Nr ≤ qbig`, the band source maps into the sublevel
`{q < qbig}`. -/
private theorem source_sublevel {Nr : ℕ} {qbig : ℝ} (hfloor : 2 * ChartScales.Q Nr ≤ qbig)
    {n : ℕ} (hn : Nr ≤ n) {z : SpaceTime} (ht : z ∈ PhysicalWaveSum.preterminal)
    (hz : z ∈ source n) : cartesianCylinder z ∈ CutStageEstimates.physicalSublevel h qbig := by
  have hq : PhysicalWaveSum.physicalQ h (cartesianCylinder z) < 2 * ChartScales.Q n := by
    have he := SelectedMeanPotentialRealization.chartPoint_eq_graph_forward h n
      (CurrentPhysicalModeGerms.commonGap n) (Nat.sub_le _ _) hz.1
    rw [CurrentPhysicalModeGerms.commonGap_index] at he
    change (PhysicalResidualTZ.graphMapTZ (SelectedCandidateConstruction.graph n) z).1 =
      PhysicalMeanJetBounds.graph h n (CurrentPhysicalModeGerms.commonGap n)
        (cartesianCylinder z) at he
    have hs : (PhysicalMeanJetBounds.graph h n (CurrentPhysicalModeGerms.commonGap n)
        (cartesianCylinder z)).2.1 ∈
        standardRegion.carrier := by
      rw [← he]
      exact hz.2.1.1
    have hu := hs.2.2
    rw [PhysicalMeanJetBounds.graph_q_eq outgoing.data.h_pos outgoing.data.h_lt_half n
      (CurrentPhysicalModeGerms.commonGap n)
        (show cartesianCylinder z ∈ PhysicalWaveSum.preterminal from ht)] at hu
    exact (div_lt_iff₀ (ChartScales.Q_pos n)).mp hu
  exact ⟨ht, hq.trans_le
    ((mul_le_mul_of_nonneg_left (SelectedPrimaryCovariance.Q_antitone hn) (by norm_num)).trans
      hfloor)⟩

/-- Every point of a band source with `n ≥ Nr` lies in some chart domain. -/
private theorem exists_validChart {Nr : ℕ} {qbig : ℝ} (hfloor : 2 * ChartScales.Q Nr ≤ qbig)
    {n : ℕ} (hn : Nr ≤ n) {z : SpaceTime} (ht : z ∈ PhysicalWaveSum.preterminal)
    (hz : z ∈ source n) :
    ∃ a : ℝ, 0 < a ∧ ∃ i : PolarCharts.Index,
      cartesianCylinder z ∈ cartesianChartDomain qbig n a i := by
  -- The chart of width `z.2 0` rotated towards `cartesianCylinder z` contains it.
  have hr : 0 < z.2 0 := hz.1
  have he :
      PolarCharts.radius (PhysicalGraphBounds.radialProjection (cartesianCylinder z)) = z.2 0 :=
    SelectedMeanPotentialRealization.radius_forward hr
  have hnorm : z.2 0 / 2 ≤ ‖PhysicalGraphBounds.radialProjection (cartesianCylinder z)‖ := by
    have hb := PolarCharts.radius_le_two_norm
      (PhysicalGraphBounds.radialProjection (cartesianCylinder z))
    rw [he] at hb
    linarith
  obtain ⟨i, hi⟩ := PolarCharts.exists_rotate_fst_ge hnorm
  have hc : cartesianCylinder z ∈ SelectedMeanPotentialRealization.cartesianDomain (z.2 0) i := by
    change z.2 0 / 4 <
      (PolarCharts.rotate i (PhysicalGraphBounds.radialProjection (cartesianCylinder z))).1
    linarith
  refine ⟨z.2 0, hz.1, i, source_sublevel hfloor hn ht hz, hc, ?_⟩
  rw [mem_preimage, polarCoordinates_shape hr i hr hc]
  constructor
  · simpa only [replaceAngle, AxisymmetricResidual.pack_zero] using hz.1
  · change PhysicalResidualTZ.graphMapTZ (SelectedCandidateConstruction.graph n)
      (replaceAngle z _) ∈ SelectedPolarCoverage.nativeDomain
    rw [graphMapTZ_replaceAngle]
    exact ⟨hz.2.1, Set.mem_univ _⟩

/-- Base pressure plus total pressure increment of a represented state is
2π-periodic. -/
theorem pressure_periodic {ι : Type} {v : CycleCoefficients ι} {s : State Point}
    {axis : AxisymmetricAlias} (H : CycleRepresentation v s axis) (B n : ℕ) (x : Point) :
    Function.Periodic (fun theta ↦ (SelectedCycleResidualBounds.bandBasePressure B n +
      s.totalPressureIncrement n) (x, theta)) (2 * Real.pi) := by
  intro theta
  change SelectedBaseResidual.basePressure certificate modulation upper B n
    (x, theta + 2 * Real.pi) +
      s.totalPressureIncrement n (x, theta + 2 * Real.pi) =
    SelectedBaseResidual.basePressure certificate modulation upper B n (x, theta) +
      s.totalPressureIncrement n (x, theta)
  rw [SelectedBaseResidual.basePressure_angle_eq certificate modulation upper B n x
    (theta + 2 * Real.pi),
    SelectedBaseResidual.basePressure_angle_eq certificate modulation upper B n x theta]
  have hosc : s.oscillatoryPressure n (x, theta + 2 * Real.pi) =
      s.oscillatoryPressure n (x, theta) := by
    rw [H.pressure, H.pressure]
    exact Finset.sum_congr rfl (fun l _ ↦ congrArg Complex.re
      (HarmonicFields.field_angular_periodic _ _ _ _ _ theta))
  exact congrArg (_ + ·) (congrArg (s.pressure n x + ·) hosc)

/-- Stagewise chart identities for every band `n ≥ Nr` and chart `(a, i)`: the curl
of each potential stage, each direct stage and each pressure stage agrees on the
chart domain with the stage models of the cycle run. -/
structure StageRealizations (B N0 Nr : ℕ)
    (p : ℕ → CycleParameters (SelectedInitialization.Index B N0))
    (qbig : ℝ) (A D : ℕ → VelocityField) (P : ℕ → PressureField) : Prop where
  /-- Curls of the potential stages. -/
  potential : ∀ n, Nr ≤ n → ∀ a, 0 < a → ∀ i k,
    EqOn (SpatialCurl.spatialCurl (A k))
      (CyclePhysicalPrefixes.potentialParts p (commonContext B)
        (SelectedInitialization.initialCycleState B N0)
        a i (SelectedCandidateConstruction.graph n) n k) (cartesianChartDomain qbig n a i)
  /-- The direct stages. -/
  direct : ∀ n, Nr ≤ n → ∀ a, 0 < a → ∀ i k,
    EqOn (D k)
      (CyclePhysicalPrefixes.directStages p (commonContext B)
        (SelectedInitialization.initialCycleState B N0)
        a i (SelectedCandidateConstruction.graph n) n k) (cartesianChartDomain qbig n a i)
  /-- The pressure stages. -/
  pressure : ∀ n, Nr ≤ n → ∀ a, 0 < a → ∀ i k,
    EqOn (P k)
      (CyclePhysicalPrefixes.pressureStages p (commonContext B)
        (SelectedInitialization.initialCycleState B N0)
        a i (SelectedCandidateConstruction.graph n) n
        (SelectedCycleResidualBounds.bandBasePressure B n) k) (cartesianChartDomain qbig n a i)

/-- Chart identities, exterior identities and smooth stages give the physical data of
the prefix after every number `J` of cycles. On a band source the stage identities hold
on a chart domain, and angular periodicity of the represented state turns them into
cylindrical germs. -/
theorem physicalFields_all {B N0 Nr : ℕ}
    {p : ℕ → CycleParameters (SelectedInitialization.Index B N0)}
    {qbig : ℝ} {A D : ℕ → VelocityField} {P : ℕ → PressureField}
    (H : StageRealizations B N0 Nr p qbig A D P)
    (HE : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hfloor : 2 * ChartScales.Q Nr ≤ qbig)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) (CutStageEstimates.physicalSublevel h qbig))
    (hD : ∀ k, ContDiffOn ℝ ∞ (D k) (CutStageEstimates.physicalSublevel h qbig))
    (hP : ∀ k, ContDiffOn ℝ ∞ (P k) (CutStageEstimates.physicalSublevel h qbig))
    (Hrep : ∀ J, CycleRepresentation
      (CycleState.iterate p (commonContext B) (SelectedInitialization.initialCycleState B N0)
        J).coefficients
      (CycleState.iterate p (commonContext B)
        (SelectedInitialization.initialCycleState B N0) J).state
      (CycleState.iterate p (commonContext B) (SelectedInitialization.initialCycleState B N0)
        J).axisymmetricAlias) :
    ∀ J, SelectedCycleResidualBounds.PhysicalData B Nr
      (CycleState.iterate p (commonContext B)
        (SelectedInitialization.initialCycleState B N0) J).state
      (MixedDiagonalResidual.uncutVelocity A D J) (DiagonalJetBounds.uncutPrefix P (J+1)) := by
  intro J
  have hU := CutStageEstimates.physicalSublevel_open outgoing.data.h_pos
    outgoing.data.h_lt_half qbig
  constructor
  · intro n hn z ht hz
    have hu := source_sublevel hfloor hn ht hz
    exact ((MixedDiagonalResidual.uncutVelocity_smooth hU hA hD J).contDiffAt
      (hU.mem_nhds hu)).of_le (WithTop.coe_le_coe.mpr le_top)
  · intro n hn z ht hz
    have hu := source_sublevel hfloor hn ht hz
    have hp : ContDiffOn ℝ ∞ (DiagonalJetBounds.uncutPrefix P (J+1))
        (CutStageEstimates.physicalSublevel h qbig) := ContDiffOn.sum (fun k _ ↦ hP k)
    exact (hp.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
  · intro n hn z ht hz
    obtain ⟨a, ha, i, hi⟩ := exists_validChart hfloor hn ht hz
    have hV := cartesianChartDomain_open qbig n ha i
    have hp : AngularPeriodic (CyclePhysicalPrefixes.cylindricalVelocity
        (SelectedCandidateConstruction.graph n) n (commonContext B)
        (CycleState.iterate p (commonContext B)
          (SelectedInitialization.initialCycleState B N0) J).state) :=
      velocityTZ_periodic _ _ (represented_components_periodic (Hrep J) (commonContext B) n)
    have he : EqOn (MixedDiagonalResidual.uncutVelocity A D J)
        (CyclePhysicalPrefixes.velocity a i (SelectedCandidateConstruction.graph n) n
          (commonContext B)
          (CycleState.iterate p (commonContext B)
            (SelectedInitialization.initialCycleState B N0) J).state)
        (cartesianChartDomain qbig n a i) := by
      intro y hy
      change SpatialCurl.spatialCurl (DiagonalJetBounds.uncutPrefix A (J+1)) y +
        DiagonalJetBounds.uncutPrefix D (J+1) y = _
      rw [uncutPrefix_eqOn (H.direct n hn a ha i) (J+1) hy]
      exact CyclePhysicalPrefixes.mixedVelocity_prefix p (commonContext B)
        (SelectedInitialization.initialCycleState B N0) a i _ n hV A
        (fun k ↦ ((hA k).mono (fun _ ↦ And.left)).differentiableOn (by simp))
        (H.potential n hn a ha i) J hy
    exact velocity_pullback_germ ha i hp hV he hz.1 hi hi.2.1
  · intro n hn z ht hz
    obtain ⟨a, ha, i, hi⟩ := exists_validChart hfloor hn ht hz
    have hp : AngularPeriodic (CyclePhysicalPrefixes.cylindricalPressure
        (SelectedCandidateConstruction.graph n) n
          (SelectedCycleResidualBounds.bandBasePressure B n)
        (CycleState.iterate p (commonContext B)
          (SelectedInitialization.initialCycleState B N0) J).state) :=
      pressureTZ_periodic _ _ (pressure_periodic (Hrep J) B n)
    have he := CyclePhysicalPrefixes.pressure_prefix p (commonContext B)
      (SelectedInitialization.initialCycleState B N0) a i
      (SelectedCandidateConstruction.graph n) n
      (SelectedCycleResidualBounds.bandBasePressure B n) J
    have hg := pressure_pullback_germ ha i hp (cartesianChartDomain_open qbig n ha i)
      (he ▸ uncutPrefix_eqOn (H.pressure n hn a ha i) (J+1)) hz.1 hi hi.2.1
    exact hg
  · intro w ht hq hout
    exact HE.prefix_exterior J ht hq hout

end NavierStokes.SelectedPhysicalPrefixFields
