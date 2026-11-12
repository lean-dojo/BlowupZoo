/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Initialization.MovingMean

/-!
# The common window and the chosen primary family

The primary pulses of Proposition 9.5 are placed on one window shared by all bands: each stage
`n` sees the levels from `max 1 (n - 2)` to `n + 2`, one common covering index and the label grids
of those levels. On that window the primary family is fixed once: the prepared geometry and
covariance data, the native fields and pressure, the source pair, the pulse coordinates, the
common amplitude, the spatial mask, the rank data, the tangent covariance and the physical
charts of each label.

## Main definitions

* `CommonWindow.levels`, `CommonWindow.index`, `CommonWindow.labels`: the levels, covering
  index and labels of a stage.
* `SelectedPrimary.Choice`, `SelectedPrimary.choice`: the prepared geometry with its zero-order
  covariance bounds, and a fixed choice of it.
* `SelectedPrimary.commonAmplitude`: the sum over torus copies of the cut velocity.
* `SelectedPrimary.rankData`: the normalized rank data on the rank patch.
* `SelectedPrimary.chartGeometry`: the cover geometry of a label seen from a stage.

## Main results

* `SelectedPrimary.covariance_bounds`: the prepared covariance has the zero-order bounds of the
  choice.
* `SelectedPrimary.commonAmplitude_eq_source`: on the carrier the common amplitude is the source
  amplitude.
* `SelectedPrimary.rawVelocity_jets`, `SelectedPrimary.rawPressure_jets`: the raw fields have
  native jets.
* `SelectedPrimary.physical_covariance_factor`: the physical covariance factor in similarity
  variables.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.3: the common index `i0` of (6.17) for bands that differ by at most four;
  Proposition 9.5: the primary family of the initialization.
-/

noncomputable section

namespace NavierStokes.CorrectionInitialization

open Set Filter MeasureTheory CorrectionState MovingMomentBounds
open scoped BigOperators ContDiff Topology InnerProductSpace

namespace CommonWindow

open Set Function

/-- The levels that share the common window with stage `n`: `n` and the bands from
`max 1 (n - 2)` to `n + 2`. -/
noncomputable def levels (n : ℕ) : Finset ℕ :=
  insert n (Finset.Icc (max 1 (n - 2)) (n + 2))

/-- Stage `n` is one of its own levels. -/
theorem self_mem (n : ℕ) : n ∈ levels n := Finset.mem_insert_self _ _

/-- The levels of a stage are nonempty. -/
private theorem levels_nonempty (n : ℕ) : (levels n).Nonempty := ⟨n, self_mem n⟩

/-- Any two levels of a stage differ by at most 4. -/
theorem distance {n m : ℕ} (hm : m ∈ levels n) : n ≤ m + 4 ∧ m ≤ n + 4 := by
  rcases Finset.mem_insert.mp hm with rfl | hm
  · omega
  · have he := Finset.mem_Icc.mp hm
    omega

/-- The common index of stage `n`: the smallest native index over its levels. -/
noncomputable def index (h : ℝ) (n : ℕ) : ℕ :=
  ((levels n).image (ChartScales.nativeIndex h)).min' ((levels_nonempty n).image _)

/-- The common index is at most the native index of every level. -/
theorem index_le {h : ℝ} {n m : ℕ} (hm : m ∈ levels n) : index h n ≤
    ChartScales.nativeIndex h m := by
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)

/-- The common index is at most the native index of the stage itself. -/
theorem index_le_native (h : ℝ) (n : ℕ) : index h n ≤ ChartScales.nativeIndex h n :=
  index_le (self_mem n)

/-- The index gap: the native slot gap plus the native index at band 0. -/
noncomputable def gap (h : ℝ) : ℕ := SlotColoring.nativeGap h + ChartScales.nativeIndex h 0

/-- The native index exceeds the common index by at most the gap. -/
theorem native_le_index_add (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    ChartScales.nativeIndex h n ≤ index h n + gap h := by
  by_cases hn : 1 ≤ n
  · obtain ⟨m, hm, he⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((levels n).image (ChartScales.nativeIndex h)) ((levels_nonempty n).image _))
    have hd := distance hm
    have hm1 : 1 ≤ m := by
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hn
      · exact (le_max_left _ _).trans (Finset.mem_Icc.mp hm).1
    have hg := (SlotColoring.nativeIndex_gap h hh hn hm1 hd.1 hd.2).1
    change ChartScales.nativeIndex h m = index h n at he
    change ChartScales.nativeIndex h n ≤
        ChartScales.nativeIndex h m + SlotColoring.nativeGap h at hg
    rw [he] at hg
    exact hg.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  · have hn0 : n = 0 := by omega
    subst n
    dsimp [gap]
    omega

/-- The native index minus the common index is at most the gap. -/
theorem gap_le (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    ChartScales.nativeIndex h n - index h n ≤ gap h :=
  Nat.sub_le_iff_le_add'.mpr (native_le_index_add h hh n)

/-- The grid radius in direction `j` at level `m`, enough to cover the box of size `M`. -/
noncomputable def gridRadius (D M : ℝ) (m : ℕ) (j : Fin 3) : ℤ :=
  ⌈M / SlotColoring.width D j m + 2⌉

/-- The grid points of level `m` inside the grid radius. -/
noncomputable def grids (D M : ℝ) (m : ℕ) : Finset SlotColoring.Grid :=
  Fintype.piFinset (fun j ↦ Finset.Icc (-gridRadius D M m j) (gridRadius D M m j))

/-- The labels of stage `n`: a level paired with a grid point of that level. -/
noncomputable def labels (D M : ℝ) (n : ℕ) : Finset (ℕ × SlotColoring.Grid) :=
  (levels n).biUnion (fun m ↦ (grids D M m).image (fun k ↦ (m, k)))

/-- A point of the box of size `M` that lies in the physical box of `(m, k)` has `k` in
the grids of level `m`. -/
theorem grid_mem_of_box {D M : ℝ} {m : ℕ} (hm : 1 ≤ m) {k : SlotColoring.Grid}
    {x : SlotColoring.Position} (hM : ∀ j, |x j| ≤ M)
    (hx : x ∈ SlotColoring.physicalBox D (m, k, false)) : k ∈ grids D M m := by
  apply Fintype.mem_piFinset.mpr
  intro j
  have hw := SlotColoring.width_pos D j hm
  have hb := hx j
  have ha : |SlotColoring.width D j m * (k j : ℝ)| ≤ M + 2 * SlotColoring.width D j m := by grind
  rw [abs_mul, abs_of_pos hw] at ha
  have hk : |(k j : ℝ)| ≤ M / SlotColoring.width D j m + 2 := by
    calc
      _ ≤ (M + 2 * SlotColoring.width D j m) / SlotColoring.width D j m :=
        (le_div_iff₀ hw).mpr (by nlinarith [ha])
      _ = M / SlotColoring.width D j m + 2 := by field_simp
  have hc : |(k j : ℝ)| ≤ (gridRadius D M m j : ℝ) := hk.trans (Int.le_ceil _)
  have hlo : -gridRadius D M m j ≤ k j := by exact_mod_cast (abs_le.mp hc).1
  have hhi : k j ≤ gridRadius D M m j := by exact_mod_cast (abs_le.mp hc).2
  exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩

/-- Every label whose closed mask support meets the bounded chart is in the explicit finite
family: its level is within 2 of the stage and its grid point lies in the grid radius. -/
theorem active_label_mem {D M q : ℝ} {n : ℕ} {l : SlotColoring.Label}
    (hq : 0 < q) (hlo : ChartScales.Q n / 2 ≤ q) (hhi : q ≤ 2 * ChartScales.Q n)
    (hl : 1 ≤ l.1) {x : SlotColoring.Position} (hM : ∀ j, |x j| ≤ M)
    (hs : (q, x) ∈ PhysicalWaveSum.labelRegion D l) : (l.1, l.2.1) ∈ labels D M n := by
  have hn := PhysicalWaveSum.logCoordinate_in_band hq hlo hhi
  have hm := PhysicalWaveSum.logCoordinate_in_band hq
    (PhysicalWaveSum.labelRegion_band hs).1 (PhysicalWaveSum.labelRegion_band hs).2
  have hnm : n ≤ l.1 + 2 := by exact_mod_cast (by linarith [hn.1, hm.2] : (n : ℝ) ≤ l.1 + 2)
  have hmn : l.1 ≤ n + 2 := by exact_mod_cast (by linarith [hm.1, hn.2] : (l.1 : ℝ) ≤ n + 2)
  have hlev : l.1 ∈ levels n :=
    Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨max_le hl (by omega), hmn⟩)
  apply Finset.mem_biUnion.mpr
  refine ⟨l.1, hlev, Finset.mem_image.mpr ⟨l.2.1, ?_, rfl⟩⟩
  apply grid_mem_of_box hl hM
  exact SquaredPartition.physicalSlowMask_tsupport_subset_physicalBox D hl l.2.1 false hs.2

/-- The common index and gap satisfy the index bounds of the common context. -/
theorem indexBounds (h : ℝ) (hh : 0 ≤ h) :
    CommonBaseContext.IndexBounds h (index h) (gap h) :=
  ⟨index_le_native h, gap_le h hh⟩

end CommonWindow

namespace SelectedPrimary

open Set Function
open scoped ContDiff Topology

/-- The slow profile chosen in the base construction. -/
abbrev profile := AnnularSlowBase.fixedProfile
/-- The outgoing data of the chosen profile. -/
abbrev outgoing := profile.outgoing
/-- The nominal data of the chosen profile. -/
abbrev nominal := profile.nominal
/-- The similarity exponent `h` of the chosen profile. -/
abbrev h := outgoing.data.h
/-- The cone certificate of the chosen profile. -/
abbrev certificate := profile.certificate
/-- The modulation of the chosen profile. -/
abbrev modulation := profile.modulation

/-- The radial direction of the auxiliary torus. -/
noncomputable def radialVector : Plane := TorusInverse.vector .radial
/-- The temporal direction of the auxiliary torus. -/
noncomputable def temporalVector : Plane := TorusInverse.vector .temporal

/-- The radial and temporal directions are independent. -/
theorem vectors_det : radialVector.1 * temporalVector.2 - radialVector.2 * temporalVector.1 ≠
    0 := by
  dsimp [radialVector, temporalVector, TorusInverse.vector]
  nlinarith [sq_nonneg (Real.sqrt 2 - 1)]

/-- The slot system on the auxiliary torus built from the two directions. -/
noncomputable def slots :
    PartitionedCovariance.SlotSystem (CoordinateAlgebra.D h) h radialVector temporalVector :=
  PartitionedCovariance.constructedSlotSystem (CoordinateAlgebra.D h) h outgoing.data.h_pos.le
      radialVector temporalVector

/-- The upper radius: twice the right end of the active cone. -/
noncomputable def upper : ℝ := 2 * NominalConeAssembly.activeRight nominal

/-- A prepared primary geometry with constants for which its covariance has the zero-order
bounds on the positive part of the reference set. -/
structure Choice (B N0 : ℕ) where
  /-- The prepared primary geometry and covariance. -/
  prepared : PrimaryGeometryAssembly.Prepared certificate modulation upper B slots.radius N0
  /-- A lower bound for the determinant of the normalized covariance. -/
  detGap : ℝ
  /-- An upper bound for the entries of the normalized covariance. -/
  entryBound : ℝ
  /-- The constant in the lower bound of the covariance weights. -/
  inverseLower : ℝ
  /-- The common determinant gap is positive. -/
  detGap_pos : 0 < detGap
  /-- The common matrix-entry bound is at least one. -/
  entryBound_ge_one : 1 ≤ entryBound
  /-- The common lower weight coefficient is positive. -/
  inverseLower_pos : 0 < inverseLower
  /-- Every primary covariance on the positive reference domain meets these bounds. -/
  covariance : ∀ (L : PrimaryGeometryAssembly.Index nominal prepared.N) (p : PhaseCalculus.Slow),
    p ∈ PositiveRepresentatives.positivePart (AlignedProfileSpectralCone.referenceSet nominal) →
    p ∈ (PrimaryGeometryAssembly.domain nominal prepared.N).carrier L →
    PrimaryCovarianceBounds.ZeroOrderBounds (Real.sqrt (ChartScales.S (BaseChartJets.cellBand L)))
      detGap entryBound inverseLower (PrimaryTargetBounds.movingWeight nominal p)
      (PrimaryTargetBounds.preparedCovariance certificate modulation prepared radialVector
          temporalVector L p)
      (fun j ↦ PrimaryTargetBounds.leadingTarget modulation p j)

/-- A choice of geometry and covariance data exists for every `B` and `N0`. -/
theorem choice_nonempty (B N0 : ℕ) : Nonempty (Choice B N0) := by
  obtain ⟨a, dg, eb, il, hdg, heb, hil, hb⟩ := PrimaryTargetBounds.exists_constructed_bounds
    certificate modulation profile.fullTrueCone upper B slots.radius slots.radius_pos
    (le_max_left _ _) N0 radialVector temporalVector vectors_det
  exact ⟨⟨a, dg, eb, il, hdg, heb, hil, hb⟩⟩

/-- The chosen geometry and covariance data. -/
noncomputable def choice (B N0 : ℕ) : Choice B N0 := Classical.choice (choice_nonempty B N0)

/-- The primary labels of the chosen construction. -/
abbrev Label (B N0 : ℕ) := PrimaryGeometryAssembly.Index nominal (choice B N0).prepared.N

/-- The phase constructions of the two columns. -/
noncomputable def phases (B N0 : ℕ) : Fin 2 →
    PrimaryPulseBounds.PhaseConstruction
        (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N) :=
  PrimaryGeometryAssembly.construction certificate modulation (choice B N0).prepared
      slots.radius_pos

/-- The prepared covariance of each primary label. -/
noncomputable def covariance (B N0 : ℕ) : Label B N0 → PhaseCalculus.Slow → Mat2 :=
  PrimaryTargetBounds.preparedCovariance certificate modulation (choice B N0).prepared radialVector
      temporalVector

/-- The prefactor of the primary covariance of label `L`: the native prefactor times
the time coefficient and the slot length of its band. -/
noncomputable def prefactor {B N0 : ℕ} (_j : Fin 2) (L : Label B N0) : ℝ :=
  PartitionedCovariance.nativePrefactor radialVector temporalVector slots.radius *
    ChartScales.timeCoefficient h (BaseChartJets.cellBand L) *
      ChartScales.slotLength slots.radius h (BaseChartJets.cellBand L)

/-- The prepared covariance is the primary covariance integral with this prefactor. -/
theorem covariance_eq_integral (B N0 : ℕ) : covariance B N0 =
    PrimaryPulseBounds.primaryCovariance prefactor
      (fun j ↦ (phases B N0 j).frame) (fun j ↦ (phases B N0 j).lam)
      (fun j ↦ (phases B N0 j).u) (fun j ↦ (phases B N0 j).L) := by rfl

/-- The physical source and every primary phase use exactly the same
profile, repaired coefficients, and Borel scale sequence. -/
theorem phase_frequency (B N0 : ℕ) (j : Fin 2) (L : Label B N0) :
    (phases B N0 j).phase.F L = PrimaryGeometryAssembly.frequency certificate modulation upper B
      (BaseChartJets.cellBand L) := rfl

/-- The axial slow phase of each primary label is the axial slow base. -/
theorem phase_axial (B N0 : ℕ) (j : Fin 2) (L : Label B N0) :
    (phases B N0 j).phase.G L = PrimaryGeometryAssembly.axial certificate modulation upper B
      (BaseChartJets.cellBand L) := rfl

/-- The prepared threshold is at least `N0`. -/
theorem threshold (B N0 : ℕ) : N0 ≤ (choice B N0).prepared.N := (choice B N0).prepared.threshold

/-- On the positive part of the reference set, the prepared covariance has the zero-order
bounds of the choice. -/
theorem covariance_bounds (B N0 : ℕ) (L : Label B N0) (p : PhaseCalculus.Slow)
    (hp : p ∈ PositiveRepresentatives.positivePart
      (AlignedProfileSpectralCone.referenceSet nominal))
    (hL : p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L) :
    PrimaryCovarianceBounds.ZeroOrderBounds (Real.sqrt (ChartScales.S (BaseChartJets.cellBand L)))
      (choice B N0).detGap (choice B N0).entryBound (choice B N0).inverseLower
      (PrimaryTargetBounds.movingWeight nominal p) (covariance B N0 L p)
      (fun j ↦ PrimaryTargetBounds.leadingTarget modulation p j) :=
  (choice B N0).covariance L p hp hL

section NativeFields

variable {B N0 : ℕ}

/-- The physical position of a slow point in the chart of the label's band. -/
noncomputable def position (L : Label B N0) (p : PhaseCalculus.Slow) : SlotColoring.Position :=
  ![Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)) * p.1,
    ChartScales.Q (BaseChartJets.cellBand L) ^ (CoordinateAlgebra.D h) * p.2.1,
    ChartScales.Q (BaseChartJets.cellBand L) * p.2.2]

/-- The similarity scale of a slow point in the chart of the label's band. -/
noncomputable def similarityScale (L : Label B N0) (p : PhaseCalculus.Slow) : ℝ :=
  ChartScales.Q (BaseChartJets.cellBand L) *
    SimilarityCoordinates.coordinateQ (2 * h) (p.2.2, p.2.1)

/-- The spatial mask of label `L` at a slow point. -/
noncomputable def spatialMask (L : Label B N0) (p : PhaseCalculus.Slow) : ℝ :=
  PartitionedCovariance.mask (CoordinateAlgebra.D h) (PrimaryGeometryAssembly.label nominal L)
    (similarityScale L p) (position L p)

/-- The pulse coordinates: the slow point and the clock rescaled by the pulse length. -/
noncomputable def pulseCoordinates (L : Label B N0) (x : PhaseCalculus.Slow × Plane) :
    PhaseCalculus.Slow × ℝ :=
  (x.1, x.2.2 / (phases B N0 0).L L)

/-- The raw velocity of column `j`: the partitioned amplitude times the normalized pulse. -/
noncomputable def rawVelocity (j : Fin 2) (L : Label B N0)
    (x : PhaseCalculus.Slow × Plane) : ℝ^3 :=
  PartitionedCovariance.amplitude (ChartScales.epsilon h (BaseChartJets.cellBand L))
    (spatialMask L x.1 * PartitionedCovariance.cutoff slots.radius x.2.1)
    (covariance B N0 L x.1) (fun k ↦ PrimaryTargetBounds.leadingTarget modulation x.1 k) j •
    PrimaryPulseBounds.normalizedPulse ((phases B N0 j).frame L) ((phases B N0 j).lam L)
      ((phases B N0 j).u L) ((phases B N0 j).L L) (pulseCoordinates L x)

/-- The Gaussian of the pulse clock. -/
noncomputable def gaussian (L : Label B N0) (x : PhaseCalculus.Slow × Plane) : ℝ :=
  GaussianTailFlat.profile (pulseCoordinates L x).2

/-- The raw velocity cut by the Gaussian. -/
noncomputable def cutVelocity (j : Fin 2) (L : Label B N0)
    (x : PhaseCalculus.Slow × Plane) : ℝ^3 :=
  gaussian L x • rawVelocity j L x

/-- The phase point of a native point: the slow point and the clock. -/
noncomputable def phasePoint (_L : Label B N0) (x : PhaseCalculus.Slow × Plane) :
    PhaseCalculus.Slow × ℝ := (x.1, x.2.2)

/-- The raw pressure: the projected pressure of the raw velocity. -/
noncomputable def rawPressure (j : Fin 2) (L : Label B N0) :
    PhaseCalculus.Slow × Plane → ℂ :=
  ParticularWaveBounds.projectedPressure (ChartScales.carrier h (BaseChartJets.cellBand L))
    (fun x ↦ (phases B N0 j).phase.normal L (phasePoint L x))
    (fun x ↦ (phases B N0 j).phase.velocity L (phasePoint L x))
    (rawVelocity j L)
    (fun x ↦ PrimaryCopyBridge.baseOperator ((phases B N0 j).phase.F L x.1)
      ((phases B N0 j).phase.shear L (phasePoint L x)) (rawVelocity j L x))
    (fun _ ↦ 0)

/-- The cover geometry of label `L`: the transverse chart composed with the slot chart. -/
noncomputable def geometry (j : Fin 2) (L : Label B N0) : CommonCoverSolve.Geometry where
  gap := ChartScales.nativeIndex h (BaseChartJets.cellBand L)
  basis := (TorusAverages.transverseChart (ChartScales.timeCoefficient h (BaseChartJets.cellBand L))
    (ChartScales.timeCoefficient_pos h (BaseChartJets.cellBand L)).ne').trans
      (TorusAverages.slotChart radialVector temporalVector vectors_det)
  center := PartitionedCovariance.slotCenter h
    (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j) -
      slots.radius • temporalVector

/-- The clock window of label `L`, the slot times the pulse length. -/
noncomputable def clockWindow (L : Label B N0) : PeriodicPhaseAssembly.ClockWindow where
  lower := (-slots.radius, 0)
  upper := (slots.radius, (phases B N0 0).L L)
  padding := min slots.radius ((phases B N0 0).L L) / 16
  padding_pos := div_pos (lt_min slots.radius_pos ((phases B N0 0).L_pos L)) (by norm_num)

/-- The periodic phase of column `j` in the periodic clock. -/
noncomputable def periodicPhase (j : Fin 2) (L : Label B N0)
    (p : PhaseCalculus.Slow) (Y : Plane) : ℝ :=
  (phases B N0 j).phase.pz L / (phases B N0 j).phase.epsilon L * p.2.1 +
    (phases B N0 j).phase.x0 L * p.1 -
      PeriodicPhaseAssembly.periodicClock (geometry j L) (clockWindow L).cutoff Y *
        ((phases B N0 j).phase.p L * (phases B N0 j).phase.F L p +
          (phases B N0 j).phase.pz L * (phases B N0 j).phase.G L p)

/-- Both signs use the identical physical slot length. -/
theorem length_sign (j : Fin 2) (L : Label B N0) :
    (phases B N0 j).L L = (phases B N0 0).L L := rfl

end NativeFields

section NativePair

variable {B N0 : ℕ}

/-- The source pair of label `L` at a slow point of its carrier. -/
noncomputable def sourcePair (L : Label B N0) (p : PhaseCalculus.Slow)
    (hp : p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L) :
    PrimaryFieldAssembly.SourcePair PhaseCalculus.Slow slots
        (PrimaryGeometryAssembly.label nominal L) where
  domain := (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L
  point := p
  point_mem := hp
  frame j := (phases B N0 j).frame L
  lam j := (phases B N0 j).lam L
  rate j := (phases B N0 j).u L
  length j := (phases B N0 j).L L
  length_pos j := (phases B N0 j).L_pos L
  coefficient_continuous j := by
    let a := (choice B N0).prepared
    exact PrimaryTargetBounds.coefficient_continuous
      (PrimaryGeometryAssembly.family certificate modulation a j) outgoing.data.h_pos.le
          slots.radius_pos
      a.one_le_M a.u_pos a.u_le a.length_bound a.slot_bound
      (fun L ↦ a.large (BaseChartJets.cellBand L) L.property) L
  kinematics j := by
    let a := (choice B N0).prepared
    exact (PrimaryGeometryAssembly.family certificate modulation a j).kinematics
      outgoing.data.h_pos.le slots.radius_pos
      (by simpa only [abs_of_pos a.u_pos] using a.u_le) a.length_bound a.slot_bound L
      (a.large (BaseChartJets.cellBand L) L.property) hp
  stretch _ := ChartScales.timeCoefficient h (BaseChartJets.cellBand L)
  stretch_pos _ := ChartScales.timeCoefficient_pos h (BaseChartJets.cellBand L)
  fits _ := le_rfl
  mode j := PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared j L
  mode_ne j :=
      PrimaryGeometryAssembly.angularMode_ne_zero certificate modulation (choice B N0).prepared j L
  phase j Y := ChartScales.carrier h (BaseChartJets.cellBand L) * periodicPhase j L p Y

/-- The pair used by the physical partition is the same primary ODE pair
whose integral matrix was bounded above. -/
theorem sourcePair_matrix (L : Label B N0) (p : PhaseCalculus.Slow)
    (hp : p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L) :
    (sourcePair L p hp).sourceMatrix = covariance B N0 L p := by rfl

end NativePair

section Coordinates

variable {B N0 : ℕ}

/-- The slot coordinates of torus copy `k` before the time stretch. -/
noncomputable def unstretchedCoordinates (j : Fin 2) (L : Label B N0)
    (k : TorusInverse.Frequency) (Y : Plane) : Plane :=
  (TorusAverages.slotChart radialVector temporalVector vectors_det).symm
    (CommonCoverSolve.coverPower (ChartScales.nativeIndex h (BaseChartJets.cellBand L)) Y -
      PartitionedCovariance.slotCenter h
        (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j) -
      TorusAverages.latticePoint k)

/-- The cover coordinates of copy `k` are the unstretched coordinates with the clock
rescaled by the time coefficient. -/
private theorem coordinates_eq (j : Fin 2) (L : Label B N0) (k : TorusInverse.Frequency)
    (Y : Plane) :
    (geometry j L).coordinates k Y =
      ((unstretchedCoordinates j L k Y).1,
        ((unstretchedCoordinates j L k Y).2 + slots.radius) /
          ChartScales.timeCoefficient h (BaseChartJets.cellBand L)) := by
  let z := unstretchedCoordinates j L k Y
  have hz : (TorusAverages.slotChart radialVector temporalVector vectors_det) z =
      CommonCoverSolve.coverPower (ChartScales.nativeIndex h (BaseChartJets.cellBand L)) Y -
        PartitionedCovariance.slotCenter h
          (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j) -
        TorusAverages.latticePoint k := ContinuousLinearEquiv.apply_symm_apply _ _
  apply (geometry j L).basis.injective
  rw [show (geometry j L).basis ((geometry j L).coordinates k Y) =
    CommonCoverSolve.coverPower (geometry j L).gap Y - (geometry j L).center -
        TorusAverages.latticePoint k from
      ContinuousLinearEquiv.apply_symm_apply _ _]
  change _ = (TorusAverages.slotChart radialVector temporalVector vectors_det)
    ((TorusAverages.transverseChart (ChartScales.timeCoefficient h (BaseChartJets.cellBand L))
      (ChartScales.timeCoefficient_pos h _).ne') (z.1, (z.2 + slots.radius) / _))
  rw [TorusAverages.transverseChart_apply]
  rw [mul_div_cancel₀ _ (ChartScales.timeCoefficient_pos h _).ne']
  have he : (z.1, z.2 + slots.radius) = z + (0, slots.radius) := by ext <;> simp
  rw [he, map_add, hz, TorusAverages.slotChart_apply]
  simp only [zero_smul, zero_add]
  dsimp only [geometry]
  abel

end Coordinates

section AmplitudeIdentity

variable {B N0 : ℕ}

/-- The common amplitude: the sum over torus copies of the cut velocity. -/
noncomputable def commonAmplitude (j : Fin 2) (L : Label B N0)
    (p : PhaseCalculus.Slow) (Y : Plane) : HarmonicCalculus.ComplexVector :=
  ∑' k :
      TorusInverse.Frequency,
      CurlClassBounds.complexify (cutVelocity j L (p, (geometry j L).coordinates k Y))

/-- The cut velocity is the local primary profile of the pulse. -/
private theorem cutVelocity_eq_localProfile (j : Fin 2) (L : Label B N0)
    (p : PhaseCalculus.Slow) (z : Plane) :
    cutVelocity j L (p, z) =
      PartitionedCovariance.amplitude (ChartScales.epsilon h (BaseChartJets.cellBand L))
        (spatialMask L p) (covariance B N0 L p)
            (fun k ↦ PrimaryTargetBounds.leadingTarget modulation p k) j •
      PrimaryPulseBounds.localPrimaryProfile ((phases B N0 j).frame L) ((phases B N0 j).lam L)
        ((phases B N0 j).u L) ((phases B N0 j).L L) slots.radius p z := by
  ext i
  simp only [cutVelocity, gaussian, rawVelocity, pulseCoordinates,
      PrimaryPulseBounds.localPrimaryProfile, PrimaryPulseBounds.cutoffPulse, length_sign,
      PiLp.smul_apply, smul_eq_mul, PartitionedCovariance.amplitude]
  ring

/-- On the carrier, the native coefficient is the source amplitude at the stretched
point. -/
private theorem nativeCoefficient_eq (j : Fin 2) (L : Label B N0) (p : PhaseCalculus.Slow)
    (hp : p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (Z : Plane) :
    (sourcePair L p hp).nativeCoefficient vectors_det 1
        (ChartScales.epsilon h (BaseChartJets.cellBand L))
      (fun k ↦ PrimaryTargetBounds.leadingTarget modulation p k) (similarityScale L p)
          (position L p) j Z =
      CurlClassBounds.complexify (cutVelocity j L (p,
        let z := (TorusAverages.slotChart radialVector temporalVector vectors_det).symm
          (Z - PartitionedCovariance.slotCenter h
            (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j))
        (z.1, (z.2 + slots.radius) /
            ChartScales.timeCoefficient h (BaseChartJets.cellBand L)))) := by
  unfold PrimaryFieldAssembly.SourcePair.nativeCoefficient
  rw [sourcePair_matrix, cutVelocity_eq_localProfile]
  funext i
  simp only [ spatialMask, PrimaryFieldAssembly.SourcePair.nativeSource, sourcePair,
    TorusAverages.nativeField, TorusAverages.transverseStretch, CurlClassBounds.complexify_apply,
        PiLp.smul_apply, smul_eq_mul, one_mul]

/-- On the carrier, the common amplitude is the source amplitude of the pair. -/
theorem commonAmplitude_eq_source (j : Fin 2) (L : Label B N0) (p : PhaseCalculus.Slow)
    (hp : p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (Y : Plane) :
    commonAmplitude j L p Y =
      (sourcePair L p hp).slotAmplitude vectors_det 1
          (ChartScales.epsilon h (BaseChartJets.cellBand L))
        (fun k ↦ PrimaryTargetBounds.leadingTarget modulation p k) (similarityScale L p)
            (position L p) j Y := by
  unfold commonAmplitude PrimaryFieldAssembly.SourcePair.slotAmplitude TorusAverages.periodize
  rw [← (Equiv.neg TorusInverse.Frequency).tsum_eq]
  apply tsum_congr
  intro k
  rw [nativeCoefficient_eq, coordinates_eq]
  have he : CommonCoverSolve.coverPower (ChartScales.nativeIndex h (BaseChartJets.cellBand L)) Y -
        PartitionedCovariance.slotCenter h
            (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j) -
        TorusAverages.latticePoint (-k) =
      TorusAverages.latticePoint k +
          ((SlotGeometry.cover ^ SlotColoring.nativeIndex h
            (PrimaryGeometryAssembly.label nominal L).1) Y) -
        PartitionedCovariance.slotCenter h
            (PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal L) j) := by
    have hneg : TorusAverages.latticePoint (-k) = -TorusAverages.latticePoint k := by
      ext <;> simp [TorusAverages.latticePoint]
    rw [CommonCoverSolve.coverPower_apply, hneg]
    dsimp only [ChartScales.nativeIndex, BaseChartJets.cellBand, PrimaryGeometryAssembly.label]
    abel
  simp only [unstretchedCoordinates, Equiv.neg_apply, he]

end AmplitudeIdentity

/-- The common context of the initialization at the common index. -/
noncomputable def commonContext (B : ℕ) : CorrectionState.Context LocalSignedRequest.Point :=
  CommonBaseContext.context certificate modulation upper B (CommonWindow.index h)

/-- The common radial gauge at the common index. -/
noncomputable def commonGauge : VariableGaugeMean.GaugeData Plane where
  radial := CommonBaseContext.reconstruction h (CommonWindow.index h)
    (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)
    (PrimaryTargetBounds.radii_ordered nominal)
  length _ := VariableGaugeMean.qLength (2 * h)

/-- The common gauge length is `qLength (2 h)` at every stage. -/
@[simp] theorem commonGauge_length (n : ℕ) :
    commonGauge.length n = VariableGaugeMean.qLength (2 * h) := rfl

section Mask

variable {B N0 : ℕ}

/-- Normalizing the physical position recovers the slow point. -/
private theorem position_normalized (L : Label B N0) (p : PhaseCalculus.Slow) :
    PrimaryRepresentatives.normalizedSlow (CoordinateAlgebra.D h) (BaseChartJets.cellBand L)
      (position L p) = p := by
  have hq := (ChartScales.Q_pos (BaseChartJets.cellBand L)).ne'
  have hqd :=
      (Real.rpow_pos_of_pos (ChartScales.Q_pos (BaseChartJets.cellBand L))
        (CoordinateAlgebra.D h)).ne'
  have hqs := (Real.sqrt_pos.mpr (ChartScales.Q_pos (BaseChartJets.cellBand L))).ne'
  ext <;> simp only [PrimaryRepresentatives.normalizedSlow, PrimaryRepresentatives.slow,
    SquaredPartition.slowCoordinates, position, Fin.isValue, Matrix.cons_val_zero,
    SlotColoring.axisExponent, one_div, Matrix.cons_val_one, ne_eq, hqd, not_false_eq_true,
    mul_div_cancel_left₀, Matrix.cons_val, Real.rpow_one, hq, Prod.mk.eta]
  rw [show ChartScales.Q (BaseChartJets.cellBand L) ^ (2 : ℝ)⁻¹ =
    Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)) by rw [Real.sqrt_eq_rpow]; norm_num]
  exact mul_div_cancel_left₀ _ hqs

/-- The spatial mask is the native mask of the label's band. -/
theorem spatialMask_eq (L : Label B N0) (p : PhaseCalculus.Slow) :
    spatialMask L p =
      SquaredPartition.dyadicProfile (SimilarityCoordinates.coordinateQ (2 * h) (p.2.2, p.2.1)) *
        PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand L)
          (PrimaryGeometryAssembly.label nominal L).2 p := by
  unfold spatialMask
  rw [PrimaryRepresentatives.physicalMask_nativeMask]
  change SquaredPartition.dyadicMask (BaseChartJets.cellBand L : ℤ) (similarityScale L p) *
    PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand L) _
      (PrimaryRepresentatives.normalizedSlow _ (BaseChartJets.cellBand L) (position L p)) = _
  rw [position_normalized]
  congr 1
  unfold SquaredPartition.dyadicMask similarityScale
  rw [SquaredPartition.integerQ_nat]
  exact congrArg SquaredPartition.dyadicProfile (mul_div_cancel_left₀ _ (ChartScales.Q_pos _).ne')

/-- Where the spatial mask is nonzero, the point is in the support of the native mask. -/
theorem spatialMask_native_support (L : Label B N0) (p : PhaseCalculus.Slow)
    (hm : spatialMask L p ≠ 0) :
    p ∈ tsupport (PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand L)
      (PrimaryGeometryAssembly.label nominal L).2) := by
  rw [spatialMask_eq] at hm
  exact subset_closure (right_ne_zero_of_mul hm)

/-- Where the spatial mask is nonzero, the similarity coordinate lies in `(1/2, 2)`. -/
theorem spatialMask_q_range (L : Label B N0) (p : PhaseCalculus.Slow)
    (hm : spatialMask L p ≠ 0) :
    SimilarityCoordinates.coordinateQ (2 * h) (p.2.2, p.2.1) ∈ Ioo (1 / 2 : ℝ) 2 := by
  rw [spatialMask_eq] at hm
  have hs : SimilarityCoordinates.coordinateQ (2 * h) (p.2.2, p.2.1) ∈
      Function.support SquaredPartition.dyadicProfile := left_ne_zero_of_mul hm
  simpa only [SquaredPartition.dyadicProfile_support] using hs

/-- For positive time, a point where the spatial mask is nonzero lies in the label's
carrier. -/
theorem spatialMask_carrier (L : Label B N0) {p : PhaseCalculus.Slow}
    (hT : 0 < p.2.2) (hm : spatialMask L p ≠ 0) :
    p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L :=
  PrimaryGeometryAssembly.native_support_in_carrier nominal L
    ⟨spatialMask_native_support L p hm, hT⟩

/-- For positive time and radius, a point where the spatial mask is nonzero lies in the
positive part of the reference set. -/
theorem spatialMask_reference (L : Label B N0) {p : PhaseCalculus.Slow}
    (hT : 0 < p.2.2) (hR : 0 ≤ p.1)
    (hX : (BaseChartJets.normalizedCoordinates h p).2.1 ∈
      Icc (NominalConeAssembly.activeLeft nominal) (NominalConeAssembly.activeRight nominal))
    (hm : spatialMask L p ≠ 0) :
    p ∈ PositiveRepresentatives.positivePart (AlignedProfileSpectralCone.referenceSet nominal) := by
  refine ⟨subset_closure ?_, hT⟩
  have hs :=
      SimilarityCoordinates.coordinateQ_spec (show 0 < 2 * h by linarith [outgoing.data.h_pos])
    (show 2 * h < 1 by linarith [outgoing.data.h_lt_half]) (p := (p.2.2, p.2.1)) hT
  refine ⟨hR, hT.le, SimilarityCoordinates.coordinateQ (2 * h) (p.2.2, p.2.1),
    ⟨(spatialMask_q_range L p hm).1.le, (spatialMask_q_range L p hm).2.le⟩, hs.2, ?_⟩
  simpa only [BaseChartJets.normalizedCoordinates_eq, SimilarityHomogeneity.chartX,
    SimilarityCoordinates.coordinateX, SimilarityHomogeneity.chartQ, div_div] using hX

end Mask

/-- The inner radius of the rank patch. -/
noncomputable def rankInner : ℝ :=
  ReservedPatches.radialSupportLeft outgoing nominal.controls.radius .mean
/-- The outer radius of the rank patch. -/
noncomputable def rankOuter : ℝ :=
  ReservedPatches.radialSupportRight outgoing nominal.controls.radius .mean
/-- The amplitude of the rank patch. -/
noncomputable def rankAmplitude : ℝ :=
  ReservedPatches.radialAmplitude outgoing nominal.controls.radius 0

/-- The normalized rank data on the rank patch radii. -/
noncomputable def rankData : CorrectionState.RankData Plane :=
  RankStateBounds.normalizedData (2 * h) (CoordinateAlgebra.A h) rankAmplitude
    outgoing.data.core.lam rankInner rankOuter

/-- The inner rank radius is positive. -/
private theorem rankInner_pos : 0 < rankInner :=
  ReservedPatches.radialSupportLeft_pos outgoing nominal.controls.radius nominal.controls.radius_pos
      .mean

/-- The rank radii are ordered. -/
theorem rank_radii_ordered : rankInner < rankOuter :=
  (ReservedPatches.radial_support_margins outgoing nominal.controls.radius
      nominal.controls.radius_pos .mean).2.1

/-- The rank amplitude is positive. -/
theorem rankAmplitude_pos : 0 < rankAmplitude :=
  ReservedPatches.radialAmplitude_pos outgoing nominal.controls.radius 0

/-- The left active radius lies before the rank patch. -/
theorem active_left_before_rank : PrimaryTargetBounds.leftRadius nominal < rankInner := by
  have hc : 0 < ReservedPatches.leftClock outgoing .mean :=
    outgoing.data.core.holdStart_pos.trans (ReservedPatches.clock_inside_wait outgoing .mean).1
  have hX : NominalConeAssembly.activeLeft nominal <
      ReservedPatches.left outgoing nominal.controls.radius .mean := by
    calc
      _ < NominalProfile.Xi := NominalConeAssembly.activeLeft_lt_Xi nominal
      _ < nominal.controls.heatJoin := nominal.controls.Xi_lt_heatJoin nominal.separated
      _ < nominal.controls.radius := nominal.controls.heatJoin_lt_radius
      _ < ReservedPatches.left outgoing nominal.controls.radius .mean := by
        change nominal.controls.radius < nominal.controls.radius * Real.exp _
        exact lt_mul_of_one_lt_right nominal.controls.radius_pos (Real.one_lt_exp_iff.mpr hc)
  exact (Real.sqrt_lt_sqrt
      (mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos nominal).le)
    (mul_lt_mul_of_pos_left hX (by norm_num))).trans
      (ReservedPatches.radial_support_margins outgoing nominal.controls.radius
          nominal.controls.radius_pos .mean).1

/-- The rank patch lies before the right active radius. -/
theorem rank_before_active_right : rankOuter < PrimaryTargetBounds.rightRadius nominal := by
  have hc : ReservedPatches.rightClock outgoing .mean < OutgoingTail.tailEnd outgoing.data := by
    have hp : outgoing.data.core.pulseStart < outgoing.data.core.endpoint := by
      dsimp [OutgoingSchedule.Parameters.endpoint]
      linarith [outgoing.data.core.pulseLength_pos]
    have h1 := OutgoingTail.flattenEnd_gt_core outgoing.data
    have h2 := OutgoingTail.releaseStart_gt_flattenEnd outgoing.data
    have h3 := OutgoingTail.tailStart_gt_release outgoing.data
    have h4 := (ReservedPatches.clock_inside_wait outgoing .mean).2
    dsimp [OutgoingTail.tailEnd]
    linarith
  have hX : ReservedPatches.right outgoing nominal.controls.radius .mean <
      NominalConeAssembly.activeRight nominal :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hc) nominal.controls.radius_pos
  exact (ReservedPatches.radial_support_margins outgoing nominal.controls.radius
      nominal.controls.radius_pos .mean).2.2.trans
    (Real.sqrt_lt_sqrt
        (mul_nonneg (by norm_num)
          (ReservedPatches.right_pos outgoing nominal.controls.radius nominal.controls.radius_pos
          .mean).le)
      (mul_lt_mul_of_pos_left hX (by norm_num)))

/-- The rank data have the normalized parameters. -/
theorem rankData_parameters (U : Set Plane) :
    RankStateBounds.NormalizedParameters (2 * h) (CoordinateAlgebra.A h) rankAmplitude rankData U :=
  RankStateBounds.normalizedData_parameters _ _ _ _ _ _ _

/-- With a slow axial base and smooth debt, the rank patch has the rank geometry on the
standard region. -/
theorem rank_geometry (U : LocalSignedRequest.SlowRegion (2 * h)) (B : ℕ)
    (u : CorrectionState.State LocalSignedRequest.Point)
    (hdebt : ∀ n, ContDiffOn ℝ ∞ (CorrectionState.debt (commonContext B) u n) U.carrier) :
    LocalRankDefect.RankGeometry commonGauge rankData U.carrier (commonContext B) u := by
  have hsm := BaseRankPatch.rank_parameters_smooth outgoing nominal.controls.radius
  have hsub : U.carrier ⊆ {s : Plane | 0 < s.1} := U.time_pos
  refine {
    primitive_inner_pos := PrimaryTargetBounds.leftRadius_pos nominal
    exponent_pos := ChartScales.radialExponent_pos h outgoing.data.h_pos.le
    lambda_pos := outgoing.data.core.lam_pos
    inner_pos := rankInner_pos
    inner_lt_outer := rank_radii_ordered
    coefficient_ne := ?_
    length_pos := ?_
    velocity_ne := ?_
    coefficient_smooth := ?_
    length_smooth := ?_
    velocity_smooth := ?_
    debt_smooth := hdebt
    gauge_length_pos := ?_
    gauge_left := ?_
    gauge_right := ?_
    angular_model := ?_
    axial_model := ?_ }
  · intro _ x _
    exact (BaseRankPatch.rankCoefficient_pos outgoing nominal.controls.radius x).ne'
  · intro _ x hx
    exact BaseRankPatch.rankLength_pos outgoing.data.h_pos outgoing.data.h_lt_half (U.time_pos x hx)
  · intro _ x hx
    exact (BaseRankPatch.rankVelocity_pos outgoing.data.h_pos outgoing.data.h_lt_half
        (U.time_pos x hx)).ne'
  · intro _
    exact hsm.1.mono hsub
  · intro _
    exact hsm.2.1.mono hsub
  · intro _
    exact hsm.2.2.mono hsub
  · intro _ x hx
    exact BaseRankPatch.rankLength_pos outgoing.data.h_pos outgoing.data.h_lt_half (U.time_pos x hx)
  · intro n x hx
    exact mul_le_mul_of_nonneg_left active_left_before_rank.le
      (BaseRankPatch.rankLength_pos outgoing.data.h_pos outgoing.data.h_lt_half
          (U.time_pos x hx)).le
  · intro n x hx
    exact mul_le_mul_of_nonneg_left rank_before_active_right.le
      (BaseRankPatch.rankLength_pos outgoing.data.h_pos outgoing.data.h_lt_half
          (U.time_pos x hx)).le
  · intro n x hx R hR
    exact (BaseRankPatch.rank_fields certificate modulation upper B (ChartScales.Q n)
        (U.time_pos x hx) hR).1
  · intro n x hx R hR
    exact (BaseRankPatch.rank_fields certificate modulation upper B (ChartScales.Q n)
        (U.time_pos x hx) hR).2

section ChosenNativeBounds

open PhaseJetBounds PrimaryPulseBounds PrimaryCopyBounds

/-- The prepared native chart of the choice. -/
noncomputable def nativeChart (B N0 : ℕ) :=
  SelectedSignedGeometry.preparedChart certificate modulation (choice B N0).prepared
      slots.radius_pos

/-- The reference bounds of the native chart. -/
noncomputable def nativeReferenceBounds (B N0 : ℕ) :=
  (nativeChart B N0).referenceBounds profile.fullTrueCone slots.radius_pos radialVector
      temporalVector
    (choice B N0).detGap (choice B N0).entryBound (choice B N0).inverseLower
    (choice B N0).detGap_pos (choice B N0).entryBound_ge_one (choice B N0).inverseLower_pos
    (choice B N0).covariance

/-- The native primary velocity of column `j` before the native factors. -/
noncomputable def nativeBaseVelocity (B N0 : ℕ) (j : Fin 2) :
    Label B N0 → SelectedSignedGeometry.Native → ℝ^3 :=
  PrimaryCopyBounds.primaryVelocity (phases B N0) prefactor (nativeChart B N0).coordinate
    (fun L ↦ ChartScales.epsilon h (BaseChartJets.cellBand L))
    (nativeChart B N0).target (nativeChart B N0).mask j

/-- The native envelope of column `j`: the square root of the chart weight times the
pulse envelope. -/
noncomputable def nativeEnvelope (B N0 : ℕ) (j : Fin 2) : Label B N0 →
    SelectedSignedGeometry.Native → ℝ :=
  fun L x ↦ Real.sqrt ((nativeChart B N0).weight L x) *
    PrimaryCopyBounds.pulseEnvelope (phases B N0) (nativeChart B N0).coordinate j L x

/-- The native factors: the dyadic profile of the similarity coordinate times the slot
cutoff. -/
noncomputable def nativeFactors (B N0 : ℕ) : Label B N0 → SelectedSignedGeometry.Native → ℝ :=
  fun _ x ↦ SquaredPartition.dyadicProfile
      (SimilarityCoordinates.coordinateQ (2 * h) (x.1.2.2, x.1.2.1)) *
    PartitionedCovariance.cutoff slots.radius x.2.1

/-- The raw velocity is the native factors times the native primary velocity. -/
theorem rawVelocity_eq_native (B N0 : ℕ) (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native) :
    rawVelocity j L x = nativeFactors B N0 L x • nativeBaseVelocity B N0 j L x := by
  unfold rawVelocity
  rw [covariance_eq_integral, spatialMask_eq]
  change _ = nativeFactors B N0 L x •
    (PartitionedCovariance.amplitude (ChartScales.epsilon h (BaseChartJets.cellBand L))
      (PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand L)
        (PrimaryGeometryAssembly.label nominal L).2 x.1)
      (PrimaryPulseBounds.primaryCovariance prefactor (fun j ↦ (phases B N0 j).frame)
        (fun j ↦ (phases B N0 j).lam) (fun j ↦ (phases B N0 j).u)
        (fun j ↦ (phases B N0 j).L) L x.1)
      (fun k ↦ PrimaryTargetBounds.leadingTarget modulation x.1 k) j •
      PrimaryPulseBounds.normalizedPulse ((phases B N0 j).frame L) ((phases B N0 j).lam L)
        ((phases B N0 j).u L) ((phases B N0 j).L L) (pulseCoordinates L x))
  simp only [nativeFactors, PartitionedCovariance.amplitude, smul_smul]
  congr 1
  ring

/-- The raw velocity has native jets. -/
theorem rawVelocity_jets (B N0 : ℕ) (j : Fin 2) :
    PrimaryCopyBounds.NativeJets (nativeChart B N0).native
      (fun L x ↦
          Real.sqrt (ChartScales.epsilon h (BaseChartJets.cellBand L)) * nativeEnvelope B N0 j L x)
      (fun L ↦ rawVelocity j L) := by
  let H := nativeReferenceBounds B N0
  have hv :=
      PrimaryCopyBounds.primaryVelocity_jets (phases B N0) prefactor (nativeChart B N0).coordinate
    (fun L ↦ ChartScales.epsilon h (BaseChartJets.cellBand L))
    (nativeChart B N0).target (nativeChart B N0).mask (nativeChart B N0).weight
    H.scale H.coordinate_jets H.coordinate_mem H.prefactor_jets H.target_jets H.mask_jets
        H.weight_pos
    H.gap_pos H.entry_one H.lower_pos H.zero_order j
  let c := nativeChart B N0
  have hc := BaseChartJets.polynomial_of_unit (BaseChartJets.normalizedCoordinates_polynomial
    outgoing.data.h_pos outgoing.data.h_lt_half c.q_pos c.geometry)
  have hq := hc.clm (ContinuousLinearMap.fst ℝ ℝ SlowBorelBase.Inner)
  have hdy : PolynomialJets c.slow.toDomain (fun _ p ↦
      SquaredPartition.dyadicProfile (BaseChartJets.normalizedCoordinates h p).1) := by
    apply hq.compact_comp isOpen_univ SquaredPartition.dyadicProfile_smooth.contDiffOn
      (isCompact_Icc : IsCompact (Icc c.qLower c.qUpper)) (subset_univ _)
    intro L p hp
    exact ⟨(c.geometry.q_range L p hp).1.le, (c.geometry.q_range L p hp).2.le⟩
  have hs := c.coordinate_jets.clm (ContinuousLinearMap.fst ℝ PhaseCalculus.Slow ℝ)
  have hdc := ((EnvelopeJets.of_polynomial hdy).comp hs (fun _ ↦ rfl) c.slow_maps).to_polynomial
    (fun _ _ _ ↦ le_rfl)
  have hu :
      PolynomialJets c.native.toDomain (fun _ (x : SelectedSignedGeometry.Native) ↦ x.2.1) := by
    have hh := PolynomialJets.affine (D := c.native.toDomain)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ PhaseCalculus.Slow Plane))
      (fun _ ↦ 0) (C := max 1 slots.radius) (m := 0) (le_max_left _ _) ?_
    · simpa only [add_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] using hh
    intro L x hx
    have hv : |x.2.1| ≤ slots.radius := abs_le.mpr ⟨hx.2.1.1.le, hx.2.1.2.le⟩
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', add_zero, pow_zero, mul_one, Real.norm_eq_abs] using
      hv.trans (le_max_right 1 slots.radius)
  have ht : PolynomialJets c.native.toDomain (fun _ (x : SelectedSignedGeometry.Native) ↦
      PartitionedCovariance.cutoff slots.radius x.2.1) := by
    apply hu.compact_comp isOpen_univ (SquaredPartition.gridMask_smooth slots.radius 0).contDiffOn
      (isCompact_Icc : IsCompact (Icc (-slots.radius) slots.radius)) (subset_univ _)
    intro L x hx
    exact ⟨hx.2.1.1.le, hx.2.1.2.le⟩
  have he := hdc.mul ht
  simp only [ BaseChartJets.normalizedCoordinates_eq,
    SimilarityHomogeneity.chartQ] at he
  apply (hv.polynomial_smul he).congr
  intro L x _
  exact (rawVelocity_eq_native B N0 j L x).symm

/-- The projected phase pressure is the raw pressure. -/
theorem phasePressure_eq_raw (B N0 : ℕ) (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native) :
    PrimaryCopyBounds.phasePressure (phases B N0 j) (nativeChart B N0).coordinate
      (fun L ↦ (ChartScales.carrier h (BaseChartJets.cellBand L) : ℝ))
      (fun L ↦ rawVelocity j L) L x = rawPressure j L x := by
  have hp : PrimaryCopyBounds.phasePoint (phases B N0 j) (nativeChart B N0).coordinate L x =
      phasePoint L x := by
    refine Prod.ext rfl ?_
    change ((phases B N0 j).L L) * (x.2.2 / (phases B N0 0).L L) = x.2.2
    rw [length_sign j L, mul_div_cancel₀ _ ((phases B N0 0).L_pos L).ne']
  simp only [PrimaryCopyBounds.phasePressure, rawPressure, ParticularWaveBounds.projectedPressure,
      hp]
  rfl

/-- The raw pressure has native jets. -/
theorem rawPressure_jets (B N0 : ℕ) (j : Fin 2) :
    PrimaryCopyBounds.NativeJets (nativeChart B N0).native
      (fun L x ↦ ChartScales.epsilon h (BaseChartJets.cellBand L) * nativeEnvelope B N0 j L x)
      (fun L ↦ rawPressure j L) := by
  let c := nativeChart B N0
  have hp := PrimaryCopyBounds.phasePressure_carrier_jets (phases B N0 j) c.coordinate
    c.scale c.coordinate_jets c.maps (rawVelocity_jets B N0 j) h outgoing.data.h_pos.le
        BaseChartJets.cellBand
  have he : (fun L x ↦ Real.sqrt (ChartScales.epsilon h (BaseChartJets.cellBand L)) *
      (Real.sqrt (ChartScales.epsilon h (BaseChartJets.cellBand L)) * nativeEnvelope B N0 j L x)) =
      (fun L x ↦
          ChartScales.epsilon h (BaseChartJets.cellBand L) * nativeEnvelope B N0 j L x) := by
    funext L x
    rw [← mul_assoc, Real.mul_self_sqrt (ChartScales.epsilon_pos h _).le]
  rw [he] at hp
  exact hp.congr (fun L x _ ↦ phasePressure_eq_raw B N0 j L x)

end ChosenNativeBounds

section TangentCovariance

open PartitionedCovariance PrimaryFieldAssembly

variable {B N0 : ℕ}

/-- The tangent mode of column `j`: the real vector mode of the common amplitude with the
angular and periodic phase. -/
noncomputable def tangentMode (j : Fin 2) (L : Label B N0) (p : PhaseCalculus.Slow)
    (Y : Plane) (theta : ℝ) : Fin 3 → ℝ :=
  fun i ↦ (HarmonicCalculus.vectorMode 1
    (fun z : Plane × ℝ ↦
      (PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared j L : ℝ) *
          z.2 +
        ChartScales.carrier h (BaseChartJets.cellBand L) * periodicPhase j L p z.1)
    (fun z ↦ commonAmplitude j L p z.1) (Y, theta) i).re

/-- On the carrier, the tangent mode is the source velocity of the pair. -/
theorem tangentMode_eq_source (j : Fin 2) (L : Label B N0) (p : PhaseCalculus.Slow)
    (hp : p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (Y : Plane) (theta : ℝ) :
    tangentMode j L p Y theta =
      (sourcePair L p hp).slotVelocity vectors_det 1
          (ChartScales.epsilon h (BaseChartJets.cellBand L))
        (fun k ↦ PrimaryTargetBounds.leadingTarget modulation p k) (similarityScale L p)
            (position L p) j Y theta := by
  funext i
  simp only [tangentMode, SourcePair.slotVelocity, HarmonicCalculus.vectorMode,
      HarmonicCalculus.mode, commonAmplitude_eq_source j L p hp]
  rfl

/-- The source pair matrix lies in the strict cone of the target. -/
theorem sourcePair_strictCone (L : Label B N0) (p : PhaseCalculus.Slow)
    (hp : p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (hK : p ∈ PositiveRepresentatives.positivePart
      (AlignedProfileSpectralCone.referenceSet nominal))
    (hw : 0 < PrimaryTargetBounds.movingWeight nominal p) :
    SmoothCovariance.StrictCone (sourcePair L p hp).pairData.matrix
      (fun k ↦ PrimaryTargetBounds.leadingTarget modulation p k) := by
  rw [← SourcePair.sourceMatrix_eq, sourcePair_matrix]
  exact (covariance_bounds B N0 L p hK hp).strictCone
    (Real.sqrt_pos.mpr (ChartScales.S_pos L.val.property.1)) (choice B N0).inverseLower_pos hw

/-- The tangent mode scaled by `Q^(-A)`. -/
noncomputable def physicalTangentMode (j : Fin 2) (L : Label B N0) (p : PhaseCalculus.Slow)
    (Y : Plane) (theta : ℝ) : Fin 3 → ℝ :=
  ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h) • tangentMode j L p Y theta

/-- On the carrier, the diagonal covariance of the physical tangent modes is `ε m^2`
times the target. -/
theorem physicalTangentMode_diagonal_covariance (L : Label B N0) (p : PhaseCalculus.Slow)
    (hp : p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (hK : p ∈ PositiveRepresentatives.positivePart
      (AlignedProfileSpectralCone.referenceSet nominal))
    (hw : 0 < PrimaryTargetBounds.movingWeight nominal p) (i : Fin 2) :
    (∑ j : Fin 2, doubleAverage (fun Y theta ↦
      physicalTangentMode j L p Y theta 0 * physicalTangentMode j L p Y theta i.succ)) =
      (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h)) ^ 2 *
        ChartScales.epsilon h (BaseChartJets.cellBand L) * spatialMask L p ^ 2 *
          PrimaryTargetBounds.leadingTarget modulation p i := by
  simp only [physicalTangentMode, Pi.smul_apply, smul_eq_mul]
  simp_rw [show ∀ j Y theta, (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h) *
      tangentMode j L p Y theta 0) *
          (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h) *
      tangentMode j L p Y theta i.succ) =
      (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h)) ^ 2 *
        (tangentMode j L p Y theta 0 * tangentMode j L p Y theta i.succ) from by intros; ring]
  simp_rw [doubleAverage_const_mul]
  have hd : (∑ j : Fin 2, doubleAverage (fun Y theta ↦
      tangentMode j L p Y theta 0 * tangentMode j L p Y theta i.succ)) =
      ChartScales.epsilon h (BaseChartJets.cellBand L) * spatialMask L p ^ 2 *
        PrimaryTargetBounds.leadingTarget modulation p i := by
    simp_rw [tangentMode_eq_source _ L p hp, SourcePair.slotVelocity_eq,
      slotVelocity_zero, slotVelocity_succ]
    have he := (sourcePair L p hp).pairData.diagonal_pair_reconstruct vectors_det 1
      (ChartScales.epsilon h (BaseChartJets.cellBand L)) (ChartScales.epsilon_pos h _).le
      (sourcePair_strictCone L p hp hK hw) (similarityScale L p) (position L p) i
    simpa only [one_pow, one_mul, spatialMask] using he
  rw [← Finset.mul_sum, hd]
  ring

/-- For positive time, the physical covariance factor is the similarity scale to the
power `-A - 1/2` times the profile stress vector. -/
theorem physical_covariance_factor (L : Label B N0) (p : PhaseCalculus.Slow)
    (hT : 0 < p.2.2) (i : Fin 2) :
    (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h)) ^ 2 *
      ChartScales.epsilon h (BaseChartJets.cellBand L) *
          PrimaryTargetBounds.leadingTarget modulation p i =
      similarityScale L p ^ (-CoordinateAlgebra.A h - 1/2) *
        ProfileSpectralCone.stressVector modulation.profiles h
            (BaseChartJets.normalizedCoordinates h p).2 i := by
  have hq := ChartScales.Q_pos (BaseChartJets.cellBand L)
  have hr :=
      BaseChartJets.normalizedCoordinates_q_pos outgoing.data.h_pos outgoing.data.h_lt_half hT
  have he : (-CoordinateAlgebra.A h) * (2 : ℕ) + h = -CoordinateAlgebra.A h - 1/2 := by
    unfold CoordinateAlgebra.A
    norm_num
    ring
  have hscale : similarityScale L p = ChartScales.Q (BaseChartJets.cellBand L) *
      (BaseChartJets.normalizedCoordinates h p).1 := by
    rw [BaseChartJets.normalizedCoordinates_eq]
    rfl
  rw [PrimaryTargetBounds.leadingTarget, PiLp.smul_apply, smul_eq_mul, ChartScales.epsilon,
    ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq, he, hscale, Real.mul_rpow hq.le hr.le]
  ring

end TangentCovariance

section PhysicalCharts

open Set Function
open scoped ContDiff Topology

/-- A slow point together with a torus point. -/
abbrev AbsolutePoint := PhaseCalculus.Slow × Plane

/-- Absolute coordinates of a point at stage `n`, undoing the stage scaling and the
cover power. -/
noncomputable def toAbsolute (n : ℕ) (x : LocalSignedRequest.Point) : AbsolutePoint :=
  ((Real.sqrt (ChartScales.Q n) * x.1,
    (ChartScales.Q n ^ CoordinateAlgebra.D h * x.2.1.2, ChartScales.Q n * x.2.1.1)),
      (CommonCoverSolve.coverPower (CommonWindow.index h n)).symm x.2.2)

/-- The inverse of `toAbsolute n`. -/
noncomputable def fromAbsolute (n : ℕ) (x : AbsolutePoint) : LocalSignedRequest.Point :=
  (x.1.1 / Real.sqrt (ChartScales.Q n),
    ((x.1.2.2 / ChartScales.Q n, x.1.2.1 / ChartScales.Q n ^ CoordinateAlgebra.D h),
      CommonCoverSolve.coverPower (CommonWindow.index h n) x.2))

/-- `toAbsolute n` is a left inverse of `fromAbsolute n`. -/
theorem toAbsolute_fromAbsolute (n : ℕ) (x : AbsolutePoint) :
    toAbsolute n (fromAbsolute n x) = x := by
  have hq := (ChartScales.Q_pos n).ne'
  have hs := (Real.sqrt_pos.mpr (ChartScales.Q_pos n)).ne'
  have hd := (Real.rpow_pos_of_pos (ChartScales.Q_pos n) (CoordinateAlgebra.D h)).ne'
  apply Prod.ext
  · apply Prod.ext
    · exact mul_div_cancel₀ _ hs
    · exact Prod.ext (mul_div_cancel₀ _ hd) (mul_div_cancel₀ _ hq)
  · exact (CommonCoverSolve.coverPower (CommonWindow.index h n)).symm_apply_apply x.2

/-- `fromAbsolute n` is a left inverse of `toAbsolute n`. -/
theorem fromAbsolute_toAbsolute (n : ℕ) (x : LocalSignedRequest.Point) :
    fromAbsolute n (toAbsolute n x) = x := by
  have hq := (ChartScales.Q_pos n).ne'
  have hs := (Real.sqrt_pos.mpr (ChartScales.Q_pos n)).ne'
  have hd := (Real.rpow_pos_of_pos (ChartScales.Q_pos n) (CoordinateAlgebra.D h)).ne'
  simp [toAbsolute, fromAbsolute, hq, hs, hd]

/-- `toAbsolute n` is smooth. -/
theorem toAbsolute_smooth (n : ℕ) : ContDiff ℝ ∞ (toAbsolute n) :=
  ((contDiff_const.mul contDiff_fst).prodMk
    ((contDiff_const.mul contDiff_snd.fst.snd).prodMk
      (contDiff_const.mul contDiff_snd.fst.fst))).prodMk
    ((CommonCoverSolve.coverPower (CommonWindow.index h n)).symm.contDiff.comp contDiff_snd.snd)

/-- `fromAbsolute n` is smooth. -/
theorem fromAbsolute_smooth (n : ℕ) : ContDiff ℝ ∞ (fromAbsolute n) :=
  (contDiff_fst.fst.div_const _).prodMk
    (((contDiff_fst.snd.snd.div_const _).prodMk (contDiff_fst.snd.fst.div_const _)).prodMk
      ((CommonCoverSolve.coverPower (CommonWindow.index h n)).contDiff.comp contDiff_snd))

variable {B N0 : ℕ}

/-- The cover geometry of label `L` seen from stage `n`, with gap the native index minus
the common index. -/
noncomputable def chartGeometry (n : ℕ) (j : Fin 2) (L : Label B N0) : CommonCoverSolve.Geometry :=
  { geometry j L with gap :=
      ChartScales.nativeIndex h (BaseChartJets.cellBand L) - CommonWindow.index h n }

/-- If the common index is at most the native index of the band, the chart geometry
gives the cover coordinates in absolute coordinates. -/
theorem chartGeometry_coordinates (n : ℕ) (j : Fin 2) (L : Label B N0)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (k : TorusInverse.Frequency) (Y : Plane) :
    (geometry j L).coordinates k ((CommonCoverSolve.coverPower (CommonWindow.index h n)).symm Y) =
      (chartGeometry n j L).coordinates k Y := by
  have he : ChartScales.nativeIndex h (BaseChartJets.cellBand L) =
      (ChartScales.nativeIndex h (BaseChartJets.cellBand L) - CommonWindow.index h n) +
        CommonWindow.index h n := by omega
  simp only [CommonCoverSolve.Geometry.coordinates, chartGeometry, geometry]
  rw [he, CopySolveCompatibility.coverPower_add, ContinuousLinearEquiv.apply_symm_apply]
  simp only [Nat.add_sub_cancel]

/-- For a label whose band is a level of stage `n`, the chart geometry gives the cover
coordinates in absolute coordinates. -/
theorem chartGeometry_coordinates_active (n : ℕ) (j : Fin 2) (L : Label B N0)
    (hL : BaseChartJets.cellBand L ∈ CommonWindow.levels n)
    (k : TorusInverse.Frequency) (Y : Plane) :
    (geometry j L).coordinates k ((CommonCoverSolve.coverPower (CommonWindow.index h n)).symm Y) =
      (chartGeometry n j L).coordinates k Y :=
  chartGeometry_coordinates n j L (CommonWindow.index_le hL) k Y

end PhysicalCharts

end SelectedPrimary

/-- The cover gap of the current-band graph: native index minus common-window index. -/
noncomputable def _root_.NavierStokes.CurrentPhysicalModeGerms.commonGap (n : ℕ) : ℕ :=
  ChartScales.nativeIndex SelectedPrimary.h n - CommonWindow.index SelectedPrimary.h n

/-- Subtracting the cover gap from the native index gives the common-window index. -/
theorem _root_.NavierStokes.CurrentPhysicalModeGerms.commonGap_index (n : ℕ) :
    ChartScales.nativeIndex SelectedPrimary.h n - CurrentPhysicalModeGerms.commonGap n =
      CommonWindow.index SelectedPrimary.h n :=
  Nat.sub_sub_self (CommonWindow.index_le_native SelectedPrimary.h n)

end NavierStokes.CorrectionInitialization
