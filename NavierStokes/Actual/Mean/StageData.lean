/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Mean.PhysicalData
import NavierStokes.Iteration.Diagonal.LocalAngular
import NavierStokes.Actual.Stage.Support

/-!
# Angular stage data for the physical means

Each physical mean of `SelectedMeanPhysicalData` is a coherent family of scalar fields on
space-time. Its angular coefficient is the same field evaluated on the positive radial
half-plane, and radial symmetry of the auxiliary graph gives its Cartesian angular
representation. Native annulus support gives a positive inner radius `(a/4) sqrt(slowQ)`, common
to every band and stage, inside which the coefficient vanishes, and the common shrinking outer
support of `PhysicalStageSupport`. Together these produce the angular data and angular support
records of the direct angular diagonal, first for the initialized means and then for every
iterated mean stage of the correction cycle. These are the stage inputs for the angularly
invariant mean corrections of Proposition 8.1 and the zero extensions of Lemma 8.2.

## Main definitions

* `coefficient`: the angular coefficient of a coherent family.
* `innerRadius`: the inner radius `(a/4) sqrt(slowQ h s)`.
* `initialAngularData`, `cycleAngularData`, `cycleAngularSupport`: the angular data and
  support records of the initial means and of the cycle increments.

## Main results

* `coefficient_vanishes`: the coefficient vanishes inside the inner radius.
* `cycle_shrinkingSupport`: the four cycle supports have the common shrinking support.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.2: the radial primitives stay in the same active radial shell; the proof of
  Proposition 9.9, Step 1: the direct angular fields `Bj = bj eθ`, which vanish near the axis.
-/

noncomputable section

namespace NavierStokes.SelectedMeanStageData

open Set Function Filter ProblemStatement
open scoped Topology ContDiff

/-- The point of the positive radial half-plane with the given cylindrical coordinates. No graph
data changes. -/
noncomputable def radialSection (p : DirectAngularDiagonal.CylPoint) : SpaceTime :=
  (p.1, AxisymmetricResidual.pack p.2.1 0 p.2.2)

/-- The slow point of `radialSection p` is the slow point of `p`. -/
private theorem radialSection_slow (p : DirectAngularDiagonal.CylPoint) :
    DirectAngularDiagonal.slowPoint (radialSection p) = DirectAngularDiagonal.slowOfCyl p := by
  simp [radialSection, DirectAngularDiagonal.slowPoint, DirectAngularDiagonal.slowOfCyl]

section Generic

variable {h degree : ℝ} {N Δ : ℕ} {U : Set Plane}

/-- The angular coefficient of a coherent family: its field on the positive radial half-plane. -/
noncomputable def coefficient (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ) :
    DirectAngularDiagonal.Coefficient :=
  D.field ∘ radialSection

/-- The angular field of the coefficient is the angular field of the family. This holds globally,
including the totalized angular frame at the axis. -/
private theorem coefficient_angularField
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ) :
    DirectAngularDiagonal.angularField (coefficient D) = D.angularField := by
  have physicalPoint_radialSection (h : ℝ) (w : SpaceTime) :
      PhysicalMeanJetBounds.physicalPoint h (radialSection (DirectAngularDiagonal.cylPoint w)) =
          PhysicalMeanJetBounds.physicalPoint h w := by
    have hs : (AnnularEndpoint.radius w) ^ 2 = (w.2 0) ^ 2 + (w.2 1) ^ 2 := by
      exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    simp only [PhysicalMeanJetBounds.physicalPoint, radialSection, DirectAngularDiagonal.cylPoint,
      PhysicalGraphBounds.radialProjection_apply, AxisymmetricResidual.pack_zero,
      AxisymmetricResidual.pack_one, AxisymmetricResidual.pack_two]
    simp [PhysicalClassBounds.cartesianRadius, PhysicalGraphBounds.radialProfile,
      PhysicalGraphBounds.radiusPower, hs]
  have coefficient_cylPoint (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ)
      (w : SpaceTime) :
      coefficient D (DirectAngularDiagonal.cylPoint w) = D.field w := by
    change D.physical
      (PhysicalMeanJetBounds.physicalPoint h (radialSection (DirectAngularDiagonal.cylPoint w))) =
      D.physical (PhysicalMeanJetBounds.physicalPoint h w)
    rw [physicalPoint_radialSection]
  funext w
  rw [DirectAngularDiagonal.angularField, coefficient_cylPoint]
  change _ =
    D.field w • PhysicalMeanJetBounds.angularVector (PhysicalGraphBounds.radialProjection w)
  simp only [PhysicalMeanJetBounds.angularVector, PhysicalGraphBounds.radialProjection_apply,
    AnnularEndpoint.radius, PolarCharts.radius, PhysicalClassBounds.cartesianRadius,
    smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- The inner radius `(a/4) sqrt(slowQ h s)`, common to every native band and stage. -/
noncomputable def innerRadius (h a : ℝ) (s : DirectAngularDiagonal.Slow) : ℝ :=
  (a / 4) * Real.sqrt (LocalAngularDiagonal.slowQ h s)

/-- The inner radius is continuous on the local slow domain. -/
theorem innerRadius_continuous {a qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContinuousOn (innerRadius h a) (LocalAngularDiagonal.localSlowDomain h qbig) :=
  fun _ hs ↦ (continuousAt_const.mul
    (LocalAngularDiagonal.slowQ_smoothAt hh hh1 hs.1).continuousAt.sqrt).continuousWithinAt

/-- The inner radius is positive on the local slow domain. -/
theorem innerRadius_pos {a qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a)
    {s : DirectAngularDiagonal.Slow} (hs : s ∈ LocalAngularDiagonal.localSlowDomain h qbig) :
    0 < innerRadius h a s := by
  apply mul_pos (div_pos ha (by norm_num)) (Real.sqrt_pos.mpr ?_)
  exact (SimilarityCoordinates.coordinateQ_spec (a := 2 * h) (p := (1 - s.1, s.2))
    (by linarith) (by linarith) (sub_pos.mpr hs.1)).1

/-- A nonzero physical coefficient lies outside the inner radius. The proof selects a comparable
band and uses its native support. -/
private theorem innerRadius_le_of_ne (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) {a b : ℝ} (ha : 0 < a)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hs : PhysicalMeanJetBounds.NativeSupport h a b N U D.native)
    {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hq : PhysicalWaveSum.physicalQ h w ≤ ChartScales.Q N) (hne : D.field w ≠ 0) :
    innerRadius h a (DirectAngularDiagonal.slowPoint w) ≤ AnnularEndpoint.radius w := by
  have physical_radius_scale (n : ℕ) (w : SpaceTime) :
      AnnularEndpoint.radius w = Real.sqrt (ChartScales.Q n) *
        PolarCharts.radius (PhysicalGraphBounds.scaledRadial n w) := by
    unfold AnnularEndpoint.radius
    rw [← PhysicalGraphBounds.unscale_radial n w,
      PolarCharts.radius_smul (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _),
      ← Real.sqrt_eq_rpow]
  have hqpos := PhysicalWaveSum.physicalQ_pos hh hh1 ht
  obtain ⟨n, hn, hqn, hnq⟩ := PhysicalMeanJetBounds.exists_comparable_band N hqpos hq
  have hu := hcover (PhysicalStageSupport.comparable_graph_mem hh hh1 n (D.gap n) ht hqn hnq)
  have hann := D.annulus_on_tsupport hh hh1 ha hU hs n hn ht hu
    (by linarith : PhysicalWaveSum.physicalQ h w / 2 ≤ ChartScales.Q n) hnq.le
    (subset_tsupport _ hne)
  have hr : a / 4 ≤ PolarCharts.radius (PhysicalGraphBounds.scaledRadial n w) := by
    exact hann.2.trans (PolarCharts.norm_le_radius _)
  calc
    innerRadius h a (DirectAngularDiagonal.slowPoint w) =
      (a / 4) * Real.sqrt (PhysicalWaveSum.physicalQ h w) := rfl
    _ ≤ (a / 4) * Real.sqrt (ChartScales.Q n) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqn) (by positivity)
    _ = Real.sqrt (ChartScales.Q n) * (a / 4) := mul_comm _ _
    _ ≤ Real.sqrt (ChartScales.Q n) * PolarCharts.radius (PhysicalGraphBounds.scaledRadial n w) :=
      mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)
    _ = AnnularEndpoint.radius w := (physical_radius_scale n w).symm

/-- The coefficient is smooth on the positive domain over the local slow domain. -/
theorem coefficient_smooth (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) {a b : ℝ} (ha : 0 < a)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : PhysicalMeanJetBounds.NativeSupport h a b N U D.native)
    {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N) :
    ContDiffOn ℝ ∞ (coefficient D)
        (DirectAngularDiagonal.positiveDomain (LocalAngularDiagonal.localSlowDomain h qbig)) := by
  have radialSection_smooth : ContDiff ℝ ∞ radialSection := by
    unfold radialSection AxisymmetricResidual.pack
    exact contDiff_fst.prodMk (((contDiff_snd.fst.smul_const (coordinateVector 0)).add
      ((contDiff_const (c := (0 : ℝ))).smul_const (coordinateVector 1))).add
        (contDiff_snd.snd.smul_const (coordinateVector 2)))
  apply (LocalMeanPhysicalBounds.field_sublevel_smooth D hh hh1 ha hU hcover hsm hs hq).comp
    radialSection_smooth.contDiffOn
  intro p hp
  change (radialSection p).1 < 1 ∧
    LocalAngularDiagonal.slowQ h (DirectAngularDiagonal.slowPoint (radialSection p)) < qbig
  rw [radialSection_slow]
  exact hp.1

/-- The coefficient vanishes inside the inner radius. -/
theorem coefficient_vanishes (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) {a b : ℝ} (ha : 0 < a)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hs : PhysicalMeanJetBounds.NativeSupport h a b N U D.native)
    {qbig : ℝ} (hq : qbig ≤ ChartScales.Q N)
    (p : DirectAngularDiagonal.CylPoint)
    (hp : DirectAngularDiagonal.slowOfCyl p ∈ LocalAngularDiagonal.localSlowDomain h qbig)
    (hr : 0 ≤ p.2.1) (hinner : p.2.1 < innerRadius h a (DirectAngularDiagonal.slowOfCyl p)) :
    coefficient D p = 0 := by
  have radialSection_radius {p : DirectAngularDiagonal.CylPoint} (hp : 0 ≤ p.2.1) :
      AnnularEndpoint.radius (radialSection p) = p.2.1 := by
    simp [radialSection, AnnularEndpoint.radius, PolarCharts.radius, Real.sqrt_sq hp]
  by_contra hne
  have ht : radialSection p ∈ PhysicalWaveSum.preterminal := hp.1
  have hq' : PhysicalWaveSum.physicalQ h (radialSection p) ≤ ChartScales.Q N := by
    change LocalAngularDiagonal.slowQ h (DirectAngularDiagonal.slowPoint (radialSection p)) ≤ _
    rw [radialSection_slow]
    exact hp.2.le.trans hq
  have hb := innerRadius_le_of_ne D hh hh1 ha hU hcover hs ht hq' hne
  rw [radialSection_slow, radialSection_radius hr] at hb
  exact (not_lt_of_ge hb) hinner

/-- The angular data of a coherent family with native annulus support. -/
noncomputable def coherentAngularData (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) {a b : ℝ} (ha : 0 < a)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : PhysicalMeanJetBounds.NativeSupport h a b N U D.native)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain h qbig) where
  scalar := coefficient D
  smooth := coefficient_smooth D hh hh1 ha hU hcover hsm hs hq
  inner := innerRadius h a
  inner_continuous := innerRadius_continuous hh hh1
  inner_pos _ hp := innerRadius_pos hh hh1 ha hp
  vanishes := coefficient_vanishes D hh hh1 ha hU hcover hs hq

end Generic

/-! ## The fixed atlas and native moving support -/

open CorrectionInitialization.SelectedPrimary SelectedMeanPhysicalData
open CorrectionStep CorrectionState

section Moving

variable {degree : ℝ} {N Δ : ℕ}

/-- A moving field of the common gauge has native support on the standard region. -/
theorem nativeSupport_of_moving
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer D.native) :
    PhysicalMeanJetBounds.NativeSupport h SelectedInitialization.geometry.patch.a
      SelectedInitialization.geometry.patch.b N standardRegion.carrier D.native :=
  fun n _ z hz hne ↦ Hm.supported n z hz hne

/-- The angular data of a coherent family whose native fields move with the common gauge. -/
noncomputable def movingAngularData
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer D.native)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain h qbig) :=
  coherentAngularData D outgoing.data.h_pos outgoing.data.h_lt_half
    SelectedInitialization.geometry.patch.a_pos
    standardRegion.isOpen (fun _ hx ↦ hx) (fun n _ ↦ Hm.smooth n)
    (nativeSupport_of_moving D Hm) qbig hq

/-- The angular field of `movingAngularData` is the angular field of the family. -/
@[simp] private theorem movingAngularData_field
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer D.native)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    DirectAngularDiagonal.angularField (movingAngularData D Hm qbig hq).scalar = D.angularField :=
  coefficient_angularField D

/-- The angular support of a coherent family whose native fields move with the common gauge. -/
noncomputable def movingAngularSupport
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer D.native)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    MixedAxisPreservation.AngularSupport (MixedAxisPreservation.localDomain h qbig) :=
  MixedAxisPreservation.AngularSupport.ofAngularData (movingAngularData D Hm qbig hq)
    (fun _ hw ↦ hw)

/-- The field of `movingAngularSupport` has the common shrinking support. -/
private theorem movingAngularSupport_shrinkingSupport
    (D : PhysicalMeanJetBounds.CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer D.native)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant qbig
      (movingAngularSupport D Hm qbig hq).field := by
  change MixedDiagonalExtensions.SublevelShrinkingSupport h
    PhysicalStageSupport.patchOuterConstant qbig
    (DirectAngularDiagonal.angularField (movingAngularData D Hm qbig hq).scalar)
  rw [movingAngularData_field]
  exact (PhysicalStageSupport.coherent_support D (nativeSupport_of_moving D Hm) hq).2

end Moving

/-! ## Initialized angular, temporal, rank and stream means -/

/-- The angular data of the initial angular mean. -/
noncomputable def initialAngularData (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularData (initialAngularFamily B N0 N) (initial_mean_moving B N0).angular qbig hq

/-- The angular data of the initial stream mean. -/
noncomputable def initialStreamData (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularData (initialStreamFamily B N0 N) (initialStream_moving B N0) qbig hq

/-- The angular field of `initialAngularData`. -/
@[simp] theorem initialAngularData_field (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    DirectAngularDiagonal.angularField (initialAngularData B N0 N qbig hq).scalar =
      (initialAngularFamily B N0 N).angularField :=
  coefficient_angularField (initialAngularFamily B N0 N)

/-- The angular field of `initialStreamData`. -/
@[simp] theorem initialStreamData_field (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    DirectAngularDiagonal.angularField (initialStreamData B N0 N qbig hq).scalar =
      (initialStreamFamily B N0 N).angularField :=
  coefficient_angularField (initialStreamFamily B N0 N)

/-- The angular support of the initial angular mean. -/
noncomputable def initialAngularSupport (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularSupport (initialAngularFamily B N0 N) (initial_mean_moving B N0).angular qbig hq

/-- The angular support of the initial temporal mean. -/
noncomputable def initialTemporalSupport (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularSupport (initialTemporalFamily B N0 N) (initialTemporal_moving B N0) qbig hq

/-- The angular support of the initial rank mean. -/
noncomputable def initialRankSupport (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularSupport (initialRankFamily B N0 N) (initialRank_moving B N0) qbig hq

/-- The angular support of the initial stream mean. -/
noncomputable def initialStreamSupport (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularSupport (initialStreamFamily B N0 N) (initialStream_moving B N0) qbig hq

/-- The field of `initialAngularSupport`. -/
@[simp] theorem initialAngularSupport_field (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    (initialAngularSupport B N0 N qbig hq).field = (initialAngularFamily B N0 N).angularField :=
  coefficient_angularField (initialAngularFamily B N0 N)

/-- The field of `initialStreamSupport`. -/
@[simp] theorem initialStreamSupport_field (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    (initialStreamSupport B N0 N qbig hq).field = (initialStreamFamily B N0 N).angularField :=
  coefficient_angularField (initialStreamFamily B N0 N)

/-- The four initial supports have the common shrinking support. -/
theorem initial_shrinkingSupport (B N0 N : ℕ) (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant qbig
        (initialAngularSupport B N0 N qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h
        PhysicalStageSupport.patchOuterConstant qbig
        (initialTemporalSupport B N0 N qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h
        PhysicalStageSupport.patchOuterConstant qbig
        (initialRankSupport B N0 N qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h
        PhysicalStageSupport.patchOuterConstant qbig
        (initialStreamSupport B N0 N qbig hq).field :=
  ⟨movingAngularSupport_shrinkingSupport (initialAngularFamily B N0 N)
    (initial_mean_moving B N0).angular qbig hq,
    movingAngularSupport_shrinkingSupport (initialTemporalFamily B N0 N)
      (initialTemporal_moving B N0) qbig hq,
    movingAngularSupport_shrinkingSupport (initialRankFamily B N0 N) (initialRank_moving B N0)
      qbig hq,
    movingAngularSupport_shrinkingSupport (initialStreamFamily B N0 N) (initialStream_moving B N0)
      qbig hq⟩

/-! ## The iterated mean stages -/

section Cycles

variable {B N0 N : ℕ} {p : ℕ → CycleParameters (SelectedInitialization.Index B N0)}

/-- The angular data of the angular increment at cycle `k`. -/
noncomputable def cycleAngularData (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularData ((initialCycleData H).angularIncrementFamily k)
    ((initialCycleData H).angularIncrement_moving k) qbig hq

/-- The angular data of the stream at cycle `k`. -/
noncomputable def cycleStreamData (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularData ((initialCycleData H).streamFamily k)
    ((initialCycleData H).stream_moving k) qbig hq

/-- The angular field of `cycleAngularData`. -/
@[simp] theorem cycleAngularData_field (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    DirectAngularDiagonal.angularField (cycleAngularData H k qbig hq).scalar =
      ((initialCycleData H).angularIncrementFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).angularIncrementFamily k)

/-- The angular field of `cycleStreamData`. -/
@[simp] theorem cycleStreamData_field (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    DirectAngularDiagonal.angularField (cycleStreamData H k qbig hq).scalar =
      ((initialCycleData H).streamFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).streamFamily k)

/-- The angular support of the angular increment at cycle `k`. -/
noncomputable def cycleAngularSupport (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularSupport ((initialCycleData H).angularIncrementFamily k)
    ((initialCycleData H).angularIncrement_moving k) qbig hq

/-- The angular support of the temporal mean at cycle `k`. -/
noncomputable def cycleTemporalSupport (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularSupport ((initialCycleData H).temporalFamily k)
    ((initialCycleData H).temporal_moving k) qbig hq

/-- The angular support of the rank mean at cycle `k`. -/
noncomputable def cycleRankSupport (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularSupport ((initialCycleData H).rankFamily k)
    ((initialCycleData H).rank_moving k) qbig hq

/-- The angular support of the stream at cycle `k`. -/
noncomputable def cycleStreamSupport (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :=
  movingAngularSupport ((initialCycleData H).streamFamily k)
    ((initialCycleData H).stream_moving k) qbig hq

/-- The field of `cycleAngularSupport`. -/
@[simp] theorem cycleAngularSupport_field (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    (cycleAngularSupport H k qbig hq).field =
      ((initialCycleData H).angularIncrementFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).angularIncrementFamily k)

/-- The field of `cycleStreamSupport`. -/
@[simp] theorem cycleStreamSupport_field (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    (cycleStreamSupport H k qbig hq).field =
      ((initialCycleData H).streamFamily k).angularField :=
  coefficient_angularField ((initialCycleData H).streamFamily k)

/-- The four cycle supports have the common shrinking support. -/
theorem cycle_shrinkingSupport (H : InitialCycleInput B N0 N p) (k : ℕ)
    (qbig : ℝ) (hq : qbig ≤ ChartScales.Q N) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant qbig
        (cycleAngularSupport H k qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h
        PhysicalStageSupport.patchOuterConstant qbig
        (cycleTemporalSupport H k qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h
        PhysicalStageSupport.patchOuterConstant qbig
        (cycleRankSupport H k qbig hq).field ∧
      MixedDiagonalExtensions.SublevelShrinkingSupport h
        PhysicalStageSupport.patchOuterConstant qbig
        (cycleStreamSupport H k qbig hq).field :=
  ⟨movingAngularSupport_shrinkingSupport ((initialCycleData H).angularIncrementFamily k)
      ((initialCycleData H).angularIncrement_moving k) qbig hq,
    movingAngularSupport_shrinkingSupport ((initialCycleData H).temporalFamily k)
      ((initialCycleData H).temporal_moving k) qbig hq,
    movingAngularSupport_shrinkingSupport ((initialCycleData H).rankFamily k)
      ((initialCycleData H).rank_moving k) qbig hq,
    movingAngularSupport_shrinkingSupport ((initialCycleData H).streamFamily k)
      ((initialCycleData H).stream_moving k) qbig hq⟩

end Cycles

end NavierStokes.SelectedMeanStageData
