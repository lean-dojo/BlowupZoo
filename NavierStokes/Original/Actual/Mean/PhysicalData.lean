/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Initial.Coherence
import NavierStokes.Original.Actual.Initial.Mean.Basic
import NavierStokes.Original.Iteration.Cycle.State.Coherence
import NavierStokes.Original.Actual.Mean.PotentialRealization
import NavierStokes.Original.Actual.Stage.Bounds
import NavierStokes.Original.Actual.Stage.MeanBounds
import CAS.ExactTactic
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Physical mean fields glued from their valid bands

A band atlas fixes one chart index per band with a uniform gap below the native index. A
scalar family obeys the overlap law when its band formulas agree, after the band change of
coordinates and the power `Q ^ degree`, on overlapping valid slow strips (the chart
compatibility of Section 8.7). The physical field is defined by a choice of valid band, and
its value is independent of that choice. Only overlapping valid slow strips are compared, so
no band formula is evaluated outside its own strip. State, context, gauge and rank overlap give
the overlap law for the angular mean, the pressure, and the temporal and rank stream
potentials of Proposition 8.3. The overlap is propagated along the correction recurrence from
the seed and the wave insertions of each cycle. Native moving mean classes supply the physical
derivative estimates, and the combined stream has the curl of the two mean increments. SymLean's
`cas` tactic proves the power identity that matches the pressure factor.

## Main definitions

* `Atlas`: a chart index for each band, at most the native index and within `Δ` of it.
* `Atlas.OverlapLaw`: the overlap law of a scalar family.
* `Atlas.physical`: the physical field of a family obeying the overlap law.
* `CycleData`: the data of an overlap-preserving recurrence.
* `initialCycleData`: the recurrence data of the initialization.

## Main results

* `initialStream_curl`: the curl of the initial stream is the polar velocity of the meridional
  components of the initialized mean.
* `cycleStream_curl`: along the initialized correction run, the combined stream has the curl of
  the two mean increments. Overlapping valid band formulas give the same physical value, so the
  physical fields are well defined.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 8.7: the definitions in physical variables, which agree between charts;
  Proposition 8.3(ii): the azimuthal vector potential of (8.14).
-/

noncomputable section

namespace NavierStokes.SelectedMeanPhysicalData

open Set Function Filter ProblemStatement
open PhysicalResidualNaturality GaugeStateCoherence
open scoped Topology ContDiff BigOperators

/-- A point of the lifted cylinder on which the mean fields live. -/
abbrev Point := PressureStream.Lift Plane

/-- A band-indexed family of real scalar fields on the lifted cylinder. -/
abbrev Scalar := ℕ → Point → ℝ

/-- One common index and one band floor for every field in the construction. -/
structure Atlas (h : ℝ) (N Δ : ℕ) where
  /-- The chart index used on band `n`. -/
  index : ℕ → ℕ
  /-- The atlas index is at most the native chart index on every late band. -/
  index_le : ∀ n ≥ N, index n ≤ ChartScales.nativeIndex h n
  /-- The gap from the atlas index to the native index is bounded on every late band. -/
  gap_le : ∀ n ≥ N, ChartScales.nativeIndex h n - index n ≤ Δ

/-- The gap between the native index and the atlas index of band `n`. -/
noncomputable def Atlas.gap {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ) (n : ℕ) : ℕ :=
  ChartScales.nativeIndex h n - A.index n

/-- From band `N` on, the native index minus the gap is the atlas index. -/
theorem Atlas.index_eq {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ) {n : ℕ} (hn : N ≤ n) :
    ChartScales.nativeIndex h n - A.gap n = A.index n :=
  Nat.sub_sub_self (A.index_le n hn)

/-- The atlas of the common window of the initialization. -/
noncomputable def commonAtlas (h : ℝ) (hh : 0 ≤ h) (N : ℕ) :
    Atlas h N (CorrectionInitialization.CommonWindow.gap h) where
  index := CorrectionInitialization.CommonWindow.index h
  index_le n _ := CorrectionInitialization.CommonWindow.index_le_native h n
  gap_le n _ := CorrectionInitialization.CommonWindow.gap_le h hh n

/-- The chart map of band `n` from physical to chart coordinates. -/
noncomputable def Atlas.chart {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ) (n : ℕ) : Point →L[ℝ] Point :=
  VariableGaugeMean.physicalToChartTZ h n (A.index n)

/-- The part of `U` that the band change from `n` to `m` maps into `U`. -/
noncomputable def overlap (h : ℝ) (U : Set Plane) (n m : ℕ) : Set Plane :=
  U ∩ (bandSlowEquiv h n m) ⁻¹' U

/-- The overlap of an open set is open. -/
theorem overlap_open (h : ℝ) {U : Set Plane} (hU : IsOpen U) (n m : ℕ) :
    IsOpen (overlap h U n m) :=
  hU.inter (hU.preimage (bandSlowEquiv h n m).continuous)

/-- The band powers cancel: `Q n ^ (-d) * (Q n / Q m) ^ d = Q m ^ (-d)`. -/
private theorem power_scale_cancel (hdegree : ℝ) (n m : ℕ) :
    ChartScales.Q n ^ (-hdegree) * (ChartScales.Q n / ChartScales.Q m) ^ hdegree =
      ChartScales.Q m ^ (-hdegree) := by
  rw [Real.div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le,
    ← mul_div_assoc, ← Real.rpow_add (ChartScales.Q_pos n), neg_add_cancel,
    Real.rpow_zero, one_div, Real.rpow_neg (ChartScales.Q_pos m).le]

/-- The overlap law of a scalar family of degree `degree`. It is required only where both band
formulas are valid. -/
def Atlas.OverlapLaw {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (degree : ℝ) (f : Scalar) : Prop :=
  ∀ n ≥ N, ∀ m ≥ N, ∀ k, A.index n + k = A.index m →
    ∀ x : Point, x.2.1 ∈ overlap h U n m →
      f n x = (ChartScales.Q n / ChartScales.Q m) ^ degree * f m (bandChartEquiv h n m k x)

/-- A point is valid for band `n` when `N ≤ n`, its radius is positive and its chart image lies in
`U`. -/
def Atlas.Valid {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (z : Point) (n : ℕ) : Prop :=
  N ≤ n ∧ 0 < z.2.1.1 ∧ (A.chart n z).2.1 ∈ U

/-- For two valid bands in index order, the rescaled band values agree. -/
private theorem Atlas.values_eq_ordered {h degree : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {f : Scalar} (H : A.OverlapLaw U degree f)
    {z : Point} {n m : ℕ} (hn : A.Valid U z n) (hm : A.Valid U z m)
    (hi : A.index n ≤ A.index m) :
    ChartScales.Q n ^ (-degree) * f n (A.chart n z) =
      ChartScales.Q m ^ (-degree) * f m (A.chart m z) := by
  have bandChart_chart {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
      (n m k : ℕ) (hi : A.index n + k = A.index m) (z : Point) :
      bandChartEquiv h n m k (A.chart n z) = A.chart m z := by
    have coverMap_comp (i k : ℕ) (Y : Plane) :
        TemporalMeanUpdate.coverMap k (TemporalMeanUpdate.coverMap i Y) =
          TemporalMeanUpdate.coverMap (i + k) Y := by
      simp only [MeanChartCompatibility.coverMap_eq_coverPower, CommonCoverSolve.coverPower_apply]
      rw [add_comm i k, pow_add, _root_.mul_apply_eq_comp]
    simp only [Atlas.chart, bandChartEquiv_apply, PhysicalMeanJetBounds.physicalToChartTZ_apply,
      bandSlowEquiv_apply, coverMap_comp, hi]
    apply Prod.ext
    · change (ChartScales.Q n / ChartScales.Q m) ^ (1 / 2 : ℝ) *
        (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.1) = _
      rw [mul_left_comm, ← mul_assoc, power_scale_cancel]
      rfl
    · apply Prod.ext
      · apply Prod.ext
        · simp only [Real.rpow_neg_one]
          field_simp [(ChartScales.Q_pos n).ne', (ChartScales.Q_pos m).ne']
        · change (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h *
            (ChartScales.Q n ^ (-CoordinateAlgebra.D h) * z.2.1.2) = _
          rw [mul_left_comm, ← mul_assoc, power_scale_cancel]
      · rfl
  let k := A.index m - A.index n
  have hk : A.index n + k = A.index m := Nat.add_sub_of_le hi
  have hc := bandChart_chart A n m k hk z
  have hx : (A.chart n z).2.1 ∈ overlap h U n m := by
    refine ⟨hn.2.2, ?_⟩
    change (bandChartEquiv h n m k (A.chart n z)).2.1 ∈ U
    rw [hc]
    exact hm.2.2
  rw [H n hn.1 m hm.1 k hk _ hx, hc, ← mul_assoc, power_scale_cancel]

/-- For any two valid bands, the rescaled band values agree. -/
private theorem Atlas.values_eq {h degree : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {f : Scalar} (H : A.OverlapLaw U degree f)
    {z : Point} {n m : ℕ} (hn : A.Valid U z n) (hm : A.Valid U z m) :
    ChartScales.Q n ^ (-degree) * f n (A.chart n z) =
      ChartScales.Q m ^ (-degree) * f m (A.chart m z) := by
  rcases le_total (A.index n) (A.index m) with hi | hi
  · exact A.values_eq_ordered H hn hm hi
  · exact (A.values_eq_ordered H hm hn hi).symm

/-- The physical field at a point: the rescaled value of a chosen valid band, and zero when no band
is valid. -/
noncomputable def Atlas.physical {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (degree : ℝ) (f : Scalar) (z : Point) : ℝ := by
  classical
  exact if hz : ∃ n, A.Valid U z n then
    ChartScales.Q (Classical.choose hz) ^ (-degree) *
      f (Classical.choose hz) (A.chart (Classical.choose hz) z)
  else 0

/-- At any valid band the physical field is the rescaled band value. -/
private theorem Atlas.physical_eq {h degree : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {f : Scalar} (H : A.OverlapLaw U degree f)
    {z : Point} {n : ℕ} (hn : A.Valid U z n) :
    A.physical U degree f z = ChartScales.Q n ^ (-degree) * f n (A.chart n z) := by
  classical
  have hz : ∃ n, A.Valid U z n := ⟨n, hn⟩
  rw [Atlas.physical, dite_eq_left hz]
  exact A.values_eq H (Classical.choose_spec hz) hn

/-- The coherent family built from overlapping valid bands. No reference band is evaluated outside
its own slow strip. -/
noncomputable def Atlas.family {h degree : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {f : Scalar} (H : A.OverlapLaw U degree f) :
    PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ where
  native := f
  physical := A.physical U degree f
  gap := A.gap
  gap_le := A.gap_le
  gap_native n _ := Nat.sub_le _ _
  coherent := by
    intro n hn z ht hu
    rw [A.index_eq hn] at hu ⊢
    exact A.physical_eq H ⟨hn, ht, hu⟩

/-! ## Scalar families from state overlap -/

/-- State overlap: the state agrees with itself under every band change on the overlaps. -/
def Atlas.StateOverlap {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (u : CorrectionState.State Point) : Prop :=
  ∀ n ≥ N, ∀ m ≥ N, ∀ k, A.index n + k = A.index m →
    StateOn (PhysicalMeanDomain.slowDomain (overlap h U n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m

/-- State overlap gives the overlap law for the angular mean with degree `A h`. -/
theorem Atlas.StateOverlap.angular {h : ℝ} {N Δ : ℕ} {A : Atlas h N Δ}
    {U : Set Plane} {u : CorrectionState.State Point} (H : A.StateOverlap U u) :
    A.OverlapLaw U (CoordinateAlgebra.A h) u.mean.angular :=
  fun n hn m hm k hk x hx ↦ (H n hn m hm k hk).mean.angular x hx

/-- State overlap gives the overlap law for the pressure with degree `2 A h`. -/
theorem Atlas.StateOverlap.pressure {h : ℝ} {N Δ : ℕ} {A : Atlas h N Δ}
    {U : Set Plane} {u : CorrectionState.State Point} (H : A.StateOverlap U u) :
    A.OverlapLaw U (2 * CoordinateAlgebra.A h) u.pressure := by
  have velocityScale_square (h : ℝ) (n m : ℕ) :
      bandVelocityScale h n m * bandVelocityScale h n m =
        (ChartScales.Q n / ChartScales.Q m) ^ (2 * CoordinateAlgebra.A h) := by
    unfold bandVelocityScale
    rw [← Real.rpow_add (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)), two_mul]
  intro n hn m hm k hk x hx
  simpa only [velocityScale_square] using (H n hn m hm k hk).pressure x hx

/-- The coherent family of the angular mean. -/
noncomputable def Atlas.angularFamily {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {u : CorrectionState.State Point} (H : A.StateOverlap U u) := A.family H.angular

/-- The coherent family of the pressure. -/
noncomputable def Atlas.pressureFamily {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {u : CorrectionState.State Point} (H : A.StateOverlap U u) :=
      A.family H.pressure

/-! ## The initialized mean and pressure -/

open CorrectionInitialization.SelectedPrimary

/-- The atlas of the initialization at floor `N`. -/
noncomputable def initialAtlas (N : ℕ) := commonAtlas h outgoing.data.h_pos.le N

/-- The initialized state has state overlap on the standard region. -/
theorem initialized_overlap (B N0 N : ℕ) :
    (initialAtlas N).StateOverlap standardRegion.carrier
      (SelectedInitialCoherence.initialized B N0) :=
  fun n _ m _ k hk ↦ SelectedInitialCoherence.initialized_on_overlap B N0 n m k hk

/-- The coherent angular family of the initialized mean. -/
noncomputable def initialAngularFamily (B N0 N : ℕ) :=
  (initialAtlas N).angularFamily (initialized_overlap B N0 N)

/-- The coherent pressure family of the initialized state. -/
noncomputable def initialPressureFamily (B N0 N : ℕ) :=
  (initialAtlas N).pressureFamily (initialized_overlap B N0 N)

/-- The initialized mean is a moving triple on the standard region. -/
theorem initial_mean_moving (B N0 : ℕ) :
    MeanStateRegularity.MovingTriple standardRegion commonGauge.radial.inner
      commonGauge.radial.outer
      (SelectedInitialCoherence.initialized B N0).mean :=
  (SelectedInitialCoherence.initialized_primitive B N0).mean

/-- The initialized pressure is a moving field on the standard region. -/
theorem initial_pressure_moving (B N0 : ℕ) :
    GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (SelectedInitialCoherence.initialized B N0).pressure :=
  (SelectedInitialCoherence.initialized_primitive B N0).pressure
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) commonGauge_length
    (congrArg (fun s : CorrectionState.State Point ↦ s.pressure)
      (SelectedInitialCoherence.initialized_reconstructed B N0))

/-! ## Native classes supply the jets; no physical estimate is an input -/

/-- A moving field in the mean class of order `α` has native jets of order `h * α`. -/
private theorem initial_nativeJets_of_class {α : ℝ} {f : Scalar}
    (H : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer f)
    (hc : WeightedClasses.MeanClass SelectedInitialMean.strip α f)
    (N : ℕ) (hN : 1 ≤ N) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * α) f := by
  have slowScale_le_S {n : ℕ} (hn : 1 ≤ n) :
      BaseContextAssembly.slowScale n ≤ ChartScales.S n := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold BaseContextAssembly.slowScale
    apply max_le
    · dsimp [ChartScales.S]
      nlinarith
    · exact le_rfl
  apply PhysicalMeanJetBounds.NativeJets.of_movingMeanClass standardRegion
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (div_pos (AnnularSlowBase.edgeExponent_pos nominal) (by norm_num)) zero_lt_one
    (ChartScales.epsilon h) BaseContextAssembly.slowScale (ChartScales.epsilon_pos h)
    (ChartScales.epsilon_le_one h outgoing.data.h_pos.le) BaseContextAssembly.one_le_slowScale
    H.smooth H.supported hc N (fun _ _ ↦ rfl) (C := 1) (p := 1) le_rfl
  intro n hn
  simpa only [one_mul, pow_one] using slowScale_le_S (hN.trans hn)

/-- The initialized angular family has native jets of order `h * (9/10)`. -/
theorem initialAngular_nativeJets (B N0 N : ℕ) (hN : 1 ≤ N) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * (9 / 10))
      (initialAngularFamily B N0 N).native :=
  initial_nativeJets_of_class (initial_mean_moving B N0).angular
    (SelectedInitialMean.initial_cumulative_bounds B N0).velocity.angular N hN

/-- The initialized pressure family has native jets of order `h * (9/10)`. -/
theorem initialPressure_nativeJets (B N0 N : ℕ) (hN : 1 ≤ N) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * (9 / 10))
      (initialPressureFamily B N0 N).native :=
  initial_nativeJets_of_class (initial_pressure_moving B N0)
    (SelectedInitialMean.initial_cumulative_bounds B N0).pressure N hN

/-! ## Stream overlap from the primitive operators -/

/-- Context overlap: the context agrees with itself under every band change on the overlaps. -/
def Atlas.ContextOverlap {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (c : CorrectionState.Context Point) : Prop :=
  ∀ n ≥ N, ∀ m ≥ N, ∀ k, A.index n + k = A.index m →
    ContextOn (PhysicalMeanDomain.slowDomain (overlap h U n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) c c n m

/-- Gauge overlap: the gauge data agree with themselves under every band change on the overlaps. -/
def Atlas.GaugeOverlap {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (g : VariableGaugeMean.GaugeData Plane) : Prop :=
  ∀ n ≥ N, ∀ m ≥ N, ∀ k, A.index n + k = A.index m →
    GaugeOn (overlap h U n m) (bandScale n m) (bandSlowEquiv h n m).toContinuousLinearMap k g g n m

/-- The temporal potential is a moving field when the pressure is fixed by reconstruction. -/
private theorem temporalPotential_moving {coord : ℝ} (U : LocalSignedRequest.SlowRegion coord)
    (g : VariableGaugeMean.GaugeData Plane) (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point)
    (HP : MeanStateRegularity.PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure)
    (h : ℝ) (index : ℕ → ℕ) :
    GaugeMomentBalances.MovingField U g.radial.inner g.radial.outer
      (VariableGaugeMean.temporalPotential g h index c u) := by
  have Hz := MeanStageRegularity.MovingField.temporalAtIndex
    (HP.axial_reconstructed ha hd hell hfixed) h index
  convert! MeanStageRegularity.MovingField.streamPotential Hz ha g.radial.inner_lt_outer
    hd g.radial.frequency g.radial.radialDirection using 1
  funext n x
  simp only [VariableGaugeMean.temporalPotential, hell]

/-- Context, state and gauge overlap give the overlap law for the temporal potential with degree `A
h - 1/2`. -/
private theorem Atlas.temporal_overlap {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : LocalSignedRequest.SlowRegion (2 * h))
    (g : VariableGaugeMean.GaugeData Plane) (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point)
    (HC : A.ContextOverlap U.carrier c) (HS : A.StateOverlap U.carrier u)
    (HG : A.GaugeOverlap U.carrier g)
    (HP : MeanStateRegularity.PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength (2 * h))
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure) :
    A.OverlapLaw U.carrier (CoordinateAlgebra.A h - 1 / 2)
      (VariableGaugeMean.temporalPotential g h A.index c u) := by
  have streamScale (h : ℝ) (n m : ℕ) :
      bandVelocityScale h n m / bandScale n m =
        (ChartScales.Q n / ChartScales.Q m) ^ (CoordinateAlgebra.A h - 1 / 2) := by
    rw [Real.rpow_sub (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m))]
    rfl
  intro n hn m hm k hk x hx
  have Hz := HP.axial_reconstructed ha hd hell hfixed
  have Hs : VariableGaugeMean.SupportedGauge g.radial.inner g.radial.outer (g.length m)
      U.carrier (u.axialResidual c m) := by
    rw [hell]
    exact Hz.supported m
  have Ht := TemporalStateCoherence.temporalPotential_on (bandScale_pos n m) (bandSlowEquiv h n m) k
    (overlap_open h U.isOpen n m) U.isOpen (fun _ hx ↦ hx.2) g g c c u u h A.index A.index
    n m ha hd (HG n hn m hm k hk) (HS n hn m hm k hk) (HC n hn m hm k hk)
    (TemporalStateCoherence.clock_band_transport h n m _ _ k hk)
    (Hz.smooth m) (Hz.periodic m) Hs
  have he := Ht x hx
  simp only [streamScale] at he ⊢
  exact he

/-- The rank potential is a moving field under the rank geometry. -/
private theorem rankPotential_moving {coord : ℝ} (U : LocalSignedRequest.SlowRegion coord)
    (g : VariableGaugeMean.GaugeData Plane) (r : CorrectionState.RankData Plane)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    (HG : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord) :
    GaugeMomentBalances.MovingField U g.radial.inner g.radial.outer
      (VariableGaugeMean.rankPotential g r c u) := by
  have HD := MeanStageRegularity.rankDesired_moving HG hell
  convert! MeanStageRegularity.MovingField.streamPotential HD HG.primitive_inner_pos
    g.radial.inner_lt_outer HG.exponent_pos g.radial.frequency g.radial.radialDirection using 1
  funext n x
  simp only [VariableGaugeMean.rankPotential, hell]

/-- Rank overlap: the rank data agree with themselves under every band change on the overlaps. -/
def Atlas.RankOverlap {h : ℝ} {N Δ : ℕ} (_A : Atlas h N Δ)
    (U : Set Plane) (r : CorrectionState.RankData Plane) : Prop :=
  ∀ n ≥ N, ∀ m ≥ N, RankStateCoherence.RankOn (overlap h U n m) (bandSlowEquiv h n m)
    (bandScale n m) (bandVelocityScale h n m) r r n m

/-- Context, state, gauge and rank overlap give the overlap law for the rank potential with degree
`A h - 1/2`. -/
private theorem Atlas.rank_overlap {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : LocalSignedRequest.SlowRegion (2 * h))
    (g : VariableGaugeMean.GaugeData Plane) (r : CorrectionState.RankData Plane)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    (HC : A.ContextOverlap U.carrier c) (HS : A.StateOverlap U.carrier u)
    (HG : A.GaugeOverlap U.carrier g) (HR : A.RankOverlap U.carrier r)
    (HP : MeanStateRegularity.PrimitiveData U g.radial.inner g.radial.outer c u)
    (HF : LocalRankDefect.RankGeometry g r U.carrier c u) :
    A.OverlapLaw U.carrier (CoordinateAlgebra.A h - 1 / 2)
      (VariableGaugeMean.rankPotential g r c u) := by
  intro n hn m hm k hk x hx
  have Hd := CycleStateCoherence.debtRegular_of_primitive HP HF.primitive_inner_pos
    g.radial.inner_lt_outer m
  have Hp := RankStateCoherence.rankPotential_on (bandScale_pos n m)
    (Real.rpow_pos_of_pos (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) _).ne'
    (bandSlowEquiv h n m) k (overlap_open h U.isOpen n m) U.isOpen (fun _ hx ↦ hx.2)
    (HS n hn m hm k hk) (HC n hn m hm k hk) Hd (HR n hn m hm) (HG n hn m hm k hk) HF
  have he := Hp x hx
  simp only [ bandScale,
    ← Real.rpow_sub (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m))] at he ⊢
  exact he

/-! ## The initial temporal and rank streams -/

/-- The common context has context overlap on the standard region. -/
theorem initial_context_overlap (B N : ℕ) :
    (initialAtlas N).ContextOverlap standardRegion.carrier (commonContext B) :=
  fun n _ m _ k hk ↦ SelectedInitialCoherence.context_band B
    (fun s hs ↦ standardRegion.time_pos s (And.left hs)) n m k hk

/-- The common gauge has gauge overlap on the standard region. -/
private theorem initial_gauge_overlap (N : ℕ) :
    (initialAtlas N).GaugeOverlap standardRegion.carrier commonGauge :=
  fun n _ m _ k hk ↦ SelectedInitialCoherence.commonGauge_on
    (fun s hs ↦ standardRegion.time_pos s (And.left hs)) n m k hk

/-- The temporal potential of the initial primary state. -/
noncomputable def initialTemporalScalar (B N0 : ℕ) : Scalar :=
  VariableGaugeMean.temporalPotential commonGauge h (CorrectionInitialization.CommonWindow.index h)
    (commonContext B) (SelectedInitialCoherence.primary B N0)

/-- The rank potential of the initial temporal state. -/
noncomputable def initialRankScalar (B N0 : ℕ) : Scalar :=
  VariableGaugeMean.rankPotential commonGauge rankData (commonContext B)
    (SelectedInitialCoherence.temporal B N0)

/-- The initial temporal potential obeys the overlap law. -/
theorem initialTemporal_overlap (B N0 N : ℕ) :
    (initialAtlas N).OverlapLaw standardRegion.carrier (CoordinateAlgebra.A h - 1 / 2)
      (initialTemporalScalar B N0) := by
  have initial_primary_overlap (B N0 N : ℕ) :
      (initialAtlas N).StateOverlap standardRegion.carrier
        (SelectedInitialCoherence.primary B N0) :=
    fun n _ m _ k hk ↦ SelectedInitialCoherence.primary_band_of_seed B N0 n m k hk
      (overlap_open h standardRegion.isOpen n m) inter_subset_left (fun _ hx ↦ hx.2)
      (SelectedInitialCoherence.seed_primitive B N0)
      (SelectedInitialCoherence.seed_band B N0 n m k hk inter_subset_left (fun _ hx ↦ hx.2))
  exact (initialAtlas N).temporal_overlap standardRegion commonGauge (commonContext B)
    (SelectedInitialCoherence.primary B N0) (initial_context_overlap B N)
      (initial_primary_overlap B N0 N)
    (initial_gauge_overlap N) (SelectedInitialCoherence.primary_primitive B N0)
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) commonGauge_length rfl

/-- The initial rank potential obeys the overlap law. -/
theorem initialRank_overlap (B N0 N : ℕ) :
    (initialAtlas N).OverlapLaw standardRegion.carrier (CoordinateAlgebra.A h - 1 / 2)
      (initialRankScalar B N0) := by
  have initial_temporalState_overlap (B N0 N : ℕ) :
      (initialAtlas N).StateOverlap standardRegion.carrier
        (SelectedInitialCoherence.temporal B N0) :=
    fun n _ m _ k hk ↦ SelectedInitialCoherence.temporal_band_of_seed B N0 n m k hk
      (overlap_open h standardRegion.isOpen n m) inter_subset_left (fun _ hx ↦ hx.2)
      (SelectedInitialCoherence.seed_primitive B N0)
      (SelectedInitialCoherence.seed_band B N0 n m k hk inter_subset_left (fun _ hx ↦ hx.2))
  have initial_rank_overlap (N : ℕ) :
      (initialAtlas N).RankOverlap standardRegion.carrier rankData :=
    fun n _ m _ ↦ RankStateCoherence.normalized_rank_on outgoing.data.h_pos outgoing.data.h_lt_half
      rankAmplitude outgoing.data.core.lam rankInner rankOuter n m
      (fun s hs ↦ standardRegion.time_pos s hs.1)
  exact (initialAtlas N).rank_overlap standardRegion commonGauge rankData (commonContext B)
    (SelectedInitialCoherence.temporal B N0) (initial_context_overlap B N)
      (initial_temporalState_overlap B N0 N)
    (initial_gauge_overlap N) (initial_rank_overlap N)
      (SelectedInitialCoherence.temporal_primitive B N0)
    (SelectedInitialCoherence.rank_geometry_of_primitive B _
      (SelectedInitialCoherence.temporal_primitive B N0))

/-- The coherent family of the initial temporal potential. -/
noncomputable def initialTemporalFamily (B N0 N : ℕ) :=
  (initialAtlas N).family (initialTemporal_overlap B N0 N)

/-- The coherent family of the initial rank potential. -/
noncomputable def initialRankFamily (B N0 N : ℕ) :=
  (initialAtlas N).family (initialRank_overlap B N0 N)

/-- The initial temporal potential is a moving field. -/
theorem initialTemporal_moving (B N0 : ℕ) :
    GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (initialTemporalScalar B N0) :=
  temporalPotential_moving standardRegion commonGauge (commonContext B)
    (SelectedInitialCoherence.primary B N0)
    (SelectedInitialCoherence.primary_primitive B N0) (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) commonGauge_length rfl h
    (CorrectionInitialization.CommonWindow.index h)

/-- The initial rank potential is a moving field. -/
theorem initialRank_moving (B N0 : ℕ) :
    GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (initialRankScalar B N0) :=
  rankPotential_moving standardRegion commonGauge rankData (commonContext B)
    (SelectedInitialCoherence.temporal B N0)
    (SelectedInitialCoherence.rank_geometry_of_primitive B _
      (SelectedInitialCoherence.temporal_primitive B N0))
    commonGauge_length

/-! ## Stream classes from the sources -/

/-- On the standard region, the rank potential of a state with the rank geometry lies in the mean
class of order `α` when its debt lies in the unweighted class of order `α`. -/
private theorem rankPotential_class {B : ℕ} {α : ℝ} {u : CorrectionState.State Point}
    (HG : LocalRankDefect.RankGeometry commonGauge rankData standardRegion.carrier
      (commonContext B) u)
    (HD : WeightedClasses.UnweightedClass SelectedInitialMean.slowStrip α
      (CorrectionState.debt (commonContext B) u)) :
    WeightedClasses.MeanClass SelectedInitialMean.strip α
      (VariableGaugeMean.rankPotential commonGauge rankData (commonContext B) u) := by
  have HP := rankData_parameters standardRegion.carrier
  have hcL : 0 < AnnularSlowBase.edgeExponent nominal / 4 :=
    div_pos (AnnularSlowBase.edgeExponent_pos nominal) (by norm_num)
  obtain ⟨lo, hi, hlo, horder, hlo', hhi', hlow, hupp⟩ :=
    RankStateBounds.containingShell standardRegion HG.inner_pos HG.inner_lt_outer
  have hlow' (n : ℕ) (x : Plane) (hx : x ∈ standardRegion.carrier) :
      lo ≤ rankData.length n x * rankData.inner := by
    rw [HP.length n x hx]
    exact hlow x hx
  have hupp' (n : ℕ) (x : Plane) (hx : x ∈ standardRegion.carrier) :
      rankData.length n x * rankData.outer ≤ hi := by
    rw [HP.length n x hx]
    exact hupp x hx
  have Hsource := (RankStateBounds.rankSources_fixedClass standardRegion HG HP rankAmplitude_pos.ne'
    hlo hcL zero_lt_one hlo' hhi' (ChartScales.epsilon h) BaseContextAssembly.slowScale
    (ChartScales.epsilon_pos h) (ChartScales.epsilon_le_one h outgoing.data.h_pos.le)
    BaseContextAssembly.one_le_slowScale HD).2
  have Hfixed := LocalRankDefect.RankGeometry.potential_class hlo horder hcL zero_lt_one
    (ChartScales.epsilon h) BaseContextAssembly.slowScale (ChartScales.epsilon_pos h)
    (ChartScales.epsilon_le_one h outgoing.data.h_pos.le) BaseContextAssembly.one_le_slowScale
    standardRegion.carrier standardRegion.isOpen HG hlow' hupp' Hsource
  have Hsupport (n : ℕ) : VariableGaugeMean.SupportedGauge rankData.inner rankData.outer
      (VariableGaugeMean.qLength (2 * h)) standardRegion.carrier
      (VariableGaugeMean.rankPotential commonGauge rankData (commonContext B) u n) := by
    intro z hz hne
    simpa only [HP.length n _ hz] using HG.potential_supportedGauge n z hz hne
  exact RankStateBounds.fixedClass_to_moving standardRegion
    (PrimaryTargetBounds.leftRadius_pos nominal)
    hlo hcL zero_lt_one (ChartScales.epsilon h) BaseContextAssembly.slowScale
      (ChartScales.epsilon_pos h)
    (ChartScales.epsilon_le_one h outgoing.data.h_pos.le) BaseContextAssembly.one_le_slowScale
    active_left_before_rank rank_before_active_right
    (HG.potential_localShell hlo horder standardRegion.isOpen hlow' hupp') Hsupport Hfixed

/-- On the standard region, the temporal potential of a primitive state whose pressure is fixed by
reconstruction lies in the mean class of order `α` when its axial residual does. -/
private theorem temporalPotential_class {B : ℕ} {α : ℝ} {u : CorrectionState.State Point}
    (H : MeanStateRegularity.PrimitiveData standardRegion commonGauge.radial.inner
      commonGauge.radial.outer (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState commonGauge (commonContext B) u).pressure
      = u.pressure)
    (HC : WeightedClasses.MeanClass SelectedInitialMean.strip α
      (u.axialResidual (commonContext B))) :
    WeightedClasses.MeanClass SelectedInitialMean.strip α
      (VariableGaugeMean.temporalPotential commonGauge h
        (CorrectionInitialization.CommonWindow.index h)
        (commonContext B) u) := by
  have Hz := H.axial_reconstructed (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) commonGauge_length hfixed
  convert! VariableGaugeMean.meanClass_temporalStreamPotential standardRegion
    (PrimaryTargetBounds.leftRadius_pos nominal) (PrimaryTargetBounds.radii_ordered nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le)
    (div_pos (AnnularSlowBase.edgeExponent_pos nominal) (by norm_num)) zero_lt_one
    (ChartScales.epsilon h) BaseContextAssembly.slowScale (ChartScales.epsilon_pos h)
    (ChartScales.epsilon_le_one h outgoing.data.h_pos.le) BaseContextAssembly.one_le_slowScale
    outgoing.data.h_pos.le (fun n ↦ le_max_right 1 (ChartScales.S n))
    (CorrectionInitialization.CommonWindow.index h) (CorrectionInitialization.CommonWindow.gap h)
    (CorrectionInitialization.CommonWindow.native_le_index_add h outgoing.data.h_pos.le)
    Hz.smooth Hz.periodic Hz.supported HC commonGauge.radial.frequency
    (fun _ ↦ commonGauge.radial.radialDirection) using 1

/-- The initial temporal family has native jets of order `h * (1 - kappa)`. -/
theorem initialTemporal_nativeJets (B N0 N : ℕ) (hN : 1 ≤ N) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * (1 - ChartScales.kappa))
      (initialTemporalFamily B N0 N).native :=
  initial_nativeJets_of_class (initialTemporal_moving B N0)
    (temporalPotential_class (SelectedInitialCoherence.primary_primitive B N0) rfl
      (SelectedInitialMean.primary_bounds B N0).2.2.2.1) N hN

/-- The initial rank family has native jets of order `h * (1 - kappa)`. -/
theorem initialRank_nativeJets (B N0 N : ℕ) (hN : 1 ≤ N) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * (1 - ChartScales.kappa))
      (initialRankFamily B N0 N).native :=
  initial_nativeJets_of_class (initialRank_moving B N0)
    (rankPotential_class
      (SelectedInitialCoherence.rank_geometry_of_primitive B _
        (SelectedInitialCoherence.temporal_primitive B N0))
      ((SelectedInitialMean.primary_mean_data B N0).temporal_debt_bounds
        (SelectedInitialMean.temporal_bounds B N0))) N hN

/-! ## One atlas for the correction recurrence -/

open CorrectionStep CorrectionState

/-- The data of an overlap-preserving recurrence. The inputs are the seed and the two wave
insertions per cycle, and mean and pressure overlap at later states is proved from them. -/
structure CycleData {ι : Type} (G : CycleStateCoherence.Geometry) (N Δ : ℕ)
    (p : ℕ → CycleParameters ι) (c : Context Point) (seed : CycleState ι)
    (U : LocalSignedRequest.SlowRegion (2 * G.h)) where
  /-- The band atlas shared by every correction cycle. -/
  atlas : Atlas G.h N Δ
  /-- The atlas uses the index sequence of the coherence geometry. -/
  index_eq : atlas.index = G.index
  /-- Every cycle realizes the fixed geometry in the common context. -/
  realizes : ∀ j, CycleStateCoherence.Realizes G (p j) c
  /-- The common context agrees across atlas overlaps. -/
  context : atlas.ContextOverlap U.carrier c
  /-- The seed state agrees across atlas overlaps. -/
  seed_state : atlas.StateOverlap U.carrier seed.state
  /-- The seed axisymmetric alias agrees on every compatible late-band overlap. -/
  seed_axis : ∀ n ≥ N, ∀ m ≥ N, ∀ k, atlas.index n + k = atlas.index m →
    CycleStateCoherence.AxisBand G (overlap G.h U.carrier n m) n m k seed.axisymmetricAlias
  /-- The seed state satisfies the primitive mean regularity conditions. -/
  primitive : MeanStateRegularity.PrimitiveData U G.inner G.outer c seed.state
  /-- The seed state satisfies the local rank-correction geometry. -/
  rank : LocalRankDefect.RankGeometry G.gauge G.rank U.carrier c seed.state
  /-- The particular covariance increments are moving fields at every cycle. -/
  covariance_particular : ∀ j, let x := CycleState.iterate p c seed j
    ∀ i l, GaugeMomentBalances.MovingField U G.inner G.outer
      (SignedMeanGain.covarianceIncrement x.state.oscillation
        ((p j).particularVelocity x.coefficients c x.state) i l)
  /-- The signed covariance increments are moving fields at every cycle. -/
  covariance_signed : ∀ j, let x := CycleState.iterate p c seed j
    ∀ i l, GaugeMomentBalances.MovingField U G.inner G.outer
      (SignedMeanGain.covarianceIncrement
        ((p j).afterParticular x.coefficients c x.state).oscillation
        ((p j).signedVelocity x.coefficients c x.state) i l)
  /-- The cycle waves agree on every compatible late-band atlas overlap. -/
  waves : ∀ n ≥ N, ∀ m ≥ N, ∀ k, atlas.index n + k = atlas.index m →
    ∀ j, let x := CycleState.iterate p c seed j
      CycleStateCoherence.CycleWavesOn G (p j) x.coefficients c x.state
        (overlap G.h U.carrier n m) n m k

namespace CycleData

variable {ι : Type} {G : CycleStateCoherence.Geometry} {N Δ : ℕ}
    {p : ℕ → CycleParameters ι} {c : Context Point} {seed : CycleState ι}
    {U : LocalSignedRequest.SlowRegion (2 * G.h)} (D : CycleData G N Δ p c seed U)

include D

/-- At every cycle and every pair of bands, the state and axis bands and the primitive regularity
hold. -/
private theorem at_pair (n : ℕ) (hn : N ≤ n) (m : ℕ) (hm : N ≤ m) (k : ℕ)
    (hk : D.atlas.index n + k = D.atlas.index m) (j : ℕ) :
    CycleStateCoherence.StateBand G (overlap G.h U.carrier n m) n m k
      (CycleState.iterate p c seed j).state ∧
    CycleStateCoherence.AxisBand G (overlap G.h U.carrier n m) n m k
      (CycleState.iterate p c seed j).axisymmetricAlias ∧
    MeanStateRegularity.PrimitiveData U G.inner G.outer c (CycleState.iterate p c seed j).state :=
  CycleStateCoherence.iterate_state_axis G p c seed D.realizes
    (overlap_open G.h U.isOpen n m) inter_subset_left n m k
    (by simpa only [D.index_eq] using hk) (fun _ hx ↦ hx.2)
    (D.context n hn m hm k hk) (D.seed_state n hn m hm k hk) (D.seed_axis n hn m hm k hk)
    D.primitive D.rank D.covariance_particular D.covariance_signed (D.waves n hn m hm k hk) j

/-- Every state of the recurrence has state overlap. -/
theorem state_overlap (j : ℕ) :
    D.atlas.StateOverlap U.carrier (CycleState.iterate p c seed j).state :=
  fun n hn m hm k hk ↦ (D.at_pair n hn m hm k hk j).1

/-- Every state of the recurrence has primitive regularity. -/
theorem primitives (j : ℕ) :
    MeanStateRegularity.PrimitiveData U G.inner G.outer c (CycleState.iterate p c seed j).state :=
  (D.at_pair N le_rfl N le_rfl 0 (by simp) j).2.2

/-- The inner gauge radius of every cycle is that of the geometry. -/
private theorem inner_eq (j : ℕ) :
    (p j).gauge.radial.inner = G.inner := by rw [(D.realizes j).gauge]; rfl

/-- The outer gauge radius of every cycle is that of the geometry. -/
private theorem outer_eq (j : ℕ) :
    (p j).gauge.radial.outer = G.outer := by rw [(D.realizes j).gauge]; rfl

/-- Every state of the recurrence satisfies the rank geometry. -/
theorem rank_geometry (j : ℕ) :
    LocalRankDefect.RankGeometry (p j).gauge (p j).rank U.carrier c
      (CycleState.iterate p c seed j).state := by
  rw [(D.realizes j).gauge, (D.realizes j).rank]
  exact MeanStageRegularity.rankGeometry_of_primitiveData (D.primitives j) G.inner_pos
    G.inner_lt_outer D.rank

/-- Every stage of the recurrence has its stage primitives. -/
theorem stage_primitives (j : ℕ) :
    CycleStateCoherence.StagePrimitives G (p j) (CycleState.iterate p c seed j).coefficients c
      (CycleState.iterate p c seed j).state U := by
  apply CycleStateCoherence.stage_primitives (D.realizes j)
  · simpa only [D.inner_eq, D.outer_eq] using D.primitives j
  · simpa only [D.inner_eq, D.outer_eq] using D.covariance_particular j
  · simpa only [D.inner_eq, D.outer_eq] using D.covariance_signed j
  · exact D.rank_geometry j

/-- Every stage of the recurrence is transported between overlapping bands. -/
private theorem stage_transport (j : ℕ) (n : ℕ) (hn : N ≤ n) (m : ℕ) (hm : N ≤ m) (k : ℕ)
    (hk : D.atlas.index n + k = D.atlas.index m) :
    CycleStateCoherence.CycleTransport G (p j) (CycleState.iterate p c seed j).coefficients c
      (CycleState.iterate p c seed j).state (overlap G.h U.carrier n m) n m k := by
  apply CycleStateCoherence.cycle_transport (D.realizes j) (overlap_open G.h U.isOpen n m)
    inter_subset_left n m k (by simpa only [D.index_eq] using hk) (fun _ hx ↦ hx.2)
    (D.context n hn m hm k hk) (D.state_overlap j n hn m hm k hk)
  · simpa only [D.inner_eq, D.outer_eq] using D.primitives j
  · simpa only [D.inner_eq, D.outer_eq] using D.covariance_particular j
  · simpa only [D.inner_eq, D.outer_eq] using D.covariance_signed j
  · exact D.rank_geometry j
  · exact D.waves n hn m hm k hk j

/-- The temporal potential of cycle `j`, after the signed insertion. -/
noncomputable def temporalScalar (_D : CycleData G N Δ p c seed U) (j : ℕ) : Scalar :=
  VariableGaugeMean.temporalPotential (p j).gauge (p j).timeExponent (p j).commonIndex c
    ((p j).afterSigned (CycleState.iterate p c seed j).coefficients c
      (CycleState.iterate p c seed j).state)

/-- The rank potential of cycle `j`, after the temporal insertion. -/
noncomputable def rankScalar (_D : CycleData G N Δ p c seed U) (j : ℕ) : Scalar :=
  VariableGaugeMean.rankPotential (p j).gauge (p j).rank c
    ((p j).afterTemporal (CycleState.iterate p c seed j).coefficients c
      (CycleState.iterate p c seed j).state)

/-- The gauge of every cycle has gauge overlap. -/
private theorem gauge_overlap (j : ℕ) : D.atlas.GaugeOverlap U.carrier (p j).gauge :=
  fun n _ m _ k hk ↦ (D.realizes j).gauge_on n m k (by simpa only [D.index_eq] using hk)
    (fun s hs ↦ U.time_pos s hs.1)

/-- The rank data of every cycle have rank overlap. -/
private theorem rank_overlap_data (j : ℕ) : D.atlas.RankOverlap U.carrier (p j).rank :=
  fun n _ m _ ↦ (D.realizes j).rank_on n m (fun s hs ↦ U.time_pos s hs.1)

/-- The state after the signed insertion has state overlap. -/
private theorem signed_overlap (j : ℕ) : D.atlas.StateOverlap U.carrier
    ((p j).afterSigned (CycleState.iterate p c seed j).coefficients c
      (CycleState.iterate p c seed j).state) :=
  fun n hn m hm k hk ↦ (D.stage_transport j n hn m hm k hk).signed

/-- The state after the temporal insertion has state overlap. -/
private theorem temporalState_overlap (j : ℕ) : D.atlas.StateOverlap U.carrier
    ((p j).afterTemporal (CycleState.iterate p c seed j).coefficients c
      (CycleState.iterate p c seed j).state) :=
  fun n hn m hm k hk ↦ (D.stage_transport j n hn m hm k hk).temporal

/-- The temporal potential of every cycle obeys the overlap law. -/
theorem temporalScalar_overlap (j : ℕ) :
    D.atlas.OverlapLaw U.carrier (CoordinateAlgebra.A G.h - 1 / 2) (D.temporalScalar j) := by
  have H := D.atlas.temporal_overlap U (p j).gauge c _ D.context (D.signed_overlap j)
    (D.gauge_overlap j) (D.stage_primitives j).signed (D.realizes j).inner_pos
    (D.realizes j).exponent_pos (D.realizes j).length rfl
  simpa only [temporalScalar, (D.realizes j).timeExponent, (D.realizes j).index, D.index_eq] using H

/-- The rank potential of every cycle obeys the overlap law. -/
theorem rankScalar_overlap (j : ℕ) :
    D.atlas.OverlapLaw U.carrier (CoordinateAlgebra.A G.h - 1 / 2) (D.rankScalar j) :=
  D.atlas.rank_overlap U (p j).gauge (p j).rank c _ D.context (D.temporalState_overlap j)
    (D.gauge_overlap j) (D.rank_overlap_data j) (D.stage_primitives j).temporal
    (D.stage_primitives j).rankGeometry

/-- The coherent family of the temporal potential of cycle `j`. -/
noncomputable def temporalFamily (j : ℕ) := D.atlas.family (D.temporalScalar_overlap j)
/-- The coherent family of the rank potential of cycle `j`. -/
noncomputable def rankFamily (j : ℕ) := D.atlas.family (D.rankScalar_overlap j)

/-- The temporal potential of every cycle is a moving field. -/
theorem temporal_moving (j : ℕ) :
    GaugeMomentBalances.MovingField U G.inner G.outer (D.temporalScalar j) := by
  have he := temporalPotential_moving U (p j).gauge c _ (D.stage_primitives j).signed
    (D.realizes j).inner_pos (D.realizes j).exponent_pos (D.realizes j).length rfl
    (p j).timeExponent (p j).commonIndex
  simp only [D.inner_eq, D.outer_eq] at he ⊢
  exact he

/-- The rank potential of every cycle is a moving field. -/
theorem rank_moving (j : ℕ) :
    GaugeMomentBalances.MovingField U G.inner G.outer (D.rankScalar j) := by
  have he := rankPotential_moving U (p j).gauge (p j).rank c _ (D.stage_primitives j).rankGeometry
    (D.realizes j).length
  simp only [D.inner_eq, D.outer_eq] at he ⊢
  exact he

/-- If reconstruction fixes the seed pressure, it fixes the pressure of every state. -/
theorem reconstructed
    (hseed : (VariableGaugeMean.reconstructState G.gauge c seed.state).pressure =
      seed.state.pressure)
    (j : ℕ) :
    (VariableGaugeMean.reconstructState G.gauge c (CycleState.iterate p c seed j).state).pressure =
      (CycleState.iterate p c seed j).state.pressure := by
  cases j with
  | zero => exact hseed
  | succ j =>
      have he := (p j).next_reconstructed (CycleState.iterate p c seed j).coefficients c
        (CycleState.iterate p c seed j).state
      simp only [(D.realizes j).gauge] at he ⊢
      exact he

/-- If reconstruction fixes the seed pressure, the pressure of every state is a moving field. -/
private theorem pressure_moving
    (hseed : (VariableGaugeMean.reconstructState G.gauge c seed.state).pressure =
      seed.state.pressure)
    (j : ℕ) :
    GaugeMomentBalances.MovingField U G.inner G.outer
      (CycleState.iterate p c seed j).state.pressure :=
  (D.primitives j).pressure G.inner_pos (ChartScales.radialExponent_pos G.h G.h_pos.le)
    (fun _ ↦ rfl) (D.reconstructed hseed j)

end CycleData

/-! ## Concrete initialization of the overlap-preserving recurrence -/

/-- The cycle geometry of the initialization. -/
noncomputable def initialGeometry : CycleStateCoherence.Geometry where
  h := h
  inner := PrimaryTargetBounds.leftRadius nominal
  outer := PrimaryTargetBounds.rightRadius nominal
  frequency := 1
  rankAmplitude := rankAmplitude
  rankShape := outgoing.data.core.lam
  rankInner := rankInner
  rankOuter := rankOuter
  operatorInner := PrimaryTargetBounds.leftRadius nominal
  operatorOuter := PrimaryTargetBounds.rightRadius nominal
  index := CorrectionInitialization.CommonWindow.index h
  h_pos := outgoing.data.h_pos
  h_lt_half := outgoing.data.h_lt_half
  inner_pos := PrimaryTargetBounds.leftRadius_pos nominal
  inner_lt_outer := PrimaryTargetBounds.radii_ordered nominal
  operator_lt := PrimaryTargetBounds.radii_ordered nominal

/-- The gauge of the initial geometry is the common gauge. -/
theorem initialGeometry_gauge : initialGeometry.gauge = commonGauge :=
  SelectedInitialCoherence.commonGauge_eq_similarity.symm

/-- The rank data of the initial geometry are the initial rank data. -/
private theorem initialGeometry_rank : initialGeometry.rank = rankData := rfl

/-- The parameters built from the initial geometry realize it. -/
theorem initial_realizes {ι : Type} (B : ℕ)
    (particular : ι → ParticularParameters CycleSlow)
    (signed : ι → PeriodizedSignedParameters CyclePoint TorusInverse.Frequency) :
    CycleStateCoherence.Realizes initialGeometry
      (CycleParameters.ofGeometry SelectedInitialization.geometry h
        (CorrectionInitialization.CommonWindow.index h) SelectedInitialization.axial particular
          signed rankData)
      (commonContext B) := by
  refine ⟨initialGeometry_gauge.symm, rfl, rfl, rfl, rfl, rfl⟩

/-- The inputs of the initialized recurrence. Only the wave insertions remain inputs; the seed
overlap and primitive regularity come from the constructed initialization. -/
structure InitialCycleInput (B N0 N : ℕ)
    (p : ℕ → CycleParameters (SelectedInitialization.Index B N0)) : Prop where
  /-- Every correction cycle realizes the fixed initialization geometry and context. -/
  realizes : ∀ j, CycleStateCoherence.Realizes initialGeometry (p j) (commonContext B)
  /-- The initialized particular covariance increments are moving fields at every cycle. -/
  covariance_particular : ∀ j,
    let x := CycleState.iterate p (commonContext B)
      (SelectedInitialization.initialCycleState B N0) j
    ∀ i l, GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer
      (SignedMeanGain.covarianceIncrement x.state.oscillation
        ((p j).particularVelocity x.coefficients (commonContext B) x.state) i l)
  /-- The initialized signed covariance increments are moving fields at every cycle. -/
  covariance_signed : ∀ j,
    let x := CycleState.iterate p (commonContext B)
      (SelectedInitialization.initialCycleState B N0) j
    ∀ i l, GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer
      (SignedMeanGain.covarianceIncrement
        ((p j).afterParticular x.coefficients (commonContext B) x.state).oscillation
        ((p j).signedVelocity x.coefficients (commonContext B) x.state) i l)
  /-- The initialized cycle waves agree on every compatible late-band overlap. -/
  waves : ∀ n ≥ N, ∀ m ≥ N, ∀ k,
    CorrectionInitialization.CommonWindow.index h n + k =
      CorrectionInitialization.CommonWindow.index h m →
    ∀ j,
      let x := CycleState.iterate p (commonContext B)
        (SelectedInitialization.initialCycleState B N0) j
      CycleStateCoherence.CycleWavesOn initialGeometry (p j) x.coefficients
        (commonContext B) x.state
        (overlap h standardRegion.carrier n m) n m k

/-- The recurrence data of the initialization. -/
noncomputable def initialCycleData {B N0 N : ℕ}
    {p : ℕ → CycleParameters (SelectedInitialization.Index B N0)} (H : InitialCycleInput B N0 N p) :
    CycleData initialGeometry N (CorrectionInitialization.CommonWindow.gap h) p (commonContext B)
      (SelectedInitialization.initialCycleState B N0) standardRegion where
  atlas := initialAtlas N
  index_eq := rfl
  realizes := H.realizes
  context := initial_context_overlap B N
  seed_state := initialized_overlap B N0 N
  seed_axis := by
    intro n hn m hm k hk x hx i
    have He := SelectedInitialCoherence.initialized_alias_band B N0 n m k hk hx 0 i
    rw [SelectedInitialCoherence.initialized_aliases] at He
    exact He
  primitive := SelectedInitialCoherence.initialized_primitive B N0
  rank := by
    rw [initialGeometry_gauge, initialGeometry_rank]
    exact SelectedInitialCoherence.rank_geometry_of_primitive B _
      (SelectedInitialCoherence.initialized_primitive B N0)
  covariance_particular := H.covariance_particular
  covariance_signed := H.covariance_signed
  waves := H.waves

/-! ## The increments and their physical representatives -/

/-- The overlap law is closed under addition. -/
theorem Atlas.OverlapLaw.add {h d : ℝ} {N Δ : ℕ} {A : Atlas h N Δ}
    {U : Set Plane} {f g : Scalar} (Hf : A.OverlapLaw U d f) (Hg : A.OverlapLaw U d g) :
    A.OverlapLaw U d (f + g) := fun n hn m hm k hk x hx ↦ by
  simp only [Pi.add_apply, Hf n hn m hm k hk x hx, Hg n hn m hm k hk x hx, mul_add]

/-- The overlap law is closed under subtraction. -/
theorem Atlas.OverlapLaw.sub {h d : ℝ} {N Δ : ℕ} {A : Atlas h N Δ}
    {U : Set Plane} {f g : Scalar} (Hf : A.OverlapLaw U d f) (Hg : A.OverlapLaw U d g) :
    A.OverlapLaw U d (f - g) := fun n hn m hm k hk x hx ↦ by
  simp only [Pi.sub_apply, Hf n hn m hm k hk x hx, Hg n hn m hm k hk x hx, mul_sub]

/-- The physical field is additive. -/
private theorem Atlas.physical_add {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (d : ℝ) (f g : Scalar) :
    A.physical U d (f + g) = A.physical U d f + A.physical U d g := by
  classical
  funext z
  by_cases hz : ∃ n, A.Valid U z n
  · simp only [Atlas.physical, dite_eq_left hz, Pi.add_apply, mul_add]
  · simp only [Atlas.physical, dite_eq_right hz, Pi.add_apply, zero_add]

/-- The coherent family of the initial stream, the sum of the temporal and rank potentials. -/
noncomputable def initialStreamFamily (B N0 N : ℕ) :=
  (initialAtlas N).family ((initialTemporal_overlap B N0 N).add (initialRank_overlap B N0 N))

/-- The initial stream is a moving field. -/
theorem initialStream_moving (B N0 : ℕ) :
    GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (initialTemporalScalar B N0 + initialRankScalar B N0) :=
  MeanStateRegularity.MovingField.add (initialTemporal_moving B N0) (initialRank_moving B N0)

namespace CycleData

variable {ι : Type} {G : CycleStateCoherence.Geometry} {N Δ : ℕ}
    {p : ℕ → CycleParameters ι} {c : Context Point} {seed : CycleState ι}
    {U : LocalSignedRequest.SlowRegion (2 * G.h)} (D : CycleData G N Δ p c seed U)

/-- The coherent family of the stream of cycle `j`. -/
noncomputable def streamFamily (j : ℕ) :=
  D.atlas.family ((D.temporalScalar_overlap j).add (D.rankScalar_overlap j))

/-- The coherent family of the angular increment of cycle `j`. -/
noncomputable def angularIncrementFamily (j : ℕ) :=
  D.atlas.family (((D.state_overlap (j+1)).angular).sub ((D.state_overlap j).angular))

/-- The coherent family of the pressure increment of cycle `j`. -/
noncomputable def pressureIncrementFamily (j : ℕ) :=
  D.atlas.family (((D.state_overlap (j+1)).pressure).sub ((D.state_overlap j).pressure))

/-- The native angular increment is the sum of the temporal and rank increments. -/
private theorem angularIncrement_native (j : ℕ) :
    (D.angularIncrementFamily j).native =
      ((p j).temporalIncrement (CycleState.iterate p c seed j).coefficients c
        (CycleState.iterate p c seed j).state).angular +
      ((p j).rankIncrement (CycleState.iterate p c seed j).coefficients c
        (CycleState.iterate p c seed j).state).angular := by
  change ((p j).next (CycleState.iterate p c seed j).coefficients c
    (CycleState.iterate p c seed j).state).mean.angular -
      (CycleState.iterate p c seed j).state.mean.angular = _
  rw [CycleParameters.next_mean]
  change (_ + _) + _ - _ = _
  abel

/-- The angular increment is a moving field. -/
theorem angularIncrement_moving (j : ℕ) :
    GaugeMomentBalances.MovingField U G.inner G.outer (D.angularIncrementFamily j).native :=
  MeanStateRegularity.MovingField.sub (D.primitives (j+1)).mean.angular
    (D.primitives j).mean.angular

/-- If reconstruction fixes the seed pressure, the pressure increment is a moving field. -/
theorem pressureIncrement_moving
    (hseed : (VariableGaugeMean.reconstructState G.gauge c seed.state).pressure =
      seed.state.pressure)
    (j : ℕ) :
    GaugeMomentBalances.MovingField U G.inner G.outer (D.pressureIncrementFamily j).native :=
  MeanStateRegularity.MovingField.sub (D.pressure_moving hseed (j+1)) (D.pressure_moving hseed j)

/-- The stream of every cycle is a moving field. -/
theorem stream_moving (j : ℕ) :
    GaugeMomentBalances.MovingField U G.inner G.outer (D.streamFamily j).native :=
  MeanStateRegularity.MovingField.add (D.temporal_moving j) (D.rank_moving j)

end CycleData

/-! ## Native jets along the initialized run -/

section RunJets

variable {B N0 N : ℕ} {p : ℕ → CycleParameters (SelectedInitialization.Index B N0)}
    (H : InitialCycleInput B N0 N p)

/-- Increment bounds of order `α` give native jets of order `h * α` for the angular increment. -/
theorem angularIncrement_nativeJets (j : ℕ) (hN : 1 ≤ N) {α : ℝ}
    (HT : MeanIncrementBounds.IncrementBounds SelectedInitialMean.strip α
      ((p j).temporalIncrement
        (CycleState.iterate p (commonContext B)
          (SelectedInitialization.initialCycleState B N0) j).coefficients
        (commonContext B) (CycleState.iterate p (commonContext B)
          (SelectedInitialization.initialCycleState B N0) j).state))
    (HR : MeanIncrementBounds.IncrementBounds SelectedInitialMean.strip α
      ((p j).rankIncrement
        (CycleState.iterate p (commonContext B)
          (SelectedInitialization.initialCycleState B N0) j).coefficients
        (commonContext B) (CycleState.iterate p (commonContext B)
          (SelectedInitialization.initialCycleState B N0) j).state)) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * α)
      ((initialCycleData H).angularIncrementFamily j).native := by
  apply initial_nativeJets_of_class ((initialCycleData H).angularIncrement_moving j) _ N hN
  erw [CycleData.angularIncrement_native]
  exact HT.angular.add HR.angular

/-- A pressure difference in the mean class of order `α` gives native jets of order `h * α` for the
pressure increment. -/
theorem pressureIncrement_nativeJets (j : ℕ) (hN : 1 ≤ N) {α : ℝ}
    (HC : WeightedClasses.MeanClass SelectedInitialMean.strip α
      ((CycleState.iterate p (commonContext B)
          (SelectedInitialization.initialCycleState B N0) (j + 1)).state.pressure -
        (CycleState.iterate p (commonContext B)
          (SelectedInitialization.initialCycleState B N0) j).state.pressure)) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * α)
      ((initialCycleData H).pressureIncrementFamily j).native := by
  have hs : (VariableGaugeMean.reconstructState initialGeometry.gauge (commonContext B)
      (SelectedInitialization.initialCycleState B N0).state).pressure =
      (SelectedInitialization.initialCycleState B N0).state.pressure := by
    rw [initialGeometry_gauge]
    rfl
  exact initial_nativeJets_of_class ((initialCycleData H).pressureIncrement_moving hs j) HC N hN

end RunJets

/-! ## Cartesian chart values and curls -/

/-- On a Cartesian chart the physical field is the rescaled band value at the chart point. -/
private theorem Atlas.field_on_chart {h d : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {f : Scalar} (H : A.OverlapLaw U d f)
    {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) (n : ℕ) (hn : N ≤ n)
    {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n (A.gap n) w).2.1 ∈ U)
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a j) :
    (A.family H).field w = ChartScales.Q n ^ (-d) * f n
      (SelectedMeanPotentialRealization.chartPoint
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n))
        (PhysicalCurlCovariance.polarCoordinates a j w)) := by
  have hc := SelectedMeanPotentialRealization.chartPoint_eq_graph ha j h n (A.gap n)
    (Nat.sub_le _ _) hw
  rw [A.index_eq hn] at hc
  rw [(A.family H).field_eq n hn ht hu]
  change ChartScales.Q n ^ (-d) * f n (PhysicalMeanJetBounds.graph h n (A.gap n) w) = _
  rw [hc]

/-- On a Cartesian chart the angular field is the rescaled band value of the angular component. -/
theorem Atlas.angular_field {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {f : Scalar} (H : A.OverlapLaw U (CoordinateAlgebra.A h) f)
    {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) (n : ℕ) (hn : N ≤ n)
    {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n (A.gap n) w).2.1 ∈ U)
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a j) :
    (A.family H).angularField w =
      let G := PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n)
      CyclePhysicalPrefixes.polarVelocityMap a j
        (CyclePhysicalPrefixes.velocityMap G (fun x ↦ ![0, f n x.1, 0])) w := by
  have hz := SelectedMeanPotentialRealization.polarCoordinates_valid ha j hw
  have hb := SelectedMeanPotentialRealization.polarCoordinates_back ha j hw
  have hf := A.field_on_chart H ha j n hn ht hu hw
  change (A.family H).field w • PhysicalMeanJetBounds.angularVector
    (PhysicalGraphBounds.radialProjection w) = _
  rw [hf, ← hb, SelectedMeanPotentialRealization.angularVector_forward hz.1,
    SelectedMeanPotentialRealization.polar_forward ha j _ hz]
  simp only [CyclePhysicalPrefixes.velocityMap, LinearMap.coe_mk, AddHom.coe_mk,
    PhysicalResidualTZ.velocityTZ, PhysicalResidualBridge.ScaledGraph.velocity,
    PhysicalResidualBridge.commonGraph, SelectedMeanPotentialRealization.chartPoint,
    PhysicalResidualTZ.graphMapTZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, mul_zero, AxisymmetricResidual.pack, zero_smul, zero_add]
  simp [PhysicalCurlCovariance.polarCoordinates_forward ha j hz]

/-- On a Cartesian chart the pressure field is the rescaled band value. -/
theorem Atlas.pressure_field {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {f : Scalar} (H : A.OverlapLaw U (2 * CoordinateAlgebra.A h) f)
    {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) (n : ℕ) (hn : N ≤ n)
    {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n (A.gap n) w).2.1 ∈ U)
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a j) :
    (A.family H).field w =
      let G := PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n)
      CyclePhysicalPrefixes.polarPressureMap a j
        (CyclePhysicalPrefixes.pressureMap G (fun x ↦ f n x.1)) w := by
  rw [A.field_on_chart H ha j n hn ht hu hw]
  change ChartScales.Q n ^ (-(2 * CoordinateAlgebra.A h)) * _ =
    (ChartScales.Q n ^ (-CoordinateAlgebra.A h)) ^ 2 * _
  congr 1
  cas using ChartScales.Q_pos n

/-- The field of a sum family is the sum of the fields. -/
private theorem Atlas.family_add_field {h d : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {f g : Scalar} (Hf : A.OverlapLaw U d f) (Hg : A.OverlapLaw U d g) :
    (A.family (Hf.add Hg)).field = (A.family Hf).field + (A.family Hg).field := by
  funext w
  exact congrFun (A.physical_add U d f g) (PhysicalMeanJetBounds.physicalPoint h w)

/-- The angular field of a sum family is the sum of the angular fields. -/
private theorem Atlas.family_add_angular {h d : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {f g : Scalar} (Hf : A.OverlapLaw U d f) (Hg : A.OverlapLaw U d g) :
    (A.family (Hf.add Hg)).angularField = (A.family Hf).angularField +
      (A.family Hg).angularField := by
  funext w
  simp only [PhysicalMeanJetBounds.CoherentFamily.angularField, A.family_add_field Hf Hg,
    Pi.add_apply, add_smul]

/-- The initial stream angular field is the sum of the temporal and rank angular fields. -/
theorem initialStream_angularField (B N0 N : ℕ) :
    (initialStreamFamily B N0 N).angularField =
      (initialTemporalFamily B N0 N).angularField + (initialRankFamily B N0 N).angularField :=
  (initialAtlas N).family_add_angular (initialTemporal_overlap B N0 N) (initialRank_overlap B N0 N)

namespace CycleData

variable {ι : Type} {G : CycleStateCoherence.Geometry} {N Δ : ℕ}
    {p : ℕ → CycleParameters ι} {c : Context Point} {seed : CycleState ι}
    {U : LocalSignedRequest.SlowRegion (2 * G.h)} (D : CycleData G N Δ p c seed U)

/-- The stream angular field is the sum of the temporal and rank angular fields. -/
theorem stream_angularField (j : ℕ) :
    (D.streamFamily j).angularField = (D.temporalFamily j).angularField +
      (D.rankFamily j).angularField :=
  D.atlas.family_add_angular (D.temporalScalar_overlap j) (D.rankScalar_overlap j)

end CycleData

/-! ## Temporal-source and debt class inputs -/

section SourceClasses

variable {B N0 N : ℕ} {p : ℕ → CycleParameters (SelectedInitialization.Index B N0)}
    (H : InitialCycleInput B N0 N p)

/-- The temporal family of cycle `j` has native jets of order `h * α` when the axial residual after
the signed insertion lies in the mean class of order `α`. -/
theorem cycleTemporal_nativeJets (j : ℕ) (hN : 1 ≤ N) {α : ℝ}
    (HC : WeightedClasses.MeanClass SelectedInitialMean.strip α
      (((p j).afterSigned
        (CycleState.iterate p (commonContext B)
          (SelectedInitialization.initialCycleState B N0) j).coefficients
        (commonContext B) (CycleState.iterate p (commonContext B)
          (SelectedInitialization.initialCycleState B N0) j).state).axialResidual
        (commonContext B))) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * α)
      ((initialCycleData H).temporalFamily j).native := by
  have hg : (p j).gauge = commonGauge := (H.realizes j).gauge.trans initialGeometry_gauge
  have HP := ((initialCycleData H).stage_primitives j).signed
  rw [hg] at HP
  refine initial_nativeJets_of_class ((initialCycleData H).temporal_moving j) ?_ N hN
  change WeightedClasses.MeanClass SelectedInitialMean.strip α
    (VariableGaugeMean.temporalPotential (p j).gauge (p j).timeExponent (p j).commonIndex _ _)
  rw [hg, (H.realizes j).timeExponent, (H.realizes j).index]
  exact temporalPotential_class HP (by rw [← hg]; rfl) HC

/-- The rank family of cycle `j` has native jets of order `h * α` when the debt after the temporal
insertion lies in the unweighted class of order `α`. -/
theorem cycleRank_nativeJets (j : ℕ) (hN : 1 ≤ N) {α : ℝ}
    (HC : WeightedClasses.UnweightedClass SelectedInitialMean.slowStrip α
      (CorrectionState.debt (commonContext B)
        ((p j).afterTemporal
          (CycleState.iterate p (commonContext B)
            (SelectedInitialization.initialCycleState B N0) j).coefficients
          (commonContext B) (CycleState.iterate p (commonContext B)
            (SelectedInitialization.initialCycleState B N0) j).state))) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * α)
      ((initialCycleData H).rankFamily j).native := by
  have hg : (p j).gauge = commonGauge := (H.realizes j).gauge.trans initialGeometry_gauge
  have hr : (p j).rank = rankData := (H.realizes j).rank.trans initialGeometry_rank
  have HG := ((initialCycleData H).stage_primitives j).rankGeometry
  rw [hg, hr] at HG
  refine initial_nativeJets_of_class ((initialCycleData H).rank_moving j) ?_ N hN
  change WeightedClasses.MeanClass SelectedInitialMean.strip α
    (VariableGaugeMean.rankPotential (p j).gauge (p j).rank _ _)
  rw [hg, hr]
  exact rankPotential_class HG HC

end SourceClasses

/-! ## The combined stream realizes the two mean increments -/

/-- On a Cartesian chart the curl of the stream of a sum family is the velocity map of the band
meridional components. -/
private theorem Atlas.stream_add_curl {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} (hU : IsOpen U) {f g : Scalar}
    (Hf : A.OverlapLaw U (CoordinateAlgebra.A h - 1 / 2) f)
    (Hg : A.OverlapLaw U (CoordinateAlgebra.A h - 1 / 2) g)
    (hf : ∀ n ≥ N, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U))
    (hg : ∀ n ≥ N, ContDiffOn ℝ ∞ (g n) (PhysicalMeanDomain.slowDomain U))
    {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) (n : ℕ) (hn : N ≤ n)
    {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n (A.gap n) w).2.1 ∈ U)
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a j) :
    SpatialCurl.spatialCurl (A.family (Hf.add Hg)).angularField w =
      let G := PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n)
      CyclePhysicalPrefixes.polarVelocityMap a j (CyclePhysicalPrefixes.velocityMap G
        (SelectedMeanPotentialRealization.meridional G (f n) +
          SelectedMeanPotentialRealization.meridional G (g n))) w := by
  have hfg := SelectedMeanPotentialRealization.coherent_angularField_germ ha j (A.family Hf) hU
    n hn ht hu hw
  have hgg := SelectedMeanPotentialRealization.coherent_angularField_germ ha j (A.family Hg) hU
    n hn ht hu hw
  change (A.family Hf).angularField =ᶠ[𝓝 w] SelectedMeanPotentialRealization.cartesianPotential a j
    (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - A.gap n))
      (f n) at hfg
  change (A.family Hg).angularField =ᶠ[𝓝 w] SelectedMeanPotentialRealization.cartesianPotential a j
    (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - A.gap n))
      (g n) at hgg
  rw [A.index_eq hn] at hfg hgg
  have hsum := hfg.add hgg
  change (A.family Hf).angularField + (A.family Hg).angularField =ᶠ[𝓝 w]
    SelectedMeanPotentialRealization.cartesianPotential a j
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n)) (f n) +
      SelectedMeanPotentialRealization.cartesianPotential a j
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n)) (g n) at hsum
  rw [← A.family_add_angular Hf Hg] at hsum
  rw [SpatialCurl.spatialCurl_eq_of_eventuallyEq hsum]
  apply SelectedMeanPotentialRealization.cartesianPotential_add_curl ha j _
    (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) _ _ hw
  · have hc := SelectedMeanPotentialRealization.chartPoint_eq_graph ha j h n (A.gap n)
      (Nat.sub_le _ _) hw
    rw [A.index_eq hn] at hc
    rw [hc]
    exact (hf n hn).contDiffAt ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hu)
  · have hc := SelectedMeanPotentialRealization.chartPoint_eq_graph ha j h n (A.gap n)
      (Nat.sub_le _ _) hw
    rw [A.index_eq hn] at hc
    rw [hc]
    exact (hg n hn).contDiffAt ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hu)

/-- The common gauge matches the common context in every band. -/
private theorem initialGauge_matches (B n : ℕ) :
    SelectedMeanPotentialRealization.GaugeMatches commonGauge (commonContext B)
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (CorrectionInitialization.CommonWindow.index h n)) n := by
  rw [SelectedInitialCoherence.commonGauge_eq_similarity]
  exact SelectedMeanPotentialRealization.similarityGauge_matches h _ _ _ _ (commonContext B) n rfl

/-- The curl of the initial stream is the polar velocity of the meridional components of the
initialized mean. -/
theorem initialStream_curl (B N0 N n : ℕ) (hn : N ≤ n)
    {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) {w : SpaceTime}
    (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n ((initialAtlas N).gap n) w).2.1 ∈ standardRegion.carrier)
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a j) :
    SpatialCurl.spatialCurl (initialStreamFamily B N0 N).angularField w =
      CyclePhysicalPrefixes.polarVelocityMap a j (CyclePhysicalPrefixes.velocityMap
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
          (CorrectionInitialization.CommonWindow.index h n))
        (CyclePhysicalPrefixes.meridionalComponents
          (SelectedInitialCoherence.initialized B N0).mean n)) w := by
  unfold initialStreamFamily
  rw [(initialAtlas N).stream_add_curl standardRegion.isOpen
    (initialTemporal_overlap B N0 N) (initialRank_overlap B N0 N)
    (fun n _ ↦ (initialTemporal_moving B N0).smooth n)
      (fun n _ ↦ (initialRank_moving B N0).smooth n)
    ha j n hn ht hu hw]
  dsimp only [initialAtlas, commonAtlas, initialTemporalScalar, initialRankScalar]
  rw [SelectedMeanPotentialRealization.meridional_temporal commonGauge h
    (CorrectionInitialization.CommonWindow.index h) (commonContext B)
      (SelectedInitialCoherence.primary B N0)
    _ n (initialGauge_matches B n),
    SelectedMeanPotentialRealization.meridional_rank commonGauge rankData (commonContext B)
      (SelectedInitialCoherence.temporal B N0) _ n (initialGauge_matches B n)]
  rw [← SelectedMeanPotentialRealization.meridionalComponents_updated]
  have hi := SelectedMeanPotentialRealization.initializedBands_mean commonGauge rankData h
    (CorrectionInitialization.CommonWindow.index h) (commonContext B)
    (activeLabels standardRegion B N0) (SelectedInitialCoherence.pieces B N0)
    (SelectedInitialCoherence.baseError B)
  change (SelectedInitialCoherence.initialized B N0).mean = _ at hi
  rw [hi]
  rfl

/-- The curl of the stream of cycle `k` is the polar velocity of the two mean increments. -/
theorem cycleStream_curl {B N0 N : ℕ} {p : ℕ → CycleParameters (SelectedInitialization.Index B N0)}
    (H : InitialCycleInput B N0 N p) (k n : ℕ) (hn : N ≤ n)
    {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) {w : SpaceTime}
    (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n ((initialAtlas N).gap n) w).2.1 ∈ standardRegion.carrier)
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a j) :
    SpatialCurl.spatialCurl ((initialCycleData H).streamFamily k).angularField w =
      let x := CycleState.iterate p (commonContext B)
        (SelectedInitialization.initialCycleState B N0) k
      CyclePhysicalPrefixes.polarVelocityMap a j (CyclePhysicalPrefixes.velocityMap
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
          (CorrectionInitialization.CommonWindow.index h n))
        (CyclePhysicalPrefixes.meridionalComponents
          ((p k).temporalIncrement x.coefficients (commonContext B) x.state) n +
          CyclePhysicalPrefixes.meridionalComponents
            ((p k).rankIncrement x.coefficients (commonContext B) x.state) n)) w := by
  let D := initialCycleData H
  have hg : (p k).gauge = commonGauge := (H.realizes k).gauge.trans initialGeometry_gauge
  have hm : SelectedMeanPotentialRealization.GaugeMatches (p k).gauge (commonContext B)
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (CorrectionInitialization.CommonWindow.index h n)) n := by
    rw [hg]
    exact initialGauge_matches B n
  have he := D.atlas.stream_add_curl standardRegion.isOpen (D.temporalScalar_overlap k)
    (D.rankScalar_overlap k)
    (fun n _ ↦ (D.temporal_moving k).smooth n) (fun n _ ↦ (D.rank_moving k).smooth n) ha j
      n hn ht hu hw
  dsimp only [CycleData.temporalScalar, CycleData.rankScalar, D, initialCycleData,
    initialAtlas, commonAtlas, initialGeometry] at he
  rw [SelectedMeanPotentialRealization.meridional_temporal (p k).gauge (p k).timeExponent
    (p k).commonIndex (commonContext B) _ _ n hm,
    SelectedMeanPotentialRealization.meridional_rank (p k).gauge (p k).rank (commonContext B) _
      _ n hm] at he
  simp only [CycleParameters.temporalIncrement, CycleParameters.rankIncrement,
    (H.realizes k).axial] at he ⊢
  exact he

end NavierStokes.SelectedMeanPhysicalData
