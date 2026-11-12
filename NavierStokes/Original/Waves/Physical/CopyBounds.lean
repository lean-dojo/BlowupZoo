/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Physical.ClassBounds
import NavierStokes.Waves.Periodic.PeriodizedWaveBounds

/-!
# Locally finite native copies of physical waves

A copy family attaches to every lattice copy `k` its own carrier (center and phase profiles) and
its own amplitude; the periodized wave of a wave index is the sum `∑' k` of the full copies, not
one amplitude under a single phase. When the copies are supported in closed, locally finite,
pairwise disjoint native cells, the sum agrees near each point with a single copy or vanishes,
so smoothness and support of the periodized waves reduce to single copies.

## Main definitions

* `CopyFamily`: waves with lattice copies, with `CopyFamily.periodized` and `CopyFamily.sum`.
* `SupportCells`: native support cells of a copy family.
* `CarrierBounds`: the phase-profile jet bounds used by the physical estimates of Lemma 9.8.
* `nativeSupportCells`: support cells from the native affine lattice charts.
* `vectorSum`: the real vector field of three scalar copy sums.

## Main results

* `copySum_pullback_germ_cover`: near each point the cell sum is a single term or vanishes.
* `CarrierBounds.profile_bound`: uniform jet bounds for the phase profiles.
-/

open NavierStokes.PhysicalGraphBounds (LiftPoint)

noncomputable section

namespace NavierStokes.PhysicalCopyBounds

open Set Function Filter ProblemStatement PhysicalWaveSum
open scoped Topology ContDiff BigOperators

section Germs

variable {X Y E I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E]

/-- If each `f i` is nonzero only where `φ` lands in the cell `i`, and `φ` is continuous at `x`,
then near `x` the cell sum `∑' k, f k` equals the term of the cell containing `φ x`, or vanishes
when `φ x` lies in no cell. -/
theorem copySum_pullback_germ_cover (K : PeriodizedWaveBounds.Cells Y I) (n : ℕ)
    (φ : X → Y) (f : I → X → E)
    (hs : ∀ i x, f i x ≠ 0 → φ x ∈ K.carrier n i)
    {x : X} (hφ : ContinuousAt φ x) :
    (∃ i, φ x ∈ K.carrier n i ∧ (fun y ↦ ∑' k, f k y) =ᶠ[𝓝 x] f i) ∨
      (fun y ↦ ∑' k, f k y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  classical
  have hn := hφ ((K.locallyFinite n).iInter_compl_mem_nhds (K.closed n) (φ x))
  by_cases hx : ∃ i, φ x ∈ K.carrier n i
  · obtain ⟨i, hi⟩ := hx
    refine Or.inl ⟨i, hi, ?_⟩
    filter_upwards [hn] with y hy
    refine tsum_eq_single i fun j hji ↦ ?_
    by_contra hne
    exact mem_iInter₂.mp hy j (fun hxj ↦ hji (K.unique n j i (φ x) hxj hi)) (hs j y hne)
  · refine Or.inr ?_
    filter_upwards [hn] with y hy
    suffices hz : ∀ i, f i y = 0 by simp only [hz, tsum_zero]
    intro i
    by_contra hne
    exact mem_iInter₂.mp hy i (fun hi ↦ hx ⟨i, hi⟩) (hs i y hne)

end Germs

/-- Waves with lattice copies: a cover gap per band label, and a carrier and an amplitude per copy
`k`. Centers and phase profiles may differ between copies. -/
structure CopyFamily (H : ℕ) (K : Type*) where
  /-- The cover gap of each band label. -/
  gap : BandLabel → ℕ
  /-- The carrier of each copy and band label. -/
  carrier : K → BandLabel → CarrierData
  /-- The common-cover amplitude of each copy and wave index. -/
  amplitude : K → WaveIndex H → LiftPoint → ℂ

/-- The single-copy wave family of copy `k`. -/
noncomputable def CopyFamily.copy {H : ℕ} {K : Type*} (f : CopyFamily H K) (k : K) :
    WaveFamily H := ⟨f.gap, f.carrier k, f.amplitude k⟩

/-- The wave of index `I` in copy `k`. -/
noncomputable def CopyFamily.term {H : ℕ} {K : Type*} (f : CopyFamily H K)
    (a h r0 : ℝ) (I : WaveIndex H) (k : K) : SpaceTime → ℂ :=
  (f.copy k).term a h r0 I

/-- The periodized wave `∑' k, term I k` of index `I`, each copy with its own phase. -/
noncomputable def CopyFamily.periodized {H : ℕ} {K : Type*} (f : CopyFamily H K)
    (a h r0 : ℝ) (I : WaveIndex H) (w : SpaceTime) : ℂ :=
  ∑' k, f.term a h r0 I k w

/-- The label sum `∑ᶠ I` of the periodized waves. -/
noncomputable def CopyFamily.sum {H : ℕ} {K : Type*} (f : CopyFamily H K)
    (a h r0 : ℝ) (w : SpaceTime) : ℂ :=
  ∑ᶠ I, f.periodized a h r0 I w

/-- Native support cells: for each band label a family of cells indexed by copies, containing the
support of the amplitude of that copy. -/
structure SupportCells {H : ℕ} {K : Type*} (f : CopyFamily H K) where
  /-- The cells of each band label, indexed by copies. -/
  cells : BandLabel → PeriodizedWaveBounds.Cells LiftPoint K
  /-- Each copy amplitude is supported inside its designated carrier cell. -/
  support : ∀ I k, support (f.amplitude k I) ⊆ (cells I.1).carrier I.1.val.1 k

variable {H Δ : ℕ} {K : Type*} {f : CopyFamily H K} {a b h r0 Z : ℝ}

/-- Where a copy is nonzero, its common lift lies in its cell. -/
theorem SupportCells.term_mem (hc : SupportCells f) (I : WaveIndex H) (k : K)
    (w : SpaceTime) (hw : f.term a h r0 I k w ≠ 0) :
    commonLift h I.1.val.1 (f.gap I.1) w ∈ (hc.cells I.1).carrier I.1.val.1 k :=
  hc.support I k (globalWave_ne_zero_amp hw)

/-- The common lift is continuous at points over the annulus. -/
theorem commonLift_continuousAt_of_annulus (ha : 0 < a) (n d : ℕ) {w : SpaceTime}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b) :
    ContinuousAt (commonLift h n d) w := by
  apply (commonLift_smoothAt h n d ?_).continuousAt
  exact PhysicalGraphBounds.scaledRadial_ne_zero
    (PhysicalGraphBounds.annulus_axisFree ha hw)

/-- On the closed support of a copy over the annulus, the common lift lies in the cell of that copy.
-/
theorem SupportCells.term_tsupport_mem (hc : SupportCells f)
    (ha : 0 < a) (I : WaveIndex H) (k : K) {w : SpaceTime}
    (hann : PhysicalGraphBounds.scaledRadial I.1.val.1 w ∈ PhysicalGraphBounds.annulus a b)
    (hw : w ∈ tsupport (f.term a h r0 I k)) :
    commonLift h I.1.val.1 (f.gap I.1) w ∈ (hc.cells I.1).carrier I.1.val.1 k :=
  closed_property_on_tsupport isOpen_univ (mem_univ w)
    (commonLift_continuousAt_of_annulus ha _ _ hann) ((hc.cells I.1).closed _ k)
    (fun y _ hy ↦ hc.term_mem I k y hy) hw

section WeightedInputs

open WeightedClasses

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {ι : Type*}

/-- The phase-jet domain indexed by pairs (copy, band label) with the given open regions. -/
noncomputable def copyBandDomain {V : Type*} [NormedAddCommGroup V]
    (U : K → BandLabel → Set V) (hU : ∀ k L, IsOpen (U k L)) :
    PhaseJetBounds.Domain (K × BandLabel) V where
  scale i := ChartScales.S i.2.val.1
  carrier i := U i.1 i.2
  isOpen i := hU i.1 i.2
  one_le_scale i := PhysicalGraphBounds.S_ge_one (by have := i.2.property; omega)

/-- Polynomial jet bounds for the phase profiles of every copy on open slow regions that contain the
slot points of the active lifts. -/
structure CarrierBounds (f : CopyFamily H K) (hc : SupportCells f) (a b h r0 : ℝ) where
  /-- The open slow region of each copy and band label. -/
  region : K → BandLabel → Set PhaseCalculus.Slow
  /-- Each local carrier region is open. -/
  open_region : ∀ k L, IsOpen (region k L)
  /-- The paired carrier functions satisfy polynomial jet bounds on those regions. -/
  jets : PhaseJetBounds.PolynomialJets (copyBandDomain region open_region)
    (fun i x ↦ ((f.carrier i.1 i.2).F x, (f.carrier i.1 i.2).G x))
  /-- Every applicable physical copy and polar chart maps into its carrier region. -/
  contains : ∀ k (I : WaveIndex H) z, z ∈ preterminal →
    physicalParams h z ∈ labelRegion (CoordinateAlgebra.D h) I.1.val →
    PhysicalGraphBounds.scaledRadial I.1.val.1 z ∈ PhysicalGraphBounds.annulus a b →
    commonLift h I.1.val.1 (f.gap I.1) z ∈ (hc.cells I.1).carrier I.1.val.1 k →
    ∀ chart : PolarCharts.Index,
    PhysicalGraphBounds.scaledRadial I.1.val.1 z ∈ PolarCharts.chartDomain a chart →
    (PhysicalGraphBounds.slotMap (PolarCharts.chart a chart)
      (ChartScales.timeCoefficient h I.1.val.1) (f.carrier k I.1).center r0
      (PhysicalGraphBounds.physicalLift h I.1.val.1 z)).1 ∈ region k I.1

/-- Profile jets: `‖D^j F‖, ‖D^j G‖ ≤ B S^p` on the regions, uniformly in copies and labels. -/
theorem CarrierBounds.profile_bound {hc : SupportCells f}
    (hb : CarrierBounds f hc a b h r0) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ p : ℕ, ∀ k L x, x ∈ hb.region k L → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (f.carrier k L).F x‖ ≤ B * ChartScales.S L.val.1 ^ p ∧
      ‖iteratedFDeriv ℝ j (f.carrier k L).G x‖ ≤ B * ChartScales.S L.val.1 ^ p := by
  obtain ⟨B, hB, p, hp⟩ := hb.jets.bound m
  refine ⟨B, hB, p, ?_⟩
  intro k L x hx j hj
  have hpair := (hb.jets.smooth (k, L)).contDiffAt ((hb.open_region k L).mem_nhds hx)
  have he := hp (k, L) j hj x hx
  rw [iteratedFDeriv_prodMk (hi := le_rfl)
    (hpair.fst.of_le (by simp)) (hpair.snd.of_le (by simp)),
    ContinuousMultilinearMap.opNorm_prod] at he
  exact ⟨(le_max_left _ _).trans he, (le_max_right _ _).trans he⟩

end WeightedInputs

/-! ## Native cells and their lattice centers -/

section NativeCells

open CommonCoverSolve

/-- The center of copy `k`: the base center translated by the lattice point `k`. -/
noncomputable def nativeCenter (g : Geometry) (k : TorusInverse.Frequency) : Plane :=
  g.center + TorusAverages.latticePoint k

/-- Offset from the copy center: `J^gap Y - center_k = basis (coordinates k Y)`. -/
theorem native_offset (g : Geometry) (k : TorusInverse.Frequency) (Y : Plane) :
    coverPower g.gap Y - nativeCenter g k = g.basis (g.coordinates k Y) := by
  rw [Geometry.coordinates, ContinuousLinearEquiv.apply_symm_apply]
  unfold nativeCenter
  abel

/-- The native graph is the cover power of the auxiliary coordinate of the common lift. -/
theorem nativeGraph_eq_cover_commonLift (h : ℝ) (n d : ℕ) (w : SpaceTime) :
    PhysicalGraphBounds.nativeGraph h n w = coverPower d (commonLift h n d w).2 := by
  change PhysicalGraphBounds.nativeGraph h n w =
    coverPower d ((coverPower d).symm (PhysicalGraphBounds.nativeGraph h n w))
  rw [ContinuousLinearEquiv.apply_symm_apply]

variable {F : CopyFamily H TorusInverse.Frequency}

/-- Support cells from the native affine lattice charts: compactness of `U L` gives local
finiteness and injectivity of the quotient map gives disjointness. -/
noncomputable def nativeSupportCells (g : BandLabel → Geometry) (U : BandLabel → Set Plane)
    (hU : ∀ L, IsCompact (U L))
    (hinj : ∀ L, InjOn TorusAverages.quotientPoint
      ((fun z ↦ (g L).center + (g L).basis z) '' U L))
    (hs : ∀ k I x, F.amplitude k I x ≠ 0 → (g I.1).coordinates k x.2 ∈ U I.1) :
    SupportCells F where
  cells L := PeriodizedWaveBounds.nativeCells (P := PhysicalGraphBounds.ChartPoint)
    (fun _ ↦ g L) (fun _ ↦ U L) (fun _ ↦ hU L) (fun _ ↦ hinj L)
  support I k x hx := hs k I x hx

end NativeCells

/-! ## Support and vector sums -/

/-- A nonzero label sum has a nonzero copy. -/
theorem CopyFamily.sum_nonzero_term (f : CopyFamily H K) {a h r0 : ℝ} {w : SpaceTime}
    (hw : f.sum a h r0 w ≠ 0) : ∃ I k, f.term a h r0 I k w ≠ 0 := by
  classical
  by_contra! hn
  have hp : ∀ I, f.periodized a h r0 I w = 0 := by
    intro I
    simp only [CopyFamily.periodized, hn, tsum_zero]
  exact hw (by simp only [CopyFamily.sum, hp, finsum_zero])

/-- The real vector field whose `i`-th coordinate is the real part of the `i`-th scalar sum. -/
noncomputable def vectorSum (f : Fin 3 → CopyFamily H K) (a h r0 : ℝ)
    (w : SpaceTime) : ℝ^3 := ∑ i : Fin 3, realCoordinate i ((f i).sum a h r0 w)

end NavierStokes.PhysicalCopyBounds
