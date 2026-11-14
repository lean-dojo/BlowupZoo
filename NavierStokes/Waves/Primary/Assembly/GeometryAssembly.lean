/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base

/-!
# Primary phase geometry for the constructed slow base

The representatives are chosen in the positive-time mask support. The phase
carrier is an open two-mesh cell; the larger three-mesh cell is used for
the local base estimates. Compact constants use the stable inverse branch,
including its regular zero-time boundary. The phases and frames are those
of Section 7.1 and Lemma 7.1 in the paper.

## Main definitions

* `openCell`, `cellDomain`: the open cells and their jet domain.
* `Index`, `representative`: the active labels and their representatives.
* `Prepared`, `prepared`: the prepared data of the phase construction.
* `construction`: the phase construction for both signs.
* `angularMode`: the integer angular mode.

## Main results

* `exists_prepared`: the slow base supplies every datum of the phase theorem.
* `common_bounds`: both signs share the same constants.
* `target_eq_normalized_stress`: the target is the normal direction of the
  normalized stress.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.1 and Lemma 7.1: the phases (7.2) and (7.3) at the representatives of the base of
  Proposition 5.5, with the integer angular mode `kp`.
-/

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.PrimaryGeometryAssembly

open AlignedProfileSpectralCone (referenceSet)

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace EuclideanSpace

/-! ## The positive support cells -/

/-- Two meshes leave an open neighborhood of the closed one-mesh mask
support.  They also give the precise `3/S³` representative distance used
by the phase comparison theorem. -/
noncomputable def openCell (n : ℕ) (k : SlotColoring.Grid) : Set Slow :=
  let s := SquaredPartition.nativeSpacing n
  (Ioo (s * (k 0 : ℝ) - 2 * s) (s * (k 0 : ℝ) + 2 * s) ×ˢ
    (Ioo (s * (k 1 : ℝ) - 2 * s) (s * (k 1 : ℝ) + 2 * s) ×ˢ
      Ioo (s * (k 2 : ℝ) - 2 * s) (s * (k 2 : ℝ) + 2 * s))) ∩
    PositiveRepresentatives.positiveTime

/-- The open cell lies in the grid box of half-width two meshes. -/
private theorem openCell_subset_box (n : ℕ) (k : SlotColoring.Grid) :
    openCell n k ⊆ PrimaryRepresentatives.gridBox n k 2 := by
  intro p hp j
  have hj : SquaredPartition.nativeSpacing n * (k j : ℝ) -
        2 * SquaredPartition.nativeSpacing n < PrimaryRepresentatives.position p j ∧
      PrimaryRepresentatives.position p j < SquaredPartition.nativeSpacing n * (k j : ℝ) +
        2 * SquaredPartition.nativeSpacing n := by
    fin_cases j
    · exact hp.1.1
    · exact hp.1.2.1
    · exact hp.1.2.2
  exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- For `n ≥ 1`, the positive-time part of the mask support lies in the open cell. -/
private theorem support_subset_openCell {n : ℕ} (hn : 1 ≤ n) (k : SlotColoring.Grid) :
    tsupport (PrimaryRepresentatives.nativeMask n k) ∩ PositiveRepresentatives.positiveTime ⊆
        openCell n k := by
  intro p hp
  have hs := SquaredPartition.nativeSpacing_pos hn
  have hb := PrimaryRepresentatives.nativeMask_tsupport_subset hn k hp.1
  have hc (j : Fin 3) : SquaredPartition.nativeSpacing n * (k j : ℝ) -
        2 * SquaredPartition.nativeSpacing n < PrimaryRepresentatives.position p j ∧
      PrimaryRepresentatives.position p j < SquaredPartition.nativeSpacing n * (k j : ℝ) +
        2 * SquaredPartition.nativeSpacing n := by
    have hj := abs_le.mp (hb j)
    constructor <;> linarith [hj.1, hj.2]
  exact ⟨⟨hc 0, hc 1, hc 2⟩, hp.2⟩

/-- The jet domain whose carriers are the open cells, at the chart scale `S` of each band. -/
noncomputable def cellDomain (h lo hi : ℝ) (N : ℕ) :
    PhaseJetBounds.Domain (BaseChartJets.CellIndex h lo hi N) Slow where
  scale L := ChartScales.S (BaseChartJets.cellBand L)
  carrier L := openCell L.val.val.1 L.val.val.2
  isOpen _ := (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).inter
    PositiveRepresentatives.positiveTime_open
  one_le_scale L := (BaseChartJets.positiveCellDomain h lo hi N).one_le_scale L

/-- Restrict labels after the constants have been chosen.  The
label and its chosen positive representative are unchanged. -/
noncomputable def earlierIndex {h lo hi : ℝ} {N M : ℕ} (hNM : N ≤ M)
    (L : BaseChartJets.CellIndex h lo hi M) : BaseChartJets.CellIndex h lo hi N :=
  ⟨L.val, hNM.trans L.property⟩

/-- Polynomial jets survive reindexing along a map that preserves scales and shrinks carriers. -/
theorem polynomial_restrict_reindex {ι κ E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : PhaseJetBounds.Domain ι E} {D' : PhaseJetBounds.Domain κ E} {f : ι → E → V}
    (hf : PhaseJetBounds.PolynomialJets D f) (e : κ → ι)
    (hscale : ∀ i, D'.scale i = D.scale (e i))
    (hinside : ∀ i, D'.carrier i ⊆ D.carrier (e i)) :
    PhaseJetBounds.PolynomialJets D' (fun i ↦ f (e i)) := by
  refine ⟨fun i ↦ (hf.smooth (e i)).mono (hinside i), fun N ↦ ?_⟩
  obtain ⟨C, hC, m, hm⟩ := hf.bound N
  refine ⟨C, hC, m, fun i j hj p hp ↦ ?_⟩
  rw [hscale]
  exact hm (e i) j hj p (hinside i hp)

/-! ## The fixed profile, schedule, and joint label family -/

section Fields

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

/-- The labels of the active window at threshold `N`. -/
abbrev Index (N : ℕ) :=
  BaseChartJets.CellIndex F.data.h (NominalConeAssembly.activeLeft W)
    (NominalConeAssembly.activeRight W) N

/-- There are countably many labels. -/
instance indexCountable (N : ℕ) : Countable (Index W N) := by
  dsimp only [Index, BaseChartJets.CellIndex, PositiveRepresentatives.ActiveLabel,
    PrimaryRepresentatives.ActiveLabel]
  infer_instance

/-- The unsigned covariance label underlying an index. -/
noncomputable def label {N : ℕ} (L : Index W N) : PartitionedCovariance.UnsignedLabel := L.val.val

/-- Distinct indices have distinct labels. -/
theorem label_injective {N : ℕ} : Injective (label W (N := N)) :=
  fun _ _ he ↦ Subtype.ext (Subtype.ext he)

/-- The phase jet domain of the active window. -/
noncomputable def domain (N : ℕ) : PhaseJetBounds.Domain (Index W N) Slow :=
  cellDomain F.data.h (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) N

/-- The chosen positive representative of an index. -/
noncomputable def representative {N : ℕ} (L : Index W N) : Slow :=
  PositiveRepresentatives.representative (referenceSet W) L.val

/-- The larger positive cell on which the local base estimates hold. -/
noncomputable def baseDomain {N : ℕ} (L : Index W N) : Set Slow :=
  PositiveRepresentatives.positiveCell L.val.val.1 L.val.val.2

/-- Every chosen representative lies in the carrier of its index. -/
theorem representative_in_carrier {N : ℕ} (L : Index W N) :
    representative W L ∈ (domain W N).carrier L :=
  support_subset_openCell L.val.property.1 _
    ⟨PositiveRepresentatives.representative_mem_tsupport _ _,
      PositiveRepresentatives.representative_time_pos _ _⟩

/-- Each carrier lies in its base domain. -/
theorem carrier_in_baseDomain {N : ℕ} (L : Index W N) :
    (domain W N).carrier L ⊆ baseDomain W L := fun _ hp ↦
  PositiveRepresentatives.enlarged_positive_subset_cell L.val.property.1 _
    ⟨openCell_subset_box _ _ hp, hp.2⟩

/-- The positive-time mask support of an index lies in its carrier. -/
theorem native_support_in_carrier {N : ℕ} (L : Index W N) :
    tsupport (PrimaryRepresentatives.nativeMask L.val.val.1 L.val.val.2) ∩
      PositiveRepresentatives.positiveTime ⊆ (domain W N).carrier L :=
  support_subset_openCell L.val.property.1 _

/-- Every nonzero physical mask has one of the joint positive
labels used here. The implicit inverse is never evaluated at zero time. -/
theorem physicalMask_has_index {N : ℕ} (L : PartitionedCovariance.UnsignedLabel)
    (hL : 1 ≤ L.1) (hN : N ≤ L.1) {q : ℝ} {x : SlotColoring.Position}
    (hq : 0 < q) (hR : 0 ≤ x 0) (hT : 0 < x 2)
    (he : SimilarityCoordinates.forwardScalar (2 * F.data.h) (x 1) q = x 2)
    (hX : x 0 ^ 2 / (2 * q) ∈ Icc (NominalConeAssembly.activeLeft W)
      (NominalConeAssembly.activeRight W))
    (hm : PartitionedCovariance.mask (CoordinateAlgebra.D F.data.h) L q x ≠ 0) :
    ∃ i : Index W N, label W i = L := by
  obtain ⟨A, hA⟩ := PositiveRepresentatives.physicalMask_has_positive_representative
    L hL hq hR hT he hX hm
  refine ⟨⟨A, ?_⟩, hA⟩
  simpa only [hA] using hN

variable {W} (H : NominalConeAssembly.Certificate W)
  {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld)

/-- The chart field of the very same `AnnularSlowBase` schedule. -/
noncomputable def frequency (upper : ℝ) (B n : ℕ) : Slow → ℝ :=
  BaseChartJets.frequency (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
    (AnnularSlowBase.coefficients H v) (ChartScales.Q n)

/-- The axial chart field of the `AnnularSlowBase` schedule at band `n`. -/
noncomputable def axial (upper : ℝ) (B n : ℕ) : Slow → ℝ :=
  BaseChartJets.axial (AnnularSlowBase.scales H v upper B) F.data.h
    (AnnularSlowBase.coefficients H v) (ChartScales.Q n)

/-- The leading angular frequency of the slow base. -/
noncomputable def leadingFrequency : Slow → ℝ :=
  BaseChartJets.leadingFrequency F.data.h W.axis.normalization (AnnularSlowBase.coefficients H v)

/-- The leading axial field of the slow base. -/
noncomputable def leadingAxial : Slow → ℝ :=
  BaseChartJets.leadingAxial F.data.h (AnnularSlowBase.coefficients H v)

/-- The shear vector built from the leading frequency and axial field. -/
noncomputable def shear : Slow → ℝ^2 :=
  PhaseEstimates.shearVector (leadingFrequency H v) (leadingAxial H v)

/-- The prepared data of the primary phase construction: the band threshold `N`, the
constants `M`, `u`, `η`, the stress target, and the local base, jet, cone and margin bounds
that `exists_prepared` establishes. -/
structure Prepared (upper : ℝ) (B : ℕ) (r0 : ℝ) (N0 : ℕ) where
  /-- The band threshold, at least `N0`. -/
  N : ℕ
  /-- The chosen band threshold is at least the requested initial threshold. -/
  threshold : N0 ≤ N
  /-- The common upper bound for the constants of the construction. -/
  M : ℝ
  /-- The schedule magnitude `u` of every pulse. -/
  u : ℝ
  /-- The margin `η` in the target bounds `target_margin`. -/
  eta : ℝ
  /-- The unit stress target at each slow point. -/
  target : Slow → ℝ^2
  /-- The common construction bound is at least one. -/
  one_le_M : 1 ≤ M
  /-- The pulse schedule magnitude is positive. -/
  u_pos : 0 < u
  /-- The target cone margin is positive. -/
  eta_pos : 0 < eta
  /-- The pulse schedule magnitude is at most the common construction bound. -/
  u_le : u ≤ M
  /-- The reciprocal slot diameter is bounded by the common construction constant. -/
  length_bound : 1 / (2 * r0) ≤ M
  /-- The scaled slot length is bounded by the common construction constant. -/
  slot_bound : 4 * r0 * ChartScales.Tg ≤ M
  /-- Every chart's normalized base frequencies satisfy the local comparison bounds. -/
  base : ∀ L : Index W N,
    PhaseEstimates.LocalBaseBounds
      (frequency H v upper B (BaseChartJets.cellBand L))
      (axial H v upper B (BaseChartJets.cellBand L))
      (leadingFrequency H v) (leadingAxial H v) (baseDomain W L) M
      (ChartScales.epsilon F.data.h (BaseChartJets.cellBand L))
  /-- The normalized angular base frequencies have polynomial jet bounds. -/
  frequency_jets : PhaseJetBounds.PolynomialJets (domain W N)
    (fun L ↦ frequency H v upper B (BaseChartJets.cellBand L))
  /-- The normalized axial base frequencies have polynomial jet bounds. -/
  axial_jets : PhaseJetBounds.PolynomialJets (domain W N)
    (fun L ↦ axial H v upper B (BaseChartJets.cellBand L))
  /-- The radius is positive on every chart carrier. -/
  radius_pos : ∀ (L : Index W N) (p : Slow), p ∈ (domain W N).carrier L → 0 < p.1
  /-- The absolute radius lies between `1/M` and `M` on every chart carrier. -/
  radius : ∀ (L : Index W N) (p : Slow), p ∈ (domain W N).carrier L →
    1 / M ≤ |p.1| ∧ |p.1| ≤ M
  /-- Every frozen representative satisfies the common radius, frequency and shear bounds. -/
  parameters : ∀ L : Index W N,
    PrimaryRepresentatives.ParameterBounds M (representative W L).1
      (leadingFrequency H v (representative W L)) (shear H v (representative W L))
  /-- Every frozen representative satisfies the reference spectral cone condition. -/
  cone : ∀ L : Index W N,
    PrimaryRepresentatives.ReferenceCone (leadingFrequency H v (representative W L))
      (shear H v (representative W L))
  /-- The unit stress target is continuous on the reference set. -/
  target_continuous : ContinuousOn target (referenceSet W)
  /-- The stress target has norm one on the reference set. -/
  target_unit : ∀ p ∈ referenceSet W, ‖target p‖ = 1
  /-- In the active inner region, the target is the stress vector's normal direction. -/
  target_normal : ∀ p ∈ referenceSet W,
    (PositiveRepresentatives.stableInner F.data.h p).1 ∈
      Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
    target p = PrimaryRepresentatives.normalDirection
      (ProfileSpectralCone.stressVector v.profiles F.data.h
        (PositiveRepresentatives.stableInner F.data.h p))
  /-- The target satisfies the negative normal and transverse slope bounds with margin `η`. -/
  target_margin : ∀ (L : Index W N) (p : Slow),
    p ∈ PositiveRepresentatives.positivePart (referenceSet W) →
    p ∈ (domain W N).carrier L →
      ⟪target p, PrimaryRepresentatives.normalDirection (shear H v (representative W L))⟫_ℝ ≤ -eta ∧
      |PrimaryRepresentatives.c0 (leadingFrequency H v (representative W L))
          (shear H v (representative W L)) *
        ⟪target p, PrimaryRepresentatives.transverseDirection (shear H v (representative W L))⟫_ℝ /
        ⟪target p, PrimaryRepresentatives.normalDirection
            (shear H v (representative W L))⟫_ℝ| + eta ≤
        PrimaryRepresentatives.slopeRatio u
  /-- Every band beyond the chosen threshold satisfies the phase smallness bounds. -/
  large : ∀ n, N ≤ n → BasePhaseGeometry.LargeBand F.data.h M u n

/-- The sign `σ = ±1` of column `j`: plus for `j = 0`, minus for `j = 1`. -/
noncomputable def phaseSign (j : Fin 2) : ℝ := if j = 0 then 1 else -1

/-- Each phase sign has absolute value one. -/
theorem phaseSign_abs (j : Fin 2) : |phaseSign j| = 1 := by
  fin_cases j <;> norm_num [phaseSign]

/-- The positive representatives instantiate every entry of the
phase data, including the unstable eigenpair and the nonzero rounding. -/
noncomputable def family {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
    (a : Prepared H v upper B r0 N0) (c : Fin 2) :
    BasePhaseGeometry.FamilyData (domain W a.N) F.data.h r0 a.u a.M := by
  have hlow (L : Index W a.N) := (a.parameters L).positive_lower
    (a.radius_pos L _ (representative_in_carrier W L)) (a.cone L)
  refine {
    band := BaseChartJets.cellBand
    scale_eq := fun _ ↦ rfl
    F := fun L ↦ frequency H v upper B (BaseChartJets.cellBand L)
    G := fun L ↦ axial H v upper B (BaseChartJets.cellBand L)
    F0 := fun _ ↦ leadingFrequency H v
    G0 := fun _ ↦ leadingAxial H v
    U := baseDomain W
    q0 := representative W
    K := fun L ↦ PrimaryRepresentatives.transverseDirection (shear H v (representative W L))
    lam := fun L ↦ PrimaryRepresentatives.lambda0 (leadingFrequency H v (representative W L))
      (shear H v (representative W L))
    c0 := fun L ↦ PrimaryRepresentatives.c0 (leadingFrequency H v (representative W L))
      (shear H v (representative W L))
    sigma := fun _ ↦ phaseSign c
    theta := fun _ ↦ 0
    base := a.base
    baseF := a.frequency_jets
    baseG := a.axial_jets
    inside := carrier_in_baseDomain W
    representative_inside := fun L ↦ PositiveRepresentatives.representative_mem_cell _ L.val
    distance := fun L _ hp ↦ PositiveRepresentatives.representative_enlarged_distance _ L.val
      (openCell_subset_box _ _ hp)
    radius := a.radius
    representative_radius := fun L ↦ a.radius L _ (representative_in_carrier W L)
    unit := fun L ↦ PrimaryRepresentatives.transverseDirection_unit (a.cone L).shear_ne_zero
    orthogonal := fun L ↦ PrimaryRepresentatives.transverseDirection_inner_shear _
    frequency_bound := fun L ↦ (a.parameters L).frequency
    shear_bound := fun L ↦ (a.parameters L).shear
    shear_inv := fun L ↦ by
      simp only [one_div]
      exact (hlow L).2.1
    lambda_bound := fun L ↦ ⟨by simpa only [one_div] using (hlow L).2.2.1,
      (a.parameters L).lambda⟩
    ratio_bound := fun L ↦ ⟨by simpa only [one_div] using (hlow L).2.2.2,
      (a.parameters L).ratio⟩
    eigen12 := ?_
    eigen21 := ?_
    sign := fun _ ↦ phaseSign_abs c }
  · intro L
    simpa only [PrimaryRepresentatives.quarterTurn_transverseDirection] using
        (a.cone L).lambda0_div_c0
  · intro L
    have he := (a.cone L).lambda0_mul_c0
    rw [← BasePhaseGeometry.Representatives.normal_inner_shear (a.cone L).shear_ne_zero] at he
    simp only [PrimaryRepresentatives.quarterTurn_transverseDirection] at he ⊢
    exact he

/-- Both signs have one joint domain and the same constants, which were
fixed before its band threshold. All phase comparison outputs are proved
by `FamilyData.construction`. -/
noncomputable def construction {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
    (a : Prepared H v upper B r0 N0) (hr0 : 0 < r0) (c : Fin 2) :
    PrimaryPulseBounds.PhaseConstruction (domain W a.N) :=
  (family H v a c).construction F.data.h_pos.le hr0 a.one_le_M a.u_pos a.u_le
    a.length_bound a.slot_bound (fun L ↦ a.large _ L.property)

/-- The smooth summed base, its positive mask representatives, and the
strict cone supply every datum used by the phase theorem.  The
last threshold is chosen only after `u`, the target margin, and `M`.
The same threshold applies to every active label and to both signs. -/
theorem exists_prepared (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (r0 : ℝ)
    (hbox : 2 * NominalConeAssembly.activeRight W ≤ AnnularSlowBase.boxRadius W upper)
    (N0 : ℕ) : Nonempty (Prepared H v upper B r0 N0) := by
  obtain ⟨T, M0, u, eta, _, hu, heta, hTc, hTn, hTa, hparam, Nt, hNt⟩ :=
    AlignedProfileSpectralCone.modulated_representative_bounds v H hcone
  have hlo := NominalConeAssembly.activeLeft_pos W
  have hhi := (LeadingStressWeights.activeLeft_lt_activeRight W).le
  obtain ⟨Nr, hNr⟩ := PositiveRepresentatives.exists_positive_reference_charts
    F.data.h_pos F.data.h_lt_half hlo hhi
  have ha := AnnularSlowBase.scales_admissible_on H v upper B (half_pos hlo).le hbox
  obtain ⟨Nb, hNb, hest, C, _, hbase⟩ := BaseChartJets.exists_positive_charts
    F.data.h_pos F.data.h_lt_half hlo hhi (AnnularSlowBase.coefficients_smooth H v) ha (max N0 Nr)
  -- Every fixed chart, radial, and slot constant is enlarged before any phase band is selected.
  obtain ⟨M, hM, hM0M, hCM, huM, hLM, hslotM, hcellM, hradM⟩ : ∃ M : ℝ, 1 ≤ M ∧ M0 ≤ M ∧ C ≤ M ∧
      u ≤ M ∧ 1 / (2 * r0) ≤ M ∧ 4 * r0 * ChartScales.Tg ≤ M ∧
      PositiveRepresentatives.cellBound (NominalConeAssembly.activeRight W) ≤ M ∧
      2 / Real.sqrt (NominalConeAssembly.activeLeft W) ≤ M :=
    ⟨max 1 (max M0 (max C (max u (max (1 / (2 * r0)) (max (4 * r0 * ChartScales.Tg)
      (max (PositiveRepresentatives.cellBound (NominalConeAssembly.activeRight W))
        (2 / Real.sqrt (NominalConeAssembly.activeLeft W)))))))),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  obtain ⟨N, hN, hlarge⟩ := BasePhaseGeometry.exists_large_band F.data.h M u 0
    F.data.h_pos hM (max Nb Nt)
  have hNbN : Nb ≤ N := (le_max_left _ _).trans hN
  have hNtN : Nt ≤ N := (le_max_right _ _).trans hN
  have hNrN : Nr ≤ N := (le_max_right _ _).trans (hNb.trans hNbN)
  have hN0N : N0 ≤ N := (le_max_left _ _).trans (hNb.trans hNbN)
  have hc (L : Index W N) (p : Slow) (hp : p ∈ (domain W N).carrier L) :=
    (hNr L.val (hNrN.trans L.property)).2.2.2.2 p (carrier_in_baseDomain W L hp)
  refine ⟨{
    N := N
    threshold := hN0N
    M := M
    u := u
    eta := eta
    target := T
    one_le_M := hM
    u_pos := hu
    eta_pos := heta
    u_le := huM
    length_bound := hLM
    slot_bound := hslotM
    base := ?_
    frequency_jets := ?_
    axial_jets := ?_
    radius_pos := fun L p hp ↦ (hc L p hp).1
    radius := ?_
    parameters := fun L ↦ (hparam L.val).mono hM0M
    cone := ?_
    target_continuous := hTc
    target_unit := hTn
    target_normal := hTa
    target_margin := ?_
    large := fun n hn ↦ (hlarge n hn).1 }⟩
  · intro L
    exact BasePhaseGeometry.localBase_mono (hbase (earlierIndex hNbN L)) hCM
  · exact polynomial_restrict_reindex hest.polynomial_fields.1 (earlierIndex hNbN)
      (fun _ ↦ rfl) (carrier_in_baseDomain W)
  · exact polynomial_restrict_reindex hest.polynomial_fields.2 (earlierIndex hNbN)
      (fun _ ↦ rfl) (carrier_in_baseDomain W)
  · intro L p hp
    refine ⟨?_, ?_⟩
    · rw [abs_of_pos (hc L p hp).1]
      have hs : 0 < Real.sqrt (NominalConeAssembly.activeLeft W) := Real.sqrt_pos.mpr hlo
      have hb := (div_le_iff₀ hs).mp hradM
      refine le_trans ?_ (hc L p hp).2.1
      apply (div_le_iff₀ (zero_lt_one.trans_le hM)).mpr
      nlinarith
    · simpa only [Real.norm_eq_abs] using
        (norm_fst_le p).trans ((hc L p hp).2.2.1.trans hcellM)
  · intro L
    exact AlignedProfileSpectralCone.modulated_positive_reference_cone v H hcone
      ⟨PositiveRepresentatives.representative_mem _ L.val,
        PositiveRepresentatives.representative_time_pos _ L.val⟩
  · intro L p hp hcell
    exact hNt L.val (hNtN.trans L.property) p hp (openCell_subset_box _ _ hcell)

/-- A prepared datum chosen from `exists_prepared`; it depends only on the cone
hypothesis, the schedule and the box condition. -/
noncomputable def prepared (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (r0 : ℝ)
    (hbox : 2 * NominalConeAssembly.activeRight W ≤ AnnularSlowBase.boxRadius W upper)
    (N0 : ℕ) : Prepared H v upper B r0 N0 :=
  Classical.choice (exists_prepared H v hcone upper B r0 hbox N0)

section Bindings

variable {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
  (a : Prepared H v upper B r0 N0) (hr0 : 0 < r0)

/-- The rate `λ` of each phase is `lambda0` evaluated at the representative. -/
theorem construction_lambda (c : Fin 2) (L : Index W a.N) :
    (construction H v a hr0 c).lam L =
      PrimaryRepresentatives.lambda0 (leadingFrequency H v (representative W L))
        (shear H v (representative W L)) := rfl

/-- Each phase uses the prepared slope parameter `u`. -/
theorem construction_u (c : Fin 2) (L : Index W a.N) :
    (construction H v a hr0 c).u L = a.u := rfl

/-- The integer angular mode of the phase family, obtained by rounding the target
frequency away from zero. -/
noncomputable def angularMode (c : Fin 2) (L : Index W a.N) : ℤ :=
  (family H v a c).angularMode L

/-- The integer angular mode is nonzero. -/
theorem angularMode_ne_zero (c : Fin 2) (L : Index W a.N) :
    angularMode H v a c L ≠ 0 := (family H v a c).angularMode_ne_zero L

/-- The carrier frequency times the phase parameter `p` is the integer angular mode. -/
theorem carrier_mul_phase_p (c : Fin 2) (L : Index W a.N) :
    (ChartScales.carrier F.data.h (BaseChartJets.cellBand L) : ℝ) *
        (construction H v a hr0 c).phase.p L = (angularMode H v a c L : ℝ) :=
  (family H v a c).carrier_mul_angular_frequency L

/-- The two signs share the constants `r`, `b`, `M`, `C` and `E`. -/
theorem common_bounds (c d : Fin 2) :
    (construction H v a hr0 c).r = (construction H v a hr0 d).r ∧
    (construction H v a hr0 c).b = (construction H v a hr0 d).b ∧
    (construction H v a hr0 c).M = (construction H v a hr0 d).M ∧
    (construction H v a hr0 c).C = (construction H v a hr0 d).C ∧
    (construction H v a hr0 c).E = (construction H v a hr0 d).E :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Inside the active window at positive time, the target is the normal direction of the
normalized spectral-cone stress. -/
theorem target_eq_normalized_stress {p : Slow} (hp : p ∈ referenceSet W)
    (hT : 0 < p.2.2)
    (hX : (BaseChartJets.normalizedCoordinates F.data.h p).2.1 ∈
      Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :
    a.target p = PrimaryRepresentatives.normalDirection
      (ProfileSpectralCone.stressVector v.profiles F.data.h
        (BaseChartJets.normalizedCoordinates F.data.h p).2) := by
  have he := AlignedProfileSpectralCone.stableInner_eq_normalized W hT
  have hs := a.target_normal p hp (by simpa only [he] using hX)
  simpa only [he] using hs

end Bindings

/-! ## A later common cutoff preserves the already selected geometry -/

namespace Prepared

variable {H v}

/-- Restriction changes only the set of admissible labels.  It does not
reselect a target direction, parameter constant, representative, or
Fourier mode.  A final consumer can therefore take the maximum of its
covariance cutoff and this geometry cutoff. -/
noncomputable def restrict {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
    (a : Prepared H v upper B r0 N0) (N : ℕ) (hN : a.N ≤ N) :
    Prepared H v upper B r0 N0 where
  N := N
  threshold := a.threshold.trans hN
  M := a.M
  u := a.u
  eta := a.eta
  target := a.target
  one_le_M := a.one_le_M
  u_pos := a.u_pos
  eta_pos := a.eta_pos
  u_le := a.u_le
  length_bound := a.length_bound
  slot_bound := a.slot_bound
  base L := a.base (earlierIndex hN L)
  frequency_jets := polynomial_restrict_reindex a.frequency_jets (earlierIndex hN)
    (fun _ ↦ rfl) (fun _ ↦ Subset.rfl)
  axial_jets := polynomial_restrict_reindex a.axial_jets (earlierIndex hN)
    (fun _ ↦ rfl) (fun _ ↦ Subset.rfl)
  radius_pos L := a.radius_pos (earlierIndex hN L)
  radius L := a.radius (earlierIndex hN L)
  parameters L := a.parameters (earlierIndex hN L)
  cone L := a.cone (earlierIndex hN L)
  target_continuous := a.target_continuous
  target_unit := a.target_unit
  target_normal := a.target_normal
  target_margin L := a.target_margin (earlierIndex hN L)
  large n hn := a.large n (hN.trans hn)

end Prepared

end Fields

end NavierStokes.PrimaryGeometryAssembly
