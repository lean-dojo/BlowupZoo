/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Initial.Excluded
import NavierStokes.Original.Actual.Primary.Covariance

/-!
# Geometry of the broad primary carrier

The label carrier of the Gaussian source keeps the native slow mask and the source
rectangle, but no separate dyadic mask. A single threshold `geometricThreshold`, chosen
before the primary family, controls this larger carrier.

## Main results

* `positive_chart_bounds_of_mem_carrier`: past the threshold, a carrier point lies in the positive
  reference cell of its label.
* `labelCarrier_band_distance`: its band is within `2` of the label band.
* `labelCarrier_window`: its physical position lies in the closed two-level window of the
  label.
* `labelCarrier_disjoint`: distinct carriers are disjoint on the strip.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.SelectedCarrierGeometry

open Set Function Filter
open CorrectionInitialization SelectedPrimary
open scoped Topology

/-- The band from which the positive reference charts exist. It depends only on the nominal
profile, not on the Borel order, the primary label or the correction stage. -/
noncomputable def geometricThreshold : ℕ :=
  (PositiveRepresentatives.exists_positive_reference_charts
    outgoing.data.h_pos outgoing.data.h_lt_half
    (NominalConeAssembly.activeLeft_pos nominal)
    (LeadingStressWeights.activeLeft_lt_activeRight nominal).le).choose

/-- The requested starting band, enlarged to the geometric threshold. The final construction
uses it before selecting `SelectedPrimary.choice`. -/
noncomputable def startingThreshold (requested : ℕ) : ℕ := max requested geometricThreshold

/-- The starting band is past the geometric threshold. -/
theorem geometricThreshold_le_startingThreshold (requested : ℕ) :
    geometricThreshold ≤ startingThreshold requested := le_max_right _ _

section Cells

variable {B N0 : ℕ}

/-- Past the threshold, points of a label cell satisfy the positive reference chart bounds of
that label. -/
theorem positive_chart_bounds_of_mem_carrier (hN : geometricThreshold ≤ N0) (L : Label B N0)
    {p : Slow}
    (hp : p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L) :
    0 < p.1 ∧ Real.sqrt (NominalConeAssembly.activeLeft nominal) / 2 ≤ p.1 ∧
      ‖p‖ ≤ PositiveRepresentatives.cellBound (NominalConeAssembly.activeRight nominal) ∧
      0 < p.2.2 ∧ SimilarityHomogeneity.chartQ h p ∈ Ioo (1 / 4 : ℝ) 4 ∧
      SimilarityHomogeneity.chartX h p ∈
        Ioo (NominalConeAssembly.activeLeft nominal / 2)
          (2 * NominalConeAssembly.activeRight nominal) := by
  have ht := (PositiveRepresentatives.exists_positive_reference_charts
    outgoing.data.h_pos outgoing.data.h_lt_half
    (NominalConeAssembly.activeLeft_pos nominal)
    (LeadingStressWeights.activeLeft_lt_activeRight nominal).le).choose_spec
  exact (ht L.val (hN.trans ((SelectedPrimary.threshold B N0).trans L.property))).2.2.2.2 p
    (PrimaryGeometryAssembly.carrier_in_baseDomain nominal L hp)

/-- The source cell of a label lies in the core of its clock window. -/
private theorem sourceCell_subset_clock (L : Label B N0) :
    SelectedGaussianCoverage.sourceCell slots.radius
        (ChartScales.slotLength slots.radius h (BaseChartJets.cellBand L)) 1 ⊆
      (clockWindow L).core := by
  intro z hz
  have ht := SelectedGaussianCoverage.sourceCell_time
    ((phases B N0 0).L_pos L) (by norm_num : (0 : ℝ) < 1) hz
  change z.1 ∈ Icc (-slots.radius) slots.radius ∧
    z.2 ∈ Icc 0 ((phases B N0 0).L L)
  exact ⟨hz.1, ht.1.le, by simpa only [div_one] using ht.2.le⟩

/-- The native point of a carrier point lies in the slow core of the label. -/
theorem labelCarrier_slow_core (l : SelectedPrimaryBounds.SignedLabel B N0) (n : ℕ)
    {x : Point} (hx : x ∈ SelectedInitialExcluded.labelCarrier l n) :
    SelectedPrimaryCovariance.nativePoint n x l.2 ∈
      SelectedGaussianCoverage.slowMaskCore certificate modulation (choice B N0).prepared l.2 := by
  obtain ⟨k, hk⟩ := hx
  exact hk.1

/-- The native point of a carrier point lies in the cell of the label. -/
theorem labelCarrier_in_cell (l : SelectedPrimaryBounds.SignedLabel B N0) (n : ℕ)
    {x : Point} (hT : 0 < x.2.1.1) (hx : x ∈ SelectedInitialExcluded.labelCarrier l n) :
    SelectedPrimaryCovariance.nativePoint n x l.2 ∈
      (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier l.2 :=
  SelectedGaussianCoverage.slowMaskCore_inside certificate modulation (choice B N0).prepared l.2
    (labelCarrier_slow_core l n hx) (SelectedPrimaryCovariance.nativePoint_time n hT l.2)

end Cells

section BandComparison

/-- A scale within a factor `4` of `Q n` has logarithmic coordinate in `(n - 2, n + 2)`. -/
private theorem logCoordinate_in_broad_band {q : ℝ} {n : ℕ}
    (hlo : ChartScales.Q n / 4 < q) (hhi : q < 4 * ChartScales.Q n) :
    SquaredPartition.logCoordinate q ∈ Ioo ((n : ℝ) - 2) ((n : ℝ) + 2) := by
  have hq : 0 < q := by linarith
  have hQ := ChartScales.Q_pos n
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogQ : Real.log (ChartScales.Q n) = -(n : ℝ) * Real.log 2 := by
    rw [← SquaredPartition.integerQ_nat, SquaredPartition.log_integerQ]
    simp only [Int.cast_natCast]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl := Real.log_lt_log (div_pos hQ (by norm_num : (0 : ℝ) < 4)) hlo
  have hu := Real.log_lt_log hq hhi
  rw [Real.log_div hQ.ne' (by norm_num : (4 : ℝ) ≠ 0), hlogQ, hlog4] at hl
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hQ.ne', hlogQ, hlog4] at hu
  change (n : ℝ) - 2 < -Real.log q / Real.log 2 ∧
    -Real.log q / Real.log 2 < (n : ℝ) + 2
  constructor
  · apply (lt_div_iff₀ h2).mpr
    nlinarith
  · apply (div_lt_iff₀ h2).mpr
    nlinarith

variable {B N0 : ℕ}

/-- The logarithmic coordinate of a carrier point is within `2` of the label band. -/
private theorem labelCarrier_log_band (hN : geometricThreshold ≤ N0)
    (l : SelectedPrimaryBounds.SignedLabel B N0) (n : ℕ) {x : Point}
    (hT : 0 < x.2.1.1) (hx : x ∈ SelectedInitialExcluded.labelCarrier l n) :
    SquaredPartition.logCoordinate (physicalScale n x) ∈
      Ioo ((BaseChartJets.cellBand l.2 : ℝ) - 2)
        ((BaseChartJets.cellBand l.2 : ℝ) + 2) := by
  have hq := (positive_chart_bounds_of_mem_carrier hN l.2
      (labelCarrier_in_cell l n hT hx)).2.2.2.2.1
  have he := SelectedPrimaryCovariance.nativePoint_scale n hT l.2
  change ChartScales.Q (BaseChartJets.cellBand l.2) *
    SimilarityHomogeneity.chartQ h (SelectedPrimaryCovariance.nativePoint n x l.2) =
      physicalScale n x at he
  have hlo : ChartScales.Q (BaseChartJets.cellBand l.2) / 4 < physicalScale n x := by
    rw [← he]
    nlinarith [ChartScales.Q_pos (BaseChartJets.cellBand l.2), hq.1]
  have hhi : physicalScale n x < 4 * ChartScales.Q (BaseChartJets.cellBand l.2) := by cas
  exact logCoordinate_in_broad_band
    hlo hhi

/-- If the time coordinate `Q` of `x` lies in `(1/2, 2)`, the logarithmic coordinate of the
physical scale in band `n` lies in `[n - 1, n + 1]`. -/
theorem log_band_of_q (n : ℕ) {x : Point}
    (hq : SimilarityCoordinates.coordinateQ (2 * h) x.2.1 ∈ Ioo (1 / 2 : ℝ) 2) :
    SquaredPartition.logCoordinate (physicalScale n x) ∈ Icc ((n : ℝ) - 1) ((n : ℝ) + 1) := by
  apply PhysicalWaveSum.logCoordinate_in_band
  · change 0 < ChartScales.Q n * _
    exact mul_pos (ChartScales.Q_pos n) (lt_trans (by norm_num) hq.1)
  · change ChartScales.Q n / 2 ≤ ChartScales.Q n * _
    nlinarith [ChartScales.Q_pos n, hq.1]
  · change ChartScales.Q n * _ ≤ 2 * ChartScales.Q n
    nlinarith [ChartScales.Q_pos n, hq.2]

/-- If the logarithmic coordinate in band `n` is within `1` of `n`, a carrier point has band
distance at most `2` from the label band. The strict range of the broad cells saves one
level, although there is no dyadic mask. -/
theorem labelCarrier_band_distance (hN : geometricThreshold ≤ N0)
    (l : SelectedPrimaryBounds.SignedLabel B N0) (n : ℕ) {x : Point} (ht : 0 < x.2.1.1)
    (hn : SquaredPartition.logCoordinate (physicalScale n x) ∈ Icc ((n : ℝ) - 1) ((n : ℝ) + 1))
    (hc : x ∈ SelectedInitialExcluded.labelCarrier l n) :
    n ≤ BaseChartJets.cellBand l.2 + 2 ∧ BaseChartJets.cellBand l.2 ≤ n + 2 := by
  have hm := labelCarrier_log_band hN l n ht hc
  have hnm : n < BaseChartJets.cellBand l.2 + 3 := by
    have he : (n : ℝ) < (BaseChartJets.cellBand l.2 : ℝ) + 3 := by linarith [hn.1, hm.2]
    exact_mod_cast he
  have hmn : BaseChartJets.cellBand l.2 < n + 3 := by
    have he : (BaseChartJets.cellBand l.2 : ℝ) < (n : ℝ) + 3 := by linarith [hm.1, hn.2]
    exact_mod_cast he
  omega

/-- On the full strip, a carrier point has a copy in the label cell and the clock core, and
its band is near the label band. -/
theorem labelCarrier_phaseCell (hN : geometricThreshold ≤ N0)
    (l : SelectedPrimaryBounds.SignedLabel B N0) (n : ℕ) {x : FullPoint}
    (hx : x ∈ SelectedPrimaryBounds.fullStrip.domain)
    (hc : x.1 ∈ SelectedInitialExcluded.labelCarrier l n) :
    ∃ k : TorusInverse.Frequency,
      SelectedPrimaryBounds.Near l n ∧
      (SelectedPrimaryBounds.fullCopy l n k x).1 ∈
        (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier l.2 ∧
      (SelectedPrimaryBounds.fullCopy l n k x).2 ∈ (clockWindow l.2).core := by
  change x.1 ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain at hx
  have hn : SelectedPrimaryBounds.Near l n := by
    obtain ⟨hnm, hmn⟩ := labelCarrier_band_distance hN l n
      (BaseContextAssembly.nativeStrip_time nominal standardRegion hx)
      (log_band_of_q n
        ((BaseContextAssembly.nativeStrip_mem nominal standardRegion x.1).mp hx).1.2) hc
    have hm4 : 4 ≤ BaseChartJets.cellBand l.2 := SelectedPrimaryBounds.label_large l
    exact ⟨by omega,
      Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), hmn⟩)⟩
  obtain ⟨k, hk⟩ := hc
  have he := chart_nativePoint l.1 l.2 n (CommonWindow.index_le hn.2) k x.1
  change (_, _) = SelectedPrimaryBounds.fullCopy l n k x at he
  refine ⟨k, hn, ?_, ?_⟩
  · rw [← he]
    exact SelectedGaussianCoverage.slowMaskCore_inside certificate modulation
      (choice B N0).prepared l.2
      hk.1 (SelectedPrimaryCovariance.nativePoint_time n
        (BaseContextAssembly.nativeStrip_time nominal standardRegion hx) l.2)
  · rw [← he]
    exact sourceCell_subset_clock l.2 hk.2

end BandComparison

section Windows

variable {B N0 : ℕ}

/-- Components of the label position, scaled by the axis exponents. -/
private theorem position_component (L : Label B N0) (p : Slow) (j : Fin 3) :
    position L p j =
      ChartScales.Q (BaseChartJets.cellBand L) ^ SlotColoring.axisExponent
        (CoordinateAlgebra.D h) j *
        PrimaryRepresentatives.position p j := by
  fin_cases j <;>
    simp [position, PrimaryRepresentatives.position, SlotColoring.axisExponent, Real.sqrt_eq_rpow]

/-- The position of a point of the slow core lies in the physical box of the label. -/
theorem nativeSlowCore_physicalBox (l : SelectedPrimaryBounds.SignedLabel B N0)
    {p : Slow}
    (hp : p ∈ SelectedGaussianCoverage.slowMaskCore certificate modulation
      (choice B N0).prepared l.2) :
    position l.2 p ∈ SlotColoring.physicalBox (CoordinateAlgebra.D h)
      (SelectedPrimaryCovariance.signedLabelOf (l.2, l.1)) := by
  have hb := PrimaryRepresentatives.nativeMask_tsupport_subset l.2.val.property.1
    (PrimaryGeometryAssembly.label nominal l.2).2 hp
  intro j
  have ha : 0 < ChartScales.Q (BaseChartJets.cellBand l.2) ^
      SlotColoring.axisExponent (CoordinateAlgebra.D h) j :=
    Real.rpow_pos_of_pos (ChartScales.Q_pos _) _
  have hw := SlotColoring.width_pos (CoordinateAlgebra.D h) j l.2.val.property.1
  change 0 < SlotColoring.width (CoordinateAlgebra.D h) j (BaseChartJets.cellBand l.2) at hw
  change |position l.2 p j - SlotColoring.width (CoordinateAlgebra.D h) j
      (BaseChartJets.cellBand l.2) * ((PrimaryGeometryAssembly.label nominal l.2).2 j : ℝ)| ≤
    2 * SlotColoring.width (CoordinateAlgebra.D h) j (BaseChartJets.cellBand l.2)
  calc
    _ = (ChartScales.Q (BaseChartJets.cellBand l.2) ^
        SlotColoring.axisExponent (CoordinateAlgebra.D h) j) *
        |PrimaryRepresentatives.position p j - SquaredPartition.nativeSpacing
          (BaseChartJets.cellBand l.2) *
          ((PrimaryGeometryAssembly.label nominal l.2).2 j : ℝ)| := by
      rw [position_component, PrimaryRepresentatives.width_eq_scaled_spacing, mul_assoc, ← mul_sub,
        abs_mul, abs_of_pos ha]
    _ ≤ (ChartScales.Q (BaseChartJets.cellBand l.2) ^
        SlotColoring.axisExponent (CoordinateAlgebra.D h) j) *
        SquaredPartition.nativeSpacing (BaseChartJets.cellBand l.2) :=
      mul_le_mul_of_nonneg_left (by have hh := hb j; simp only [one_mul] at hh; exact hh) ha.le
    _ = SlotColoring.width (CoordinateAlgebra.D h) j (BaseChartJets.cellBand l.2) :=
      (PrimaryRepresentatives.width_eq_scaled_spacing _ _ _).symm
    _ ≤ _ := by linarith

/-- On the strip, the physical window of a carrier point lies in the closed two-level window of
its label. -/
theorem labelCarrier_window (hN : geometricThreshold ≤ N0)
    (l : SelectedPrimaryBounds.SignedLabel B N0) (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain)
    (hc : x ∈ SelectedInitialExcluded.labelCarrier l n) :
    SelectedPrimaryCovariance.physicalWindow n x ∈
      LabelSumBounds.closedWindow (CoordinateAlgebra.D h)
        (SelectedPrimaryCovariance.signedLabelOf (l.2, l.1)) := by
  have hb := labelCarrier_log_band hN l n
    (BaseContextAssembly.nativeStrip_time nominal standardRegion hx) hc
  refine ⟨⟨hb.1.le, hb.2.le⟩, ?_⟩
  change physicalPosition n x ∈ _
  rw [← SelectedPrimaryCovariance.nativePoint_position n x l.2]
  exact nativeSlowCore_physicalBox l (labelCarrier_slow_core l n hc)

/-- The map to signed slot labels is injective. -/
theorem signedLabel_injective : Function.Injective
    (fun l : SelectedPrimaryBounds.SignedLabel B N0 ↦
      SelectedPrimaryCovariance.signedLabelOf (l.2, l.1)) := by
  intro l m he
  have he' := SelectedPrimaryCovariance.signedLabelOf_injective he
  exact Prod.ext (congrArg Prod.snd he') (congrArg Prod.fst he')

end Windows

section Separation

/-- If the image of `C` lies in `S`, a point with coordinates in `C` lies in the lifted
support of `S`. -/
private theorem geometry_liftedSupport (g : CommonCoverSolve.Geometry)
    {C S : Set Plane}
    (hCS : (fun z ↦ g.center + g.basis z) '' C ⊆ S)
    (k : TorusInverse.Frequency) {Y : Plane}
    (hY : g.coordinates k Y ∈ C) : Y ∈ SlotGeometry.liftedSupport g.gap S := by
  refine ⟨g.center + g.basis (g.coordinates k Y), hCS ⟨_, hY, rfl⟩, ?_⟩
  have he : CommonCoverSolve.coverPower g.gap Y =
      TorusAverages.latticePoint k + (g.center + g.basis (g.coordinates k Y)) := by
    simp only [CommonCoverSolve.Geometry.coordinates, ContinuousLinearEquiv.apply_symm_apply]
    abel
  rw [← CommonCoverSolve.coverPower_apply, he]
  exact SlotGeometry.torusEq_symm (PartitionedCovariance.torusEq_lattice_add k _)

variable {B N0 : ℕ}

/-- The absolute auxiliary point of a carrier point lies in the lifted slot of its label. This
needs neither the threshold nor strip membership. -/
theorem labelCarrier_liftedSupport (l : SelectedPrimaryBounds.SignedLabel B N0)
    (n : ℕ) {x : Point} (hx : x ∈ SelectedInitialExcluded.labelCarrier l n) :
    SelectedPrimaryCovariance.absoluteAuxiliary n x ∈
      SlotGeometry.liftedSupport
        (SlotColoring.nativeIndex h (SelectedPrimaryCovariance.signedLabelOf (l.2, l.1)).1)
        (PartitionedCovariance.slotSet h slots.radius radialVector temporalVector
          (SelectedPrimaryCovariance.signedLabelOf (l.2, l.1))) := by
  obtain ⟨k, hk⟩ := hx
  refine geometry_liftedSupport (geometry l.1 l.2) ?_ k (sourceCell_subset_clock l.2 hk.2)
  exact (Set.image_mono (clockWindow l.2).core_subset_outer).trans
    (SelectedSignedGeometry.clock_outer_in_slot slots vectors_det outgoing.data.h_pos.le
      (SelectedPrimaryBounds.label_large l)
        (ChartScales.nativeIndex h (BaseChartJets.cellBand l.2)))

/-- Distinct label carriers are disjoint on the strip. Adjacent windows have disjoint slots. -/
theorem labelCarrier_disjoint (hN : geometricThreshold ≤ N0)
    (n : ℕ) {l m : SelectedPrimaryBounds.SignedLabel B N0} (hne : l ≠ m) :
    Disjoint
      ((BaseContextAssembly.nativeStrip nominal standardRegion).domain ∩
        SelectedInitialExcluded.labelCarrier l n)
      ((BaseContextAssembly.nativeStrip nominal standardRegion).domain ∩
        SelectedInitialExcluded.labelCarrier m n) := by
  apply Set.disjoint_left.mpr
  intro x hl hm
  have hadj := LabelSumBounds.closedWindow_adjacency l.2.val.property.1 m.2.val.property.1
    (fun he ↦ hne (signedLabel_injective he))
    (labelCarrier_window hN l n hl.1 hl.2) (labelCarrier_window hN m n hm.1 hm.2)
  exact Set.disjoint_left.mp (slots.disjoint _ _ hadj)
    (labelCarrier_liftedSupport l n hl.2) (labelCarrier_liftedSupport m n hm.2)

end Separation

end NavierStokes.SelectedCarrierGeometry
