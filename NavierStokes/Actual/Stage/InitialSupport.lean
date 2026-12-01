/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Stage.InitialCopies

/-!
# Supports of the initial physical copies

Support step of the initial stage in the proof of Proposition 9.5. The copies of the initial
primary potential and pressure vanish outside explicit lattice cells, only finitely many of which
meet a neighborhood of each point. The last section moves the support statements from the native
slow coordinates to physical space-time through the common lift of each band.

## Main definitions

* `slowInput`, `nativeAt`: the native point of a lifted point.
* `baseCells`, `slowCell`, `cells`: the lattice cells of a band label.
* `potentialCells`, `pressureCells`: the support cells of the initial copies.
* `innerRadius`, `outerRadius`: the radii of the physical support annulus.

## Main results

* `cut_pair_support`: every nonzero cut velocity or pressure lies in the target radii and the
  slow and clock cores.
* `cut_pair_annulus`: at positive time the same points lie in the annulus.
* `spatialMask_physical`: the spatial mask in physical coordinates.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.5: the supports of the initial potential and pressure copies.
-/

open NavierStokes.PhysicalGraphBounds (LiftPoint)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.InitialPhysicalData

open Set Function Filter WeightedClasses HarmonicCalculus
open CorrectionInitialization SelectedPrimaryBounds
open scoped Topology ContDiff BigOperators

attribute [local instance] Classical.propDecidable

section NativeSupport

variable {B N0 : ℕ}

/-- Every signed label is near its own cell band. -/
theorem near_self (l : SignedLabel B N0) : Near l (BaseChartJets.cellBand l.2) :=
  ⟨(by have hh : 4 ≤ BaseChartJets.cellBand l.2 := label_large l; omega), CommonWindow.self_mem _⟩

/-- At its own band, the copy point keeps the slow coordinates and moves the fast ones to
copy `k` of the band geometry. -/
theorem copyPoint_self (l : SignedLabel B N0) (k : Frequency) (x : SelectedSignedGeometry.Native) :
    copyPoint l (BaseChartJets.cellBand l.2) k x =
      (x.1, (geometry (bandLabel l)).coordinates k x.2) := by
  have hQ := ChartScales.Q_pos (BaseChartJets.cellBand l.2)
  change (SelectedSignedGeometry.slowChange SelectedPrimary.h
    (ChartScales.Q (BaseChartJets.cellBand l.2))
      (ChartScales.Q (BaseChartJets.cellBand l.2)) x.1, _) = _
  apply Prod.ext
  · simp only [SelectedSignedGeometry.slowChange_apply, PhysicalParticularWave.ratioPower,
      div_self (Real.rpow_pos_of_pos hQ _).ne', one_mul]
  · rfl

/-- At its own band, a copied field is the field at the copy point. -/
private theorem copied_self {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : SignedLabel B N0 → SelectedSignedGeometry.Native → E)
    (l : SignedLabel B N0) (k : Frequency) (x : SelectedSignedGeometry.Native) :
    copied a f l (BaseChartJets.cellBand l.2) k x =
      f l (x.1, (geometry (bandLabel l)).coordinates k x.2) := by
  have hQ := Real.rpow_pos_of_pos (ChartScales.Q_pos (BaseChartJets.cellBand l.2)) a
  simp only [copied, ite_eq_left (near_self l), coefficientScale, PhysicalParticularWave.ratioPower,
    div_self hQ.ne', one_smul, copyPoint_self]

/-- Where the cut velocity or pressure is nonzero, the spatial mask is nonzero. -/
theorem cut_pair_mask (l : SignedLabel B N0) (x : SelectedSignedGeometry.Native)
    (hne : cutNativeVelocity l x ≠ 0 ∨ cutNativePressure l x ≠ 0) :
    SelectedPrimary.spatialMask l.2 x.1 ≠ 0 := by
  intro hm
  have hv : SelectedPrimary.rawVelocity l.1 l.2 x = 0 := by
    simp [SelectedPrimary.rawVelocity, PartitionedCovariance.amplitude, hm]
  have hp := SelectedPrimary.rawPressure_zero_of_velocity_zero l.1 l.2 x hv
  rcases hne with hne | hne
  · apply hne
    simp [cutNativeVelocity, SelectedPrimary.attachedRawVelocity, WaveEdgeExtension.nativeExtension,
      WaveEdgeExtension.extension, SelectedPrimary.outerRawVelocity, hv]
  · apply hne
    simp [cutNativePressure, SelectedPrimary.attachedRawPressure, WaveEdgeExtension.nativeExtension,
      WaveEdgeExtension.extension, SelectedPrimary.outerRawPressure, hp]

/-- Where the cut velocity or pressure is nonzero, the native radius lies in the target
interval, the chart scale in `(1/2, 2)`, the slow point in the slow core and the fast point in
the core of the clock window. -/
theorem cut_pair_support (l : SignedLabel B N0) (x : SelectedSignedGeometry.Native)
    (hne : cutNativeVelocity l x ≠ 0 ∨ cutNativePressure l x ≠ 0) :
    WaveEdgeExtension.nativeRadius SelectedPrimary.h x ∈
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
    SimilarityHomogeneity.chartQ SelectedPrimary.h x.1 ∈ Ioo (1 / 2 : ℝ) 2 ∧
    x.1 ∈ SelectedGaussianCoverage.slowMaskCore SelectedPrimary.certificate
      SelectedPrimary.modulation
      (SelectedPrimary.choice B N0).prepared l.2 ∧
    x.2 ∈ (SelectedPrimary.clockWindow l.2).core := by
  have hm := cut_pair_mask l x hne
  replace hne : SelectedPrimary.attachedRawVelocity l.1 l.2 x ≠ 0 ∨
      SelectedPrimary.attachedRawPressure l.1 l.2 x ≠ 0 :=
    hne.imp (fun hv hz ↦ hv (by simp [cutNativeVelocity, hz]))
      (fun hp hz ↦ hp (by simp [cutNativePressure, hz]))
  refine ⟨?_, SelectedPrimary.spatialMask_q_range l.2 x.1 hm,
    SelectedPrimary.spatialMask_native_support l.2 x.1 hm,
    hne.elim (SelectedPrimary.mem_core_of_attachedRawVelocity_ne_zero l.1 l.2 x)
      (SelectedPrimary.mem_core_of_attachedRawPressure_ne_zero l.1 l.2 x)⟩
  by_contra ho
  exact hne.elim (· (WaveEdgeExtension.nativeExtension_outside SelectedPrimary.nominal _ ho))
    (· (WaveEdgeExtension.nativeExtension_outside SelectedPrimary.nominal _ ho))

end NativeSupport

section SupportedCells

variable {B N0 : ℕ}

/-- The slow native coordinates of a lifted point, through the cylindrical map and the mean
equivalence. -/
noncomputable def slowInput (x : LiftPoint) : PhaseCalculus.Slow :=
  (SelectedSignedGeometry.meanEquiv.symm (PhysicalClassBounds.cylindricalMap x)).1

/-- The slow input is continuous. -/
private theorem slowInput_continuous : Continuous slowInput :=
  (SelectedSignedGeometry.meanEquiv.symm.continuous.comp
    CartesianCopySource.cylindricalMap_continuous).fst

/-- The native point of a lifted point at copy `k` of band `L`. -/
noncomputable def nativeAt (L : PhysicalWaveSum.BandLabel) (k : Frequency) (x : LiftPoint) :
    SelectedSignedGeometry.Native := (slowInput x, (geometry L).coordinates k x.2)

/-- At its own band, the copy amplitude at the cylindrical map is the cut velocity at the
native point. -/
theorem copyAmplitude_nativeAt (l : SignedLabel B N0) (k : Frequency) (x : LiftPoint) :
    copyAmplitude l k (BaseChartJets.cellBand l.2) (PhysicalClassBounds.cylindricalMap x, 0) =
      cutNativeVelocity l (nativeAt (bandLabel l) k x) := by
  rw [copyAmplitude, copied_self]
  rfl

/-- At its own band, the copy pressure coefficient at the cylindrical map is the cut pressure
at the native point. -/
theorem copyPressure_nativeAt (l : SignedLabel B N0) (k : Frequency) (x : LiftPoint) :
    copyPressureCoefficient l k (BaseChartJets.cellBand l.2)
      (PhysicalClassBounds.cylindricalMap x, 0) =
      cutNativePressure l (nativeAt (bandLabel l) k x) := by
  rw [copyPressureCoefficient, copied_self]
  rfl

/-- A nonzero source family value comes from a signed label on the band, with harmonic `1`,
and a nonzero coefficient. -/
private theorem sourceFamily_nonzero {E : Type} [Zero E]
    (f : (SignedLabel B N0 × Frequency) → ℕ → LocalSignedRequest.Point → E)
    (I : SourceIndex) (n : ℕ) (x : LocalSignedRequest.Point)
    (hne : sourceFamily f I n x ≠ 0) :
    ∃ l : SignedLabel B N0, bandLabel l = I.1.1 ∧ I.1.2.val = 1 ∧ n = I.1.1.val.1 ∧
      f (l, I.2) n x ≠ 0 := by
  by_cases hn : n = I.1.1.val.1
  · by_cases hL : I.1.1 ∈ active (B := B) (N0 := N0)
    · by_cases hI : I.1.2.val = 1
      · refine ⟨selected I.1.1 hL, selected_label _ _, hI, hn, ?_⟩
        simpa only [sourceFamily, ite_eq_left hn, sourceChoice, dite_eq_left hL,
          ite_eq_left hI] using hne
      · exact (hne
          (by simp only [sourceFamily, ite_eq_left hn, sourceChoice, dite_eq_left hL,
            ite_eq_right hI])).elim
    · exact (hne (by simp only [sourceFamily, ite_eq_left hn, sourceChoice, dite_eq_right hL])).elim
  · exact (hne (by simp only [sourceFamily, ite_eq_right hn])).elim

/-- A nonzero potential amplitude comes from a signed label with positive time and nonzero
cut velocity at the native point. -/
theorem potential_amplitude_data (i : Fin 3) (k : Frequency) (I : PhysicalWaveSum.WaveIndex 1)
    (x : LiftPoint) (hx : (potentialFamily B N0 i).amplitude k I x ≠ 0) :
    ∃ l : SignedLabel B N0, bandLabel l = I.1 ∧ I.2.val = 1 ∧ 0 < x.1.1 ∧
      cutNativeVelocity l (nativeAt I.1 k x) ≠ 0 := by
  have ht : 0 < x.1.1 := by
    by_contra ht
    exact hx (by simp only [potentialFamily, ite_eq_right ht])
  have hs : nativePotentialSource B N0 (I, k) I.1.val.1
    (PhysicalClassBounds.cylindricalMap x) ≠ 0 := by
    intro hz
    exact hx (by simp only [potentialFamily, ite_eq_left ht, CartesianCopySource.rotatedSource,
      hz, map_zero, Pi.zero_apply, smul_zero])
  obtain ⟨l, hl, hI, _, hn⟩ := sourceFamily_nonzero _ (I, k) I.1.val.1
    (PhysicalClassBounds.cylindricalMap x) hs
  have hm : I.1.val.1 = BaseChartJets.cellBand l.2 :=
    (congrArg (fun L : PhysicalWaveSum.BandLabel ↦ L.val.1) hl).symm
  have ha : copyAmplitude l k I.1.val.1 (PhysicalClassBounds.cylindricalMap x, 0) ≠ 0 := by
    intro hz
    exact hn (by simp [copyPotentialCoefficient, CurlClassBounds.normalCoefficient,
      CurlClassBounds.normalCross, hz])
  rw [hm, copyAmplitude_nativeAt, hl] at ha
  exact ⟨l, hl, hI, ht, ha⟩

/-- A nonzero pressure amplitude comes from a signed label with positive time and nonzero
cut pressure at the native point. -/
theorem pressure_amplitude_data (k : Frequency) (I : PhysicalWaveSum.WaveIndex 1)
    (x : LiftPoint) (hx : (pressureFamily B N0).amplitude k I x ≠ 0) :
    ∃ l : SignedLabel B N0, bandLabel l = I.1 ∧ I.2.val = 1 ∧ 0 < x.1.1 ∧
      cutNativePressure l (nativeAt I.1 k x) ≠ 0 := by
  have ht : 0 < x.1.1 := by
    by_contra ht
    exact hx (by simp only [pressureFamily, ite_eq_right ht])
  have hs : nativePressureSource B N0 (I, k) I.1.val.1
    (PhysicalClassBounds.cylindricalMap x) ≠ 0 := by
    intro hz
    exact hx (by simp only [pressureFamily, ite_eq_left ht, hz, smul_zero])
  obtain ⟨l, hl, hI, _, hn⟩ := sourceFamily_nonzero _ (I, k) I.1.val.1
    (PhysicalClassBounds.cylindricalMap x) hs
  have hm : I.1.val.1 = BaseChartJets.cellBand l.2 :=
    (congrArg (fun L : PhysicalWaveSum.BandLabel ↦ L.val.1) hl).symm
  rw [hm, copyPressure_nativeAt, hl] at hn
  exact ⟨l, hl, hI, ht, hn⟩

/-- The native lattice cells of band `L`, cut out by the core of the clock window. -/
noncomputable def baseCells (L : PhysicalWaveSum.BandLabel) :
    PeriodizedWaveBounds.Cells LiftPoint Frequency :=
  PeriodizedWaveBounds.nativeCells (fun _ ↦ geometry L)
    (fun _ ↦ (SelectedSignedGeometry.clockWindow SelectedPrimary.slots L.val.1).core)
    (fun _ ↦ (SelectedSignedGeometry.clockWindow SelectedPrimary.slots L.val.1).core_compact)
    (fun _ ↦
      (SelectedSignedGeometry.clockWindow_injective SelectedPrimary.slots
        SelectedPrimary.vectors_det
      SelectedPrimary.outgoing.data.h_pos.le L.property (gap L)).mono
        (Set.image_mono
          (SelectedSignedGeometry.clockWindow SelectedPrimary.slots L.val.1).core_subset_outer))

/-- The lifted points whose slow input lies in the slow core of the selected label; empty on
inactive bands. -/
noncomputable def slowCell (L : PhysicalWaveSum.BandLabel) : Set LiftPoint :=
  if hL : L ∈ active (B := B) (N0 := N0) then slowInput ⁻¹'
    SelectedGaussianCoverage.slowMaskCore SelectedPrimary.certificate SelectedPrimary.modulation
      (SelectedPrimary.choice B N0).prepared (selected L hL).2
  else ∅

/-- Slow cells are closed. -/
private theorem slowCell_closed (L : PhysicalWaveSum.BandLabel) :
    IsClosed (slowCell (B := B) (N0 := N0) L) := by
  unfold slowCell
  split_ifs with hL
  · exact (SelectedGaussianCoverage.slowMaskCore_closed _ _ _ _).preimage slowInput_continuous
  · exact isClosed_empty

/-- Closed slow support is retained alongside the individual native
rectangle.  Phase bounds are never requested outside this support. -/
noncomputable def cells (L : PhysicalWaveSum.BandLabel) :
    PeriodizedWaveBounds.Cells LiftPoint Frequency where
  carrier n k := (baseCells L).carrier n k ∩ slowCell (B := B) (N0 := N0) L
  closed n k := ((baseCells L).closed n k).inter (slowCell_closed L)
  locallyFinite n := ((baseCells L).locallyFinite n).subset (fun _ ↦ inter_subset_left)
  unique n i j x hi hj := (baseCells L).unique n i j x hi.1 hj.1

/-- Membership in a cell of `bandLabel l`: the fast point lies in the clock-window core and
the slow point in the slow core. -/
private theorem cells_bandLabel (l : SignedLabel B N0) (n : ℕ) (k : Frequency) (x : LiftPoint) :
    x ∈ (cells (B := B) (N0 := N0) (bandLabel l)).carrier n k ↔
      (nativeAt (bandLabel l) k x).2 ∈ (SelectedPrimary.clockWindow l.2).core ∧
      (nativeAt (bandLabel l) k x).1 ∈
        SelectedGaussianCoverage.slowMaskCore SelectedPrimary.certificate SelectedPrimary.modulation
          (SelectedPrimary.choice B N0).prepared l.2 := by
  have hl : bandLabel l ∈ active (B := B) (N0 := N0) := ⟨l, rfl⟩
  simp only [cells, baseCells, PeriodizedWaveBounds.nativeCells, PeriodizedWaveBounds.nativeCell,
    slowCell, dite_eq_left hl, selected_eq, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage,
    nativeAt]
  rfl

/-- Support cells for the potential family. -/
noncomputable def potentialCells (B N0 : ℕ) (i : Fin 3) :
    PhysicalCopyBounds.SupportCells (potentialFamily B N0 i) where
  cells := cells
  support I k x hx := by
    obtain ⟨l, hl, _, _, hn⟩ := potential_amplitude_data i k I x hx
    have hi := cut_pair_support l (nativeAt I.1 k x) (Or.inl hn)
    rw [← hl, cells_bandLabel]
    simpa only [hl] using And.intro hi.2.2.2 hi.2.2.1

/-- Support cells for the pressure family. -/
noncomputable def pressureCells (B N0 : ℕ) :
    PhysicalCopyBounds.SupportCells (pressureFamily B N0) where
  cells := cells
  support I k x hx := by
    obtain ⟨l, hl, _, _, hn⟩ := pressure_amplitude_data k I x hx
    have hi := cut_pair_support l (nativeAt I.1 k x) (Or.inr hn)
    rw [← hl, cells_bandLabel]
    simpa only [hl] using And.intro hi.2.2.2 hi.2.2.1

end SupportedCells

section PhysicalSupport

variable {B N0 : ℕ}

/-- The inner radius of the annulus: a quarter of the left target radius. -/
noncomputable def innerRadius : ℝ := PrimaryTargetBounds.leftRadius SelectedPrimary.nominal / 4
/-- The outer radius of the annulus: twice the right target radius. -/
noncomputable def outerRadius : ℝ := 2 * PrimaryTargetBounds.rightRadius SelectedPrimary.nominal

/-- The inner radius is positive. -/
theorem innerRadius_pos : 0 < innerRadius :=
  div_pos (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal) (by norm_num)

/-- At positive time, a nonzero cut velocity or pressure places the cylindrical point in the
strip. -/
theorem cut_pair_domain (l : SignedLabel B N0) (L : PhysicalWaveSum.BandLabel)
    (k : Frequency) (x : LiftPoint) (ht : 0 < x.1.1)
    (hne : cutNativeVelocity l (nativeAt L k x) ≠ 0 ∨ cutNativePressure l (nativeAt L k x) ≠ 0) :
    PhysicalClassBounds.cylindricalMap x ∈ strip.domain := by
  have hd := cut_pair_support l (nativeAt L k x) hne
  apply (BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal region _).mpr
  exact ⟨⟨ht, hd.2.1⟩, hd.1⟩

/-- At positive time, a nonzero cut velocity or pressure places the lifted point in the
annulus with `‖(z, t)‖ ≤ 2`. -/
theorem cut_pair_annulus (l : SignedLabel B N0) (L : PhysicalWaveSum.BandLabel)
    (k : Frequency) (x : LiftPoint) (ht : 0 < x.1.1)
    (hne : cutNativeVelocity l (nativeAt L k x) ≠ 0 ∨ cutNativePressure l (nativeAt L k x) ≠ 0) :
    PhysicalGraphBounds.liftXY x ∈ PhysicalGraphBounds.annulus innerRadius outerRadius ∧
      ‖PhysicalGraphBounds.liftZT x‖ ≤ 2 := by
  have hd := cut_pair_support l (nativeAt L k x) hne
  let q := SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) (x.1.1, x.1.2.2.2)
  have hqlo : (1 / 2 : ℝ) < q := hd.2.1.1
  have hqhi : q < 2 := hd.2.1.2
  have hq : 0 < q := lt_trans (by norm_num) hqlo
  have hs := Real.sqrt_pos.mpr hq
  have hslo : (1 / 2 : ℝ) ≤ Real.sqrt q :=
    (Real.le_sqrt (by norm_num) hq.le).mpr (by nlinarith)
  have hshi : Real.sqrt q ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hradius : WaveEdgeExtension.nativeRadius SelectedPrimary.h (nativeAt L k x) =
      PolarCharts.radius (PhysicalGraphBounds.liftXY x) / Real.sqrt q := by
    rw [WaveEdgeExtension.nativeRadius_eq_qLength]
    rfl
  rw [hradius] at hd
  have hrlo : PrimaryTargetBounds.leftRadius SelectedPrimary.nominal * Real.sqrt q <
      PolarCharts.radius (PhysicalGraphBounds.liftXY x) :=
    (lt_div_iff₀ hs).mp hd.1.1
  have hrhi : PolarCharts.radius (PhysicalGraphBounds.liftXY x) <
      PrimaryTargetBounds.rightRadius SelectedPrimary.nominal * Real.sqrt q :=
    (div_lt_iff₀ hs).mp hd.1.2
  have ha := PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal
  have hb := ha.trans (PrimaryTargetBounds.radii_ordered SelectedPrimary.nominal)
  have hnhi : ‖PhysicalGraphBounds.liftXY x‖ ≤ outerRadius := by
    apply (PolarCharts.norm_le_radius _).trans
    change _ ≤ 2 * PrimaryTargetBounds.rightRadius SelectedPrimary.nominal
    nlinarith
  have hnlo : innerRadius ≤ ‖PhysicalGraphBounds.liftXY x‖ := by
    have hh := PolarCharts.radius_le_two_norm (PhysicalGraphBounds.liftXY x)
    change PrimaryTargetBounds.leftRadius SelectedPrimary.nominal / 4 ≤ _
    nlinarith
  refine ⟨⟨?_, hnlo⟩, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hnhi
  · have hz := SelectedSignedPhysicalData.normalized_slow_norm
      SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half ht hqlo.le hqhi.le
    change max ‖x.1.2.2.2‖ ‖x.1.1‖ ≤ 2
    change max ‖x.1.1‖ ‖x.1.2.2.2‖ ≤ 2 at hz
    simpa only [max_comm] using hz

/-- The common lift and the physical lift have the same axial-time part. -/
theorem liftZT_common (h : ℝ) (n d : ℕ) (w : ProblemStatement.SpaceTime) :
    PhysicalGraphBounds.liftZT (PhysicalWaveSum.commonLift h n d w) =
      PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n w) := rfl

/-- The slow input of the common lift is the native slow point of the mean graph with gap
zero. -/
theorem slowInput_common (h : ℝ) (n d : ℕ) (w : ProblemStatement.SpaceTime) :
    slowInput (PhysicalWaveSum.commonLift h n d w) =
      SelectedSignedPhysicalData.nativeSlow (PhysicalMeanJetBounds.graph h n 0 w) := rfl

/-- The carrier center of a band label is the signed physical center. -/
theorem carrier_center (L : PhysicalWaveSum.BandLabel) (k : Frequency) :
    (carrier (B := B) (N0 := N0) L k).center =
      SelectedSignedPhysicalData.center (h := SelectedPrimary.h) L.val k := by
  by_cases hL : L ∈ active (B := B) (N0 := N0)
  · rw [carrier, dite_eq_left hL, selectedCarrier_center]
    have he : spatialLabel (selected (B := B) (N0 := N0) L hL) = L.val :=
      congrArg Subtype.val (selected_label (B := B) (N0 := N0) L hL)
    rw [he]
  · simp only [carrier, dite_eq_right hL, SelectedSignedPhysicalData.carrier]

/-- The carrier times the angular frequency is an integer. -/
theorem carrier_integer (L : PhysicalWaveSum.BandLabel) (k : Frequency) :
    ∃ m : ℤ, (ChartScales.carrier SelectedPrimary.h L.val.1 : ℝ) *
      (carrier (B := B) (N0 := N0) L k).angular = m := by
  by_cases hL : L ∈ active (B := B) (N0 := N0)
  · refine ⟨PrimaryGeometryAssembly.angularMode SelectedPrimary.certificate
      SelectedPrimary.modulation
      (SelectedPrimary.choice B N0).prepared (selected L hL).1 (selected L hL).2, ?_⟩
    rw [carrier, dite_eq_left hL, ← selected_band L hL]
    exact PrimaryGeometryAssembly.carrier_mul_phase_p _ _ _ SelectedPrimary.slots.radius_pos _ _
  · exact ⟨0, by simp [carrier, hL, SelectedSignedPhysicalData.carrier]⟩

/-- The gap of a band is at most the common gap. -/
theorem gap_bound (L : PhysicalWaveSum.BandLabel) : gap L ≤ CommonWindow.gap SelectedPrimary.h := by
  have hh := CommonWindow.native_le_index_add SelectedPrimary.h
    SelectedPrimary.outgoing.data.h_pos.le L.val.1
  unfold gap
  omega

/-- The gap of a band is at most its native index. -/
theorem gap_native (L : PhysicalWaveSum.BandLabel) : gap L ≤ ChartScales.nativeIndex
    SelectedPrimary.h L.val.1 :=
  Nat.sub_le _ _

/-- The physical position of the mean graph point is the physical position of the space-time
point. -/
theorem physicalPosition_graph (n d : ℕ) (w : ProblemStatement.SpaceTime) :
    SelectedPrimary.physicalPosition n (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w) =
      PhysicalWaveSum.physicalPosition w := by
  funext i
  fin_cases i
  · change Real.sqrt (ChartScales.Q n) * (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w).1 =
      PolarCharts.radius (PhysicalGraphBounds.radialProjection w)
    rw [PhysicalMeanJetBounds.graph_radius, ← PhysicalGraphBounds.unscale_radial n w,
      PolarCharts.radius_smul (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _), Real.sqrt_eq_rpow]
  · change ChartScales.Q n ^ CoordinateAlgebra.D SelectedPrimary.h *
      (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w).2.1.2 = w.2 2
    rw [PhysicalMeanJetBounds.graph_slow, ← mul_assoc,
      ← Real.rpow_add (ChartScales.Q_pos n)]
    simp only [add_neg_cancel, Real.rpow_zero, one_mul]
  · change ChartScales.Q n * (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w).2.1.1 = 1 - w.1
    rw [PhysicalMeanJetBounds.graph_slow, mul_div_cancel₀ _ (ChartScales.Q_pos n).ne']

/-- On the preterminal domain, the physical scale of the mean graph point is the physical
`Q`. -/
theorem physicalScale_graph (n d : ℕ) {w : ProblemStatement.SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal) :
    SelectedPrimary.physicalScale n (PhysicalMeanJetBounds.graph SelectedPrimary.h n d w) =
      PhysicalWaveSum.physicalQ SelectedPrimary.h w := by
  change ChartScales.Q n * SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) _ = _
  rw [PhysicalMeanJetBounds.graph_q_eq SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half n d hw,
    mul_div_cancel₀ _ (ChartScales.Q_pos n).ne']

/-- On the preterminal domain, the spatial mask at the common lift is the physical mask. -/
theorem spatialMask_physical (l : SignedLabel B N0) (d : ℕ) {w : ProblemStatement.SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal) :
    SelectedPrimary.spatialMask l.2 (slowInput (PhysicalWaveSum.commonLift SelectedPrimary.h
      (BaseChartJets.cellBand l.2) d w)) =
      PhysicalWaveSum.physicalMask (CoordinateAlgebra.D SelectedPrimary.h) (bandLabel l).val
        (PhysicalWaveSum.physicalParams SelectedPrimary.h w) := by
  let x := PhysicalMeanJetBounds.graph SelectedPrimary.h (BaseChartJets.cellBand l.2) d w
  have he := SelectedPrimaryCovariance.nativePoint_mask (BaseChartJets.cellBand l.2) (x := x)
    (PhysicalMeanJetBounds.graph_time_pos SelectedPrimary.h (BaseChartJets.cellBand l.2) d hw) l.2
  have hp : SelectedPrimaryCovariance.nativePoint (BaseChartJets.cellBand l.2) x l.2 =
      slowInput (PhysicalWaveSum.commonLift SelectedPrimary.h (BaseChartJets.cellBand l.2) d w) :=
    SelectedPrimary.nativeSlow_toAbsolute l.2 x
  rw [hp] at he
  dsimp only [x] at he
  rw [physicalPosition_graph, physicalScale_graph _ _ hw] at he
  exact he

end PhysicalSupport

end NavierStokes.InitialPhysicalData
