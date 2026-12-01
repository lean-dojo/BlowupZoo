/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Current.WaveSupport

/-!
# Physical jet bounds for the current particular label sum

The particular waves of the current correction cycle are summed over spatial labels and a
finite set of harmonics. The closed label windows of Section 6.3 bound the number of labels
meeting a point, as in Lemma 6.3, by the size 2250 of the slot palette. The two column choices
are retained by the signed-label map and are already counted in this palette. The harmonic sum
stays explicit, so different harmonics may keep different constants. The last section derives
the per-mode regularity from the cycle invariant, which gives the physical derivative bounds of
Lemma 9.8 for the potential and pressure sums.

## Main definitions

* `Label`, `signedLabel`: current particular labels and their slot-coloring labels.
* `window`: the window point of a space-time point.
* `chartPoint`: the local chart point on a band.

## Main results

* `localPotential_jet_bound_of_invariant`, `localPressure_jet_bound_of_invariant`: under the
  cycle invariant, the jets of the potential and pressure sums are at most 2250 times the sum of
  the per-harmonic bounds.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 6.3 and the proof of Lemma 9.8: the bounded number of labels at a point and the jet
  bounds of the particular potential and pressure sums.
-/

noncomputable section

namespace NavierStokes.CurrentParticularLabelBounds

open Set Function Filter ProblemStatement
open CorrectionState CorrectionStep CorrectionInitialization.SelectedPrimary
open scoped Topology ContDiff BigOperators

/-- Labels of the current particular state: a primary label and a column. -/
abbrev Label (B N0 : ℕ) := SelectedParticularStageControls.Label B N0

variable {B N0 : ℕ}

/-- The slot-coloring label of a current particular label. -/
noncomputable def signedLabel (l : Label B N0) : SlotColoring.Label :=
  SelectedPrimaryCovariance.signedLabelOf (l.2, l.1)

/-- Distinct current labels have distinct signed labels. -/
private theorem signedLabel_injective : Injective (signedLabel (B := B) (N0 := N0)) := by
  intro l k he
  have hk := SelectedPrimaryCovariance.signedLabelOf_injective he
  exact Prod.ext (congrArg Prod.snd hk) (congrArg Prod.fst hk)

/-- Signed labels have level at least one. -/
private theorem signedLabel_level (l : Label B N0) : 1 ≤ (signedLabel l).1 :=
  l.2.val.property.1

/-- Physical position `(r, z, 1 - t)` of a space-time point. -/
noncomputable def windowPosition (w : SpaceTime) : SlotColoring.Position :=
  ![AnnularEndpoint.radius w, w.2 2, 1 - w.1]

/-- The window point of `w`: the logarithm of the physical scale and the position. -/
noncomputable def window (w : SpaceTime) : LabelSumBounds.WindowPoint :=
  (SquaredPartition.logCoordinate (PhysicalWaveSum.physicalQ h w), windowPosition w)

/-- The window position is continuous. -/
private theorem windowPosition_continuous : Continuous windowPosition := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact AnnularEndpoint.radius_continuous
  · exact (EuclideanSpace.proj 2).continuous.comp continuous_snd
  · exact continuous_const.sub continuous_fst

/-- The window point is continuous before the terminal time. -/
private theorem window_continuousAt {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal) :
    ContinuousAt window w := by
  have hq := PhysicalWaveSum.physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half ht
  have hc := (PhysicalWaveSum.physicalQ_smoothAt outgoing.data.h_pos
    outgoing.data.h_lt_half ht).continuousAt
  exact (((Real.continuousAt_log hq.ne').comp hc).neg.div_const _).prodMk
    windowPosition_continuous.continuousAt

/-- The local chart point associated with the native point of `w` on band `n`. -/
noncomputable def chartPoint (n : ℕ) (w : SpaceTime) : LocalSignedRequest.Point :=
  SelectedCarrierTransport.associatedPoint
    (SelectedCurrentParticularPhysical.nativePoint n w).1.1
    (SelectedCurrentParticularPhysical.nativePoint n w).2

/-- On the dyadic band, the chart point has positive time. -/
private theorem chartPoint_time_pos (n : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band h n) : 0 < (chartPoint n w).2.1.1 :=
  (SelectedCurrentWaveSupport.nativePoint_parameterDomain n hw).1

/-- The chart point has the physical scale of `w`. -/
private theorem chartPoint_scale (n : ℕ) {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal) :
    physicalScale n (chartPoint n w) = PhysicalWaveSum.physicalQ h w := by
  change ChartScales.Q n * SimilarityCoordinates.coordinateQ (2 * h)
    (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2 = _
  rw [SelectedCurrentWaveSupport.nativePoint_coordinateQ n ht]
  field_simp [(ChartScales.Q_pos n).ne']

/-- The chart point has the physical position of `w`. -/
private theorem chartPoint_position (n : ℕ) (w : SpaceTime) :
    physicalPosition n (chartPoint n w) = windowPosition w := by
  have hs := SelectedCurrentWaveSupport.nativePoint_slow n w
  have hr := SelectedCurrentWaveSupport.nativePoint_radius n w
  have hQ := (ChartScales.Q_pos n).ne'
  have hp (a : ℝ) : ChartScales.Q n ^ a * ChartScales.Q n ^ (-a) = 1 := by
    cas using ChartScales.Q_pos n
  funext i
  fin_cases i
  · change Real.sqrt (ChartScales.Q n) *
      (SelectedCurrentParticularPhysical.nativePoint n w).1.1.1 = AnnularEndpoint.radius w
    rw [hr, Real.sqrt_eq_rpow, ← mul_assoc, hp, one_mul]
  · change ChartScales.Q n ^ CoordinateAlgebra.D h *
      (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2.2 = w.2 2
    rw [hs, ← mul_assoc, hp, one_mul]
  · change ChartScales.Q n *
      (SelectedCurrentParticularPhysical.nativePoint n w).1.1.2.1 = 1 - w.1
    rw [hs, mul_div_cancel₀ _ hQ]

/-- The one-mesh native support is contained in the two-mesh
physical box. The column sign does not change the physical box. -/
private theorem nativeMask_physicalBox (L : CorrectionInitialization.SelectedPrimary.Label B N0)
    (j : Fin 2) {p : PhaseCalculus.Slow}
    (hp : p ∈ tsupport (PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand L)
      (PrimaryGeometryAssembly.label nominal L).2)) :
    position L p ∈ SlotColoring.physicalBox (CoordinateAlgebra.D h) (signedLabel (j, L)) := by
  have hb := PrimaryRepresentatives.nativeMask_tsupport_subset L.val.property.1
    (PrimaryGeometryAssembly.label nominal L).2 hp
  intro i
  have hscale : 0 < ChartScales.Q (BaseChartJets.cellBand L) ^
      SlotColoring.axisExponent (CoordinateAlgebra.D h) i :=
    Real.rpow_pos_of_pos (ChartScales.Q_pos _) _
  have hspacing := SquaredPartition.nativeSpacing_pos L.val.property.1
  have he : position L p i =
      ChartScales.Q (BaseChartJets.cellBand L) ^ SlotColoring.axisExponent
          (CoordinateAlgebra.D h) i *
        PrimaryRepresentatives.position p i := by
    fin_cases i <;> simp [position, PrimaryRepresentatives.position,
      SlotColoring.axisExponent, Real.sqrt_eq_rpow]
  change |position L p i - SlotColoring.width (CoordinateAlgebra.D h) i
      (BaseChartJets.cellBand L) * (((PrimaryGeometryAssembly.label nominal L).2 i : ℤ) : ℝ)| ≤
    2 * SlotColoring.width (CoordinateAlgebra.D h) i (BaseChartJets.cellBand L)
  rw [he]
  simp only [PrimaryRepresentatives.width_eq_scaled_spacing]
  rw [show ChartScales.Q (BaseChartJets.cellBand L) ^ SlotColoring.axisExponent
      (CoordinateAlgebra.D h) i *
      PrimaryRepresentatives.position p i -
      (ChartScales.Q (BaseChartJets.cellBand L) ^ SlotColoring.axisExponent
          (CoordinateAlgebra.D h) i *
        SquaredPartition.nativeSpacing (BaseChartJets.cellBand L)) *
          (((PrimaryGeometryAssembly.label nominal L).2 i : ℤ) : ℝ) =
      ChartScales.Q (BaseChartJets.cellBand L) ^ SlotColoring.axisExponent
          (CoordinateAlgebra.D h) i *
        (PrimaryRepresentatives.position p i -
            SquaredPartition.nativeSpacing (BaseChartJets.cellBand L) *
          (((PrimaryGeometryAssembly.label nominal L).2 i : ℤ) : ℝ)) by ring]
  rw [abs_mul, abs_of_pos hscale]
  have hi := mul_le_mul_of_nonneg_left (hb i) hscale.le
  rw [one_mul] at hi
  refine hi.trans ?_
  have hn := mul_nonneg hscale.le hspacing.le
  have he := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 by norm_num) hn
  simp only [one_mul] at he
  exact he

/-- Full refined support, including the native dyadic factor and the slow
mask, puts a physical point in the closed window of its signed label. -/
private theorem refinedCarrier_window (l : Label B N0) (n : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band h n)
    (hs : chartPoint n w ∈ SelectedCoreSupport.refinedCarrier (l.2, l.1) n) :
    window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) := by
  have hT := chartPoint_time_pos n hw
  obtain ⟨hb, _, hq⟩ := (SelectedCoreSupport.mem_refinedCarrier_iff (l.2, l.1) n hT).mp hs
  obtain ⟨k, hk⟩ := hb
  have hslow : SelectedPrimaryCovariance.nativePoint n (chartPoint n w) l.2 ∈
      tsupport (PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand l.2)
        (PrimaryGeometryAssembly.label nominal l.2).2) := hk.1
  have hbox := nativeMask_physicalBox l.2 l.1 hslow
  rw [SelectedPrimaryCovariance.nativePoint_position, chartPoint_position] at hbox
  have he := SelectedPrimaryCovariance.nativePoint_scale n hT l.2
  change ChartScales.Q (BaseChartJets.cellBand l.2) *
    SelectedCoreSupport.nativeQ (l.2, l.1) n (chartPoint n w) =
      physicalScale n (chartPoint n w) at he
  rw [chartPoint_scale n hw.1] at he
  have hleft : ChartScales.Q (BaseChartJets.cellBand l.2) / 2 ≤ PhysicalWaveSum.physicalQ h w := by
    have hb := mul_le_mul_of_nonneg_left hq.1 (ChartScales.Q_pos (BaseChartJets.cellBand l.2)).le
    nlinarith
  have hright : PhysicalWaveSum.physicalQ h w ≤ 2 * ChartScales.Q (BaseChartJets.cellBand l.2) := by
    cas
  have hlog := PhysicalWaveSum.logCoordinate_in_band
    (PhysicalWaveSum.physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half hw.1) hleft hright
  refine ⟨?_, hbox⟩
  change SquaredPartition.logCoordinate (PhysicalWaveSum.physicalQ h w) ∈
    Icc ((BaseChartJets.cellBand l.2 : ℝ) - 2) ((BaseChartJets.cellBand l.2 : ℝ) + 2)
  constructor <;> linarith [hlog.1, hlog.2]

/-- Where a current potential or pressure mode is nonzero, `w` lies in the closed
window of its signed label. -/
private theorem current_modes_window
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CycleState (Label B N0)) (l : Label B N0)
    (hs : HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))
    (j : ℤ) (n : ℕ) {w : SpaceTime} (hw : w ∈ ValidDyadicBandCover.band h n) :
    (SelectedCurrentParticularPhysical.localPotentialMode x l j n w ≠ 0 →
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l)) ∧
    (SelectedCurrentParticularPhysical.localPressureMode x l j n w ≠ 0 →
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l)) := by
  have hm := SelectedCurrentWaveSupport.current_modes_support hN x l hs j n hw
  exact ⟨fun hv ↦ refinedCarrier_window l n hw (hm.1 hv),
    fun hv ↦ refinedCarrier_window l n hw (hm.2 hv)⟩

/-! ## Finite harmonic sums with uniform spatial multiplicity -/

section Summation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial factor is 2250, independently of the number of labels.
Different harmonics may retain different constants. All jet hypotheses
are pointwise at `w`; the open band is used only for support and germs. -/
private theorem finite_modes_jet_bound (n : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band h n)
    (F : Finset (Label B N0)) (J : Finset ℤ) (f : Label B N0 → ℤ → SpaceTime → E)
    (m : ℕ)
    (hf : ∀ l ∈ F, ∀ j ∈ J, ContDiffAt ℝ m (f l j) w)
    (hs : ∀ l ∈ F, ∀ j ∈ J, ∀ y ∈ ValidDyadicBandCover.band h n, f l j y ≠ 0 →
      window y ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l))
    (C : ℤ → ℝ) (hC : ∀ j ∈ J, 0 ≤ C j)
    (hb : ∀ l ∈ F, ∀ j ∈ J,
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) →
      ‖iteratedFDeriv ℝ m (f l j) w‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m (fun y ↦ ∑ l ∈ F, ∑ j ∈ J, f l j y) w‖ ≤
      2250 * ∑ j ∈ J, C j := by
  classical
  have hj (j : ℤ) (hj : j ∈ J) :
      ‖iteratedFDeriv ℝ m (fun y ↦ ∑ l ∈ F, f l j y) w‖ ≤ 2250 * C j :=
    LabelSumBounds.finite_sum_jet_bound
      (ValidDyadicBandCover.band_open outgoing.data.h_pos outgoing.data.h_lt_half n) hw
      F signedLabel signedLabel_injective.injOn (fun l _ ↦ signedLabel_level l)
      (CoordinateAlgebra.D h) window (window_continuousAt hw.1) (fun l ↦ f l j) m
      (fun l hl ↦ hf l hl j hj) (fun l hl ↦ hs l hl j hj) (hC j hj)
      (fun l hl ↦ hb l hl j hj)
  have hsm (j : ℤ) (hj : j ∈ J) : ContDiffAt ℝ m (fun y ↦ ∑ l ∈ F, f l j y) w :=
    ContDiffAt.sum (fun l hl ↦ hf l hl j hj)
  have he : (fun y ↦ ∑ l ∈ F, ∑ j ∈ J, f l j y) =
      (fun y ↦ ∑ j ∈ J, ∑ l ∈ F, f l j y) := by
    funext y
    exact Finset.sum_comm
  rw [he, iteratedFDeriv_fun_sum_apply (u := J) hsm]
  calc
    _ ≤ ∑ j ∈ J, ‖iteratedFDeriv ℝ m (fun y ↦ ∑ l ∈ F, f l j y) w‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, 2250 * C j := Finset.sum_le_sum hj
    _ = 2250 * ∑ j ∈ J, C j := by rw [Finset.mul_sum]

end Summation

section Sums

variable (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (x : CycleState (Label B N0))
    (hs : ∀ l, HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
      (SelectedCoreSupport.refinedCarrier (l.2, l.1)) (x.coefficients.blocks l)
      (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))
    (n m : ℕ) {w : SpaceTime} (hw : w ∈ ValidDyadicBandCover.band h n)

include hN hs hw

/-- Jet bound for the local potential sum: 2250 times the sum of the per-harmonic
bounds. -/
private theorem localPotential_jet_bound (C : ℤ → ℝ)
    (hC : ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, 0 ≤ C j)
    (hf : ∀ l ∈ x.coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      ContDiffAt ℝ m (SelectedCurrentParticularPhysical.localPotentialMode x l j n) w)
    (hb : ∀ l ∈ x.coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) →
      ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPotentialMode x l j n) w‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPotential x n) w‖ ≤
      2250 * ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, C j :=
  finite_modes_jet_bound n hw (x.coefficients.labels n)
    (ParticularWaveAssembly.modes x.coefficients.residualBand)
    (fun l j ↦ SelectedCurrentParticularPhysical.localPotentialMode x l j n) m hf
    (fun l _ j _ _y hy ↦ (current_modes_window hN x l (hs l) j n hy).1) C hC hb

/-- Jet bound for the local pressure sum: 2250 times the sum of the per-harmonic
bounds. -/
private theorem localPressure_jet_bound (C : ℤ → ℝ)
    (hC : ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, 0 ≤ C j)
    (hf : ∀ l ∈ x.coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      ContDiffAt ℝ m (SelectedCurrentParticularPhysical.localPressureMode x l j n) w)
    (hb : ∀ l ∈ x.coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) →
      ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPressureMode x l j n) w‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPressure x n) w‖ ≤
      2250 * ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, C j :=
  finite_modes_jet_bound n hw (x.coefficients.labels n)
    (ParticularWaveAssembly.modes x.coefficients.residualBand)
    (fun l j ↦ SelectedCurrentParticularPhysical.localPressureMode x l j n) m hf
    (fun l _ j _ _y hy ↦ (current_modes_window hN x l (hs l) j n hy).2) C hC hb

end Sums

/-! ## The incoming invariant supplies all mode regularity -/

section Invariant

variable {σ : ℝ} {x : CycleState (SelectedInitialization.Index B N0)}
    (H : SelectedParticularCycleData.Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)

include H hN

/-- Per-mode physical smoothness on the whole open valid band, including
the axis. The invariant supplies source regularity and the raw
boundary values; at the axis the retained support gives a zero germ. -/
private theorem current_modes_contDiffAt (l : Label B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ)
    {w : SpaceTime} (hw : w ∈ ValidDyadicBandCover.band h n) :
    ContDiffAt ℝ ∞ (SelectedCurrentParticularPhysical.localPotentialMode
      (SelectedCycleParameters.particularState x) l j n) w ∧
    ContDiffAt ℝ ∞ (SelectedCurrentParticularPhysical.localPressureMode
      (SelectedCycleParameters.particularState x) l j n) w := by
  by_cases ha : PhysicalGraphBounds.radialProjection w = 0
  · have hs : HarmonicSourceSupport.InputSupportOn SelectedInitialization.geometry.domain
        (SelectedCoreSupport.refinedCarrier (l.2, l.1))
        ((SelectedCycleParameters.particularState x).coefficients.blocks l)
        ((SelectedCycleParameters.particularState x).coefficients.gaussian l)
        ((SelectedCycleParameters.particularState x).coefficients.aliasCoefficients l) :=
      H.inputSupport (l.2, l.1)
    have hh := SelectedCurrentWaveSupport.current_mode_annulus hN
      (SelectedCycleParameters.particularState x) l hs j 0
    exact ⟨contDiffAt_const.congr_of_eventuallyEq
      (hh.1.axis_zero_germ outgoing.data.h_pos outgoing.data.h_lt_half
        (PrimaryTargetBounds.leftRadius_pos nominal) (Nat.zero_le n) hw ha),
      contDiffAt_const.congr_of_eventuallyEq
      (hh.2.axis_zero_germ outgoing.data.h_pos outgoing.data.h_lt_half
        (PrimaryTargetBounds.leftRadius_pos nominal) (Nat.zero_le n) hw ha)⟩
  · have hpos : 0 < ‖PhysicalGraphBounds.radialProjection w‖ := norm_pos_iff.mpr ha
    have hc := SelectedCurrentParticularPhysical.chosenChart_valid ha
    have hm : SelectedCurrentParticularPhysical.nativePoint n w ∈
        SelectedCurrentParticularPhysical.nativeDomain :=
      ⟨SelectedCurrentWaveSupport.nativePoint_parameterDomain n hw, mem_univ _⟩
    exact SelectedCurrentParticularPhysical.localModes_contDiffAt_of_invariant H hN
      (l.2, l.1) j hj n hpos
      (PhysicalWaveSum.chooseChart ‖PhysicalGraphBounds.radialProjection w‖
        (PhysicalGraphBounds.radialProjection w)) hc hm

/-- The local potential jet bound with regularity and support taken from the
cycle invariant. -/
theorem localPotential_jet_bound_of_invariant (n m : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band h n) (C : ℤ → ℝ)
    (hC : ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, 0 ≤ C j)
    (hb : ∀ l ∈ (SelectedCycleParameters.particularState x).coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) →
      ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPotentialMode
        (SelectedCycleParameters.particularState x) l j n) w‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPotential
      (SelectedCycleParameters.particularState x) n) w‖ ≤
      2250 * ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, C j :=
  localPotential_jet_bound hN (SelectedCycleParameters.particularState x)
    (fun l ↦ H.inputSupport (l.2, l.1)) n m hw C hC
    (fun l _ j hj ↦ (current_modes_contDiffAt H hN l j
      ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 n hw).1.of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)) hb

/-- The local pressure jet bound with regularity and support taken from the
cycle invariant. -/
theorem localPressure_jet_bound_of_invariant (n m : ℕ) {w : SpaceTime}
    (hw : w ∈ ValidDyadicBandCover.band h n) (C : ℤ → ℝ)
    (hC : ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, 0 ≤ C j)
    (hb : ∀ l ∈ (SelectedCycleParameters.particularState x).coefficients.labels n,
      ∀ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      window w ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabel l) →
      ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPressureMode
        (SelectedCycleParameters.particularState x) l j n) w‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m (SelectedCurrentParticularPhysical.localPressure
      (SelectedCycleParameters.particularState x) n) w‖ ≤
      2250 * ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand, C j :=
  localPressure_jet_bound hN (SelectedCycleParameters.particularState x)
    (fun l ↦ H.inputSupport (l.2, l.1)) n m hw C hC
    (fun l _ j hj ↦ (current_modes_contDiffAt H hN l j
      ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 n hw).2.of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)) hb

end Invariant

end NavierStokes.CurrentParticularLabelBounds
