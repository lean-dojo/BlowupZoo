/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Initialization
import NavierStokes.Original.Iteration.Context.StressClasses
import NavierStokes.Analysis.Calculus.FiniteHeadClass
import CAS.ExactTactic

/-!
# Covariance of the fixed physical primary family

The averaged covariance of the primary tangent family, the input to Proposition 7.5 and
Section 7.3. The phases, native matrices, masks and physical labels are those of
`CorrectionInitialization.SelectedPrimary`, and the finite family is assembled before
averaging. Cross terms between distinct labels vanish after averaging
(`viewTangent_cross_zero`), each diagonal term gives the leading stress times a squared mask,
and the masks sum to the partition factor. The partition factor is one above the fixed
threshold (`partitionFactor_eq_one`) and equals one minus a smooth compactly supported
`missingWeight` below it, so the averaged defect is a finite low-band term with all-order
bounds (`averagedDefect_meanClass`). The last sections prove closed support and separation on
the common chart and show that inactive labels vanish on whole slow fibers. The rpow identity
for the physical scale is closed by SymLean's `cas` tactic.

## Main definitions

* `tangentSum`, `tangentCovariance`: the primary tangent family and its covariance.
* `partitionFactor`: the sum of the squared masks over the labels of a band.
* `missingWeight`: the squared dyadic masks from `-1` to `N - 1`.
* `averagedDefect`: the mean tangent covariance minus the leading stress.

## Main results

* `partitionFactor_eq_one`: above the threshold the partition factor, a dyadic tail sum of
  squared masks, is one.
* `averagedDefect_meanClass`: the averaged defect is in every mean class.

## Implementation notes

The paper fixes a lower band `ℓ0`, decreases `qbig` below `2^{-ℓ0}` and uses the squared partition
identity on the whole active shell. We keep the fixed band threshold instead, so the missing low
bands appear in `averagedDefect`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.5: the covariance (7.26); the sum (7.30) over slow boxes, with `∑β ηβ² = 1` and no
  cross-label products.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.SelectedPrimaryCovariance

open Set Function Filter
open scoped ContDiff Topology BigOperators
open CorrectionInitialization.SelectedPrimary PartitionedCovariance PrimaryFieldAssembly

/-! ## Changing the common auxiliary cover does not change a diagonal average -/

/-- The average of a wave is unchanged by a finer common cover. -/
private theorem wave_common {m k : ℕ} (hk : k ≤ m) (a : ℝ) (f : Plane → ℝ)
    (j : ℤ) (phase : Plane → ℝ) (Y : Plane) (theta : ℝ) :
    wave a m f j phase ((CommonCoverSolve.coverPower k).symm Y) theta =
      wave a (m - k) f j (fun Z ↦ phase ((CommonCoverSolve.coverPower k).symm Z)) Y theta := by
  have covered_common {m k : ℕ} (hk : k ≤ m) (f : Plane → ℝ) (Y : Plane) :
      covered m f ((CommonCoverSolve.coverPower k).symm Y) = covered (m - k) f Y := by
    simp only [covered, ← cover_power_eq_iterate, ← CommonCoverSolve.coverPower_apply]
    congr 1
    calc
      _ = CommonCoverSolve.coverPower (m - k + k) ((CommonCoverSolve.coverPower k).symm Y) := by cas
      _ = _ := by rw [CopySolveCompatibility.coverPower_add, ContinuousLinearEquiv.apply_symm_apply]
  simp only [wave, covered_common hk]

/-- The diagonal pair average is independent of the common cover. -/
theorem pair_diagonal_common {D h : ℝ} {vr vt : Plane}
    {sys : SlotSystem D h vr vt} {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) {k : ℕ}
    (hk : k ≤ SlotColoring.nativeIndex h U.1)
    (outer epsilon : ℝ) (T : Vec2) (q : ℝ) (x : SlotColoring.Position) (j i : Fin 2) :
    doubleAverage (fun Y theta ↦
      slotVelocity P hdet outer epsilon T q x j ((CommonCoverSolve.coverPower k).symm Y) theta 0 *
      slotVelocity P hdet outer epsilon T q x j ((CommonCoverSolve.coverPower k).symm Y)
        theta i.succ) =
      (outer * amplitude epsilon (mask D U q x) P.matrix T j) ^ 2 * P.matrix i j := by
  simp only [slotVelocity_zero, slotVelocity_succ, PairData.radialWave,
    PairData.tangentWave, wave_common hk]
  simpa only [PairData.rawRadial, PairData.rawTangent, PairData.matrix, pairMatrix, mul_assoc] using
    (P.pulses j).wave_covariance vr vt (slotCenter h (signedLabel U j)) hdet
      (P.ci j) sys.radius (P.ci_pos j) sys.radius_pos
      (slotSet h sys.radius vr vt (signedLabel U j)) (sys.injective _)
      (P.rawRadial_support hdet j) (fun i ↦ P.rawTangent_support hdet j i)
      _ _ _ (P.modes j) (P.modes_ne j) i

/-! ## Zero masks remove the selected native fields -/

variable {B N0 : ℕ}

/-- A zero mask kills the raw velocity. -/
private theorem rawVelocity_zero_of_mask (j : Fin 2) (L : Label B N0) (p : Slow)
    (hm : spatialMask L p = 0) (Y : Plane) : rawVelocity j L (p, Y) = 0 := by
  simp only [rawVelocity, hm, zero_mul, amplitude, mul_zero, zero_smul]

/-- A zero mask kills the common amplitude. -/
private theorem commonAmplitude_zero_of_mask (j : Fin 2) (L : Label B N0) (p : Slow)
    (hm : spatialMask L p = 0) (Y : Plane) : commonAmplitude j L p Y = 0 := by
  simp only [commonAmplitude, cutVelocity, rawVelocity_zero_of_mask j L p hm, smul_zero,
    map_zero, tsum_zero]

/-- A zero mask kills the physical tangent mode. -/
theorem physicalTangentMode_zero_of_mask (j : Fin 2) (L : Label B N0) (p : Slow)
    (hm : spatialMask L p = 0) (Y : Plane) (theta : ℝ) :
    physicalTangentMode j L p Y theta = 0 := by
  have ht : tangentMode j L p Y theta = 0 := by
    funext i
    simp only [tangentMode, HarmonicCalculus.vectorMode, HarmonicCalculus.mode,
      commonAmplitude_zero_of_mask j L p hm, Pi.zero_apply, zero_mul, Complex.zero_re]
  rw [physicalTangentMode, ht, smul_zero]

/-- The physical tangent mode is the slot tangent mode. -/
theorem physicalTangentMode_eq_slot (j : Fin 2) (L : Label B N0) (p : Slow)
    (hp : p ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (Y : Plane) (theta : ℝ) :
    physicalTangentMode j L p Y theta = slotVelocity (sourcePair L p hp).pairData vectors_det
      (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h))
      (ChartScales.epsilon h (BaseChartJets.cellBand L))
      (fun i ↦ PrimaryTargetBounds.leadingTarget modulation p i)
      (similarityScale L p) (position L p) j Y theta := by
  rw [slotVelocity_outer_scale, physicalTangentMode, tangentMode_eq_source j L p hp,
    SourcePair.slotVelocity_eq]

/-! ## The same physical point in each fixed label's native coordinates -/

/-- Native slow point of label `L` at physical point `x` in band `n`. -/
noncomputable def nativePoint (n : ℕ) (x : Point) (L : Label B N0) : Slow :=
  nativeSlow L (toAbsolute n x)

/-- Time coordinate of the native point. -/
theorem nativePoint_time (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) (L : Label B N0) :
    0 < (nativePoint n x L).2.2 := by
  change 0 < ChartScales.Q n * x.2.1.1 / ChartScales.Q (BaseChartJets.cellBand L)
  exact div_pos (mul_pos (ChartScales.Q_pos n) hT) (ChartScales.Q_pos _)

/-- Radius of the native point. -/
theorem nativePoint_radius (n : ℕ) {x : Point} (hR : 0 < x.1) (L : Label B N0) :
    0 < (nativePoint n x L).1 := by
  change 0 < Real.sqrt (ChartScales.Q n) * x.1 /
    Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L))
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) hR)
    (Real.sqrt_pos.mpr (ChartScales.Q_pos _))

/-- Inner coordinate of the native point. -/
private theorem nativePoint_inner (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) (L : Label B N0) :
    (BaseChartJets.normalizedCoordinates h (nativePoint n x L)).2 =
      (BaseChartJets.normalizedCoordinates h (BaseContextAssembly.slowCoordinates x)).2 := by
  unfold nativePoint
  rw [nativeSlow_toAbsolute_eq_slowChange]
  exact SelectedSignedGeometry.normalized_inner_slowChange (F := outgoing)
    (ChartScales.Q_pos n) (ChartScales.Q_pos _) hT

/-- Profile radius of the native point. -/
theorem nativePoint_profileRadius (n : ℕ) {x : Point}
    (hT : 0 < x.2.1.1) (hR : 0 < x.1) (L : Label B N0) :
    PrimaryTargetBounds.profileRadius h (nativePoint n x L) =
      PrimaryTargetBounds.profileRadius h (BaseContextAssembly.slowCoordinates x) := by
  unfold nativePoint
  rw [nativeSlow_toAbsolute_eq_slowChange]
  exact SelectedSignedGeometry.profileRadius_slowChange (F := outgoing)
    (ChartScales.Q_pos n) (ChartScales.Q_pos _) hT hR

/-- Position of the native point. -/
theorem nativePoint_position (n : ℕ) (x : Point) (L : Label B N0) :
    position L (nativePoint n x L) = physicalPosition n x := by
  have hq := (ChartScales.Q_pos (BaseChartJets.cellBand L)).ne'
  have hs := (Real.sqrt_pos.mpr (ChartScales.Q_pos (BaseChartJets.cellBand L))).ne'
  have hd := (Real.rpow_pos_of_pos (ChartScales.Q_pos (BaseChartJets.cellBand L))
    (CoordinateAlgebra.D h)).ne'
  funext i
  fin_cases i <;>
    simp only [position, nativePoint, nativeSlow, toAbsolute, physicalPosition,
      mul_div_cancel₀ _ hq, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hd]

/-- Scale of the native point. -/
theorem nativePoint_scale (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) (L : Label B N0) :
    similarityScale L (nativePoint n x L) = physicalScale n x := by
  unfold similarityScale nativePoint
  rw [nativeSlow_toAbsolute_eq_slowChange,
    SelectedSignedGeometry.slowChange_eq_transition (ChartScales.Q_pos n) (ChartScales.Q_pos _)]
  change ChartScales.Q (BaseChartJets.cellBand L) *
    SimilarityHomogeneity.chartQ h
      (SimilarityHomogeneity.chartTransition h (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand L)) (BaseContextAssembly.slowCoordinates x)) = _
  rw [SimilarityHomogeneity.chartQ_transition outgoing.data.h_pos outgoing.data.h_lt_half
    (ChartScales.Q_pos n) (ChartScales.Q_pos _) hT]
  change _ = ChartScales.Q n *
    SimilarityHomogeneity.chartQ h (BaseContextAssembly.slowCoordinates x)
  field_simp [(ChartScales.Q_pos (BaseChartJets.cellBand L)).ne']

/-- Mask of the native point. -/
theorem nativePoint_mask (n : ℕ) {x : Point} (hT : 0 < x.2.1.1) (L : Label B N0) :
    spatialMask L (nativePoint n x L) = mask (CoordinateAlgebra.D h)
      (PrimaryGeometryAssembly.label nominal L) (physicalScale n x) (physicalPosition n x) := by
  unfold spatialMask
  rw [nativePoint_scale n hT, nativePoint_position]

/-- The physical scale is positive. -/
private theorem physicalScale_pos (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) :
    0 < physicalScale n x :=
  mul_pos (ChartScales.Q_pos n)
    (standardRegion.chartQ_pos
      ((BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mp hx).1)

/-- The weight at the native point is positive. -/
theorem nativePoint_weight_pos (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) (L : Label B N0) :
    0 < PrimaryTargetBounds.movingWeight nominal (nativePoint n x L) := by
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  have hR := BaseContextAssembly.nativeStrip_radius nominal standardRegion hx
  have hr := ((BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mp hx).2
  unfold PrimaryTargetBounds.movingWeight
  rw [nativePoint_profileRadius n hT hR]
  exact WeightedRadialPrimitive.zeta_pos _ _
    (WeightedRadialPrimitive.logPosition_mem (PrimaryTargetBounds.leftRadius_pos nominal) hr)

/-- The native point in reference coordinates. -/
theorem nativePoint_reference (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) (L : Label B N0)
    (hm : spatialMask L (nativePoint n x L) ≠ 0) :
    nativePoint n x L ∈ PositiveRepresentatives.positivePart
      (AlignedProfileSpectralCone.referenceSet nominal) := by
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  have hR := BaseContextAssembly.nativeStrip_radius nominal standardRegion hx
  have ha := (BaseContextAssembly.nativeStrip_active nominal standardRegion hx).1
  apply spatialMask_reference L (nativePoint_time n hT L) (nativePoint_radius n hR L).le
  · rw [nativePoint_inner n hT]
    exact ⟨ha.1.le, ha.2.le⟩
  · exact hm

/-- Labels whose physical label lies in the window of band `n`. -/
noncomputable def unsignedLabels (B N0 n : ℕ) : Finset (Label B N0) := by
  classical
  exact (CorrectionInitialization.CommonWindow.labels (CoordinateAlgebra.D h)
    (BaseContextAssembly.geometryBound nominal standardRegion) n).preimage
      (PrimaryGeometryAssembly.label nominal)
        (PrimaryGeometryAssembly.label_injective nominal).injOn

/-- Active signed labels are unsigned labels times both signs. -/
theorem activeLabels_product (B N0 n : ℕ) :
    activeLabels standardRegion B N0 n = (unsignedLabels B N0 n).product Finset.univ := rfl

/-- Membership in `unsignedLabels`. -/
private theorem mem_unsignedLabels (n : ℕ) (L : Label B N0) :
    L ∈ unsignedLabels B N0 n ↔ (L, (0 : Fin 2)) ∈ activeLabels standardRegion B N0 n := by
  classical
  simp [activeLabels, unsignedLabels]

/-- Labels in the window have cover index at most that of band `n`. -/
theorem active_cover_le (n : ℕ) {L : Label B N0} (hL : L ∈ unsignedLabels B N0 n) :
    CorrectionInitialization.CommonWindow.index h n ≤
      ChartScales.nativeIndex h (BaseChartJets.cellBand L) := by
  have hm := (mem_activeLabels standardRegion n L 0).mp ((mem_unsignedLabels n L).mp hL)
  obtain ⟨m, hm, hrest⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hrest
  have hband : m = BaseChartJets.cellBand L := congrArg Prod.fst he
  subst m
  exact CorrectionInitialization.CommonWindow.index_le hm

/-- Signed slot label of a signed primary label. -/
noncomputable def signedLabelOf (l : Label B N0 × Fin 2) : SlotColoring.Label :=
  signedLabel (PrimaryGeometryAssembly.label nominal l.1) l.2

/-- `signedLabelOf` is injective. -/
theorem signedLabelOf_injective : Function.Injective (signedLabelOf (B := B) (N0 := N0)) := by
  rintro ⟨L, j⟩ ⟨M, k⟩ he
  change signedLabel (PrimaryGeometryAssembly.label nominal L) j =
    signedLabel (PrimaryGeometryAssembly.label nominal M) k at he
  have hlabel : PrimaryGeometryAssembly.label nominal L = PrimaryGeometryAssembly.label nominal M :=
    Prod.ext (congrArg (fun z : SlotColoring.Label ↦ z.1) he)
      (congrArg (fun z : SlotColoring.Label ↦ z.2.1) he)
  have hLM := PrimaryGeometryAssembly.label_injective nominal hlabel
  subst M
  have hjk : j = k := signedLabel_injective (PrimaryGeometryAssembly.label nominal L) he
  subst k
  rfl

/-- Physical tangent mode of a signed label at `x`, viewed on the common cover. -/
noncomputable def viewTangent (n : ℕ) (x : Point) (l : Label B N0 × Fin 2)
    (Y : Plane) (theta : ℝ) : Fin 3 → ℝ :=
  physicalTangentMode l.2 l.1 (nativePoint n x l.1)
    ((CommonCoverSolve.coverPower (CorrectionInitialization.CommonWindow.index h n)).symm Y) theta

/-- Cross averages of distinct signed labels vanish. -/
theorem viewTangent_cross_zero (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain)
    {l m : Label B N0 × Fin 2} (hlm : l ≠ m) (Y : Plane) (theta : ℝ) (i : Fin 2) :
    viewTangent n x l Y theta 0 * viewTangent n x m Y theta i.succ = 0 := by
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  by_cases hl : spatialMask l.1 (nativePoint n x l.1) = 0
  · simp only [viewTangent, physicalTangentMode_zero_of_mask l.2 l.1 _ hl, Pi.zero_apply, zero_mul]
  by_cases hm : spatialMask m.1 (nativePoint n x m.1) = 0
  · simp only [viewTangent, physicalTangentMode_zero_of_mask m.2 m.1 _ hm, Pi.zero_apply, mul_zero]
  have hpl := spatialMask_carrier l.1 (nativePoint_time n hT l.1) hl
  have hpm := spatialMask_carrier m.1 (nativePoint_time n hT m.1) hm
  let P := (sourcePair l.1 (nativePoint n x l.1) hpl).pairData
  let Q := (sourcePair m.1 (nativePoint n x m.1) hpm).pairData
  have hq := physicalScale_pos n hx
  have he := slots.wave_cross_zero l.1.val.property.1 m.1.val.property.1
    (fun hsame ↦ hlm (signedLabelOf_injective hsame))
    (P.rawRadial_support vectors_det l.2) (Q.rawTangent_support vectors_det m.2 i)
    hq (physicalPosition n x)
    ((CommonCoverSolve.coverPower (CorrectionInitialization.CommonWindow.index h n)).symm Y) theta
    (ChartScales.Q (BaseChartJets.cellBand l.1) ^ (-CoordinateAlgebra.A h) *
      Real.sqrt (ChartScales.epsilon h (BaseChartJets.cellBand l.1)) *
        SmoothCovariance.amplitudes P.matrix
          (fun k ↦ PrimaryTargetBounds.leadingTarget modulation (nativePoint n x l.1) k) l.2)
    (ChartScales.Q (BaseChartJets.cellBand m.1) ^ (-CoordinateAlgebra.A h) *
      Real.sqrt (ChartScales.epsilon h (BaseChartJets.cellBand m.1)) *
        SmoothCovariance.amplitudes Q.matrix
          (fun k ↦ PrimaryTargetBounds.leadingTarget modulation (nativePoint n x m.1) k) m.2)
    (P.modes l.2) (Q.modes m.2) (P.phases l.2) (Q.phases m.2)
  simp only [viewTangent, physicalTangentMode_eq_slot l.2 l.1 _ hpl,
    physicalTangentMode_eq_slot m.2 m.1 _ hpm, slotVelocity_zero, slotVelocity_succ,
    PairData.radialWave, PairData.tangentWave, nativePoint_scale n hT, nativePoint_position]
  simp only [P, Q, amplitude, mul_assoc] at he ⊢
  exact he

/-- Diagonal averages of each signed label are continuous. -/
theorem viewTangent_diagonal_continuous (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain)
    (l : Label B N0 × Fin 2) (hl : l ∈ activeLabels standardRegion B N0 n) (i : Fin 2) :
    (∀ Y, Continuous (fun theta ↦ viewTangent n x l Y theta 0 *
      viewTangent n x l Y theta i.succ)) ∧
    Continuous (fun Y ↦ SmoothLoop.angularMean
      (fun theta ↦ viewTangent n x l Y theta 0 * viewTangent n x l Y theta i.succ)) := by
  have pair_diagonal_common_continuous {D h : ℝ} {vr vt : Plane}
      {sys : SlotSystem D h vr vt} {U : UnsignedLabel} (P : PairData sys U)
      (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) {k : ℕ}
      (hk : k ≤ SlotColoring.nativeIndex h U.1)
      (outer epsilon : ℝ) (T : Vec2) (q : ℝ) (x : SlotColoring.Position) (j i : Fin 2) :
      (∀ Y, Continuous (fun theta ↦
        slotVelocity P hdet outer epsilon T q x j ((CommonCoverSolve.coverPower k).symm Y) theta 0 *
        slotVelocity P hdet outer epsilon T q x j ((CommonCoverSolve.coverPower k).symm Y)
          theta i.succ)) ∧
      Continuous (fun Y ↦ SmoothLoop.angularMean (fun theta ↦
        slotVelocity P hdet outer epsilon T q x j ((CommonCoverSolve.coverPower k).symm Y) theta 0 *
        slotVelocity P hdet outer epsilon T q x j ((CommonCoverSolve.coverPower k).symm Y) theta
          i.succ)) := by
    simp only [slotVelocity_zero, slotVelocity_succ, PairData.radialWave,
      PairData.tangentWave, wave_common hk]
    refine ⟨fun _ ↦ (wave_continuous_theta _ _ _ _ _ _).mul
      (wave_continuous_theta _ _ _ _ _ _), ?_⟩
    exact angularMean_wave_product_continuous _ _
      (P.rawRadial_continuous hdet j) (P.rawRadial_compact hdet j)
      (P.rawTangent_continuous hdet j i) (P.rawTangent_compact hdet j i)
      (P.modes j) (P.modes_ne j) _
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  by_cases hm : spatialMask l.1 (nativePoint n x l.1) = 0
  · simp only [viewTangent, physicalTangentMode_zero_of_mask l.2 l.1 _ hm, Pi.zero_apply, zero_mul]
    exact ⟨fun _ ↦ continuous_const, continuous_const⟩
  have hp := spatialMask_carrier l.1 (nativePoint_time n hT l.1) hm
  let P := (sourcePair l.1 (nativePoint n x l.1) hp).pairData
  have hlabel : l.1 ∈ unsignedLabels B N0 n := by
    rw [activeLabels_product] at hl
    exact (Finset.mem_product.mp hl).1
  have hi := active_cover_le n hlabel
  simpa only [viewTangent, physicalTangentMode_eq_slot l.2 l.1 _ hp] using
    pair_diagonal_common_continuous P vectors_det hi
      (ChartScales.Q (BaseChartJets.cellBand l.1) ^ (-CoordinateAlgebra.A h))
      (ChartScales.epsilon h (BaseChartJets.cellBand l.1))
      (fun j ↦ PrimaryTargetBounds.leadingTarget modulation (nativePoint n x l.1) j)
      (similarityScale l.1 (nativePoint n x l.1)) (position l.1 (nativePoint n x l.1)) l.2 i

/-- Averaged covariance of the two signs of one label. -/
private theorem viewTangent_pair_covariance (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain)
    (L : Label B N0) (hL : L ∈ unsignedLabels B N0 n) (i : Fin 2) :
    (∑ j : Fin 2, doubleAverage (fun Y theta ↦
      viewTangent n x (L, j) Y theta 0 * viewTangent n x (L, j) Y theta i.succ)) =
      (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h)) ^ 2 *
        ChartScales.epsilon h (BaseChartJets.cellBand L) * spatialMask L (nativePoint n x L) ^ 2 *
          PrimaryTargetBounds.leadingTarget modulation (nativePoint n x L) i := by
  by_cases hm : spatialMask L (nativePoint n x L) = 0
  · simp only [viewTangent, physicalTangentMode_zero_of_mask _ L _ hm, Pi.zero_apply,
      zero_mul, doubleAverage, SmoothLoop.angularMean, TorusAverages.squareAverage,
      intervalIntegral.integral_zero, zero_div, Finset.sum_const_zero, hm,
        zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  have hp := spatialMask_carrier L (nativePoint_time n hT L) hm
  have hK := nativePoint_reference n hx L hm
  have hw := nativePoint_weight_pos n hx L
  have hi := active_cover_le n hL
  have he (j : Fin 2) : doubleAverage (fun Y theta ↦
      viewTangent n x (L, j) Y theta 0 * viewTangent n x (L, j) Y theta i.succ) =
      doubleAverage (fun Y theta ↦ physicalTangentMode j L (nativePoint n x L) Y theta 0 *
        physicalTangentMode j L (nativePoint n x L) Y theta i.succ) := by
    simp only [viewTangent, physicalTangentMode_eq_slot j L _ hp]
    rw [pair_diagonal_common (sourcePair L (nativePoint n x L) hp).pairData vectors_det hi]
    symm
    simpa only [slotVelocity_zero, slotVelocity_succ] using
      (sourcePair L (nativePoint n x L) hp).pairData.diagonal_covariance vectors_det
        (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h))
        (ChartScales.epsilon h (BaseChartJets.cellBand L))
        (fun k ↦ PrimaryTargetBounds.leadingTarget modulation (nativePoint n x L) k)
        (similarityScale L (nativePoint n x L)) (position L (nativePoint n x L)) j i
  simp_rw [he]
  exact physicalTangentMode_diagonal_covariance L (nativePoint n x L) hp hK hw i

/-- Sum of the viewed tangent modes over active labels. -/
private noncomputable def viewSum (B N0 n : ℕ) (x : Point) (Y : Plane) (theta : ℝ) : Fin 3 → ℝ :=
  fun i ↦ ∑ l ∈ activeLabels standardRegion B N0 n, viewTangent n x l Y theta i

/-- Leading stress at the physical scale of `x`. -/
private noncomputable def physicalLeading (n : ℕ) (x : Point) (i : Fin 2) : ℝ :=
  physicalScale n x ^ (-CoordinateAlgebra.A h - 1 / 2) *
    ProfileSpectralCone.stressVector modulation.profiles h
      (BaseChartJets.normalizedCoordinates h (BaseContextAssembly.slowCoordinates x)).2 i

/-- Sum of squared masks over the labels of band `n`. -/
noncomputable def partitionFactor (B N0 n : ℕ) (x : Point) : ℝ :=
  ∑ L ∈ unsignedLabels B N0 n, spatialMask L (nativePoint n x L) ^ 2

/-! ## Coverage by the fixed chosen labels -/

/-- Normalized physical position. -/
theorem physicalPosition_normalized (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) :
    physicalPosition n x 0 ^ 2 / (2 * physicalScale n x) =
      (BaseChartJets.normalizedCoordinates h (BaseContextAssembly.slowCoordinates x)).2.1 := by
  have hQ := (ChartScales.Q_pos n).ne'
  have hq : SimilarityCoordinates.coordinateQ (2 * h) x.2.1 ≠ 0 :=
    (show 0 < SimilarityCoordinates.coordinateQ (2 * h) x.2.1 from
      standardRegion.chartQ_pos ((BaseContextAssembly.nativeStrip_mem nominal standardRegion
        x).mp hx).1).ne'
  simp only [physicalPosition, physicalScale, Matrix.cons_val_zero, mul_pow,
    Real.sq_sqrt (ChartScales.Q_pos n).le, BaseChartJets.normalizedCoordinates_eq,
      SimilarityHomogeneity.chartX,
    SimilarityCoordinates.coordinateX, SimilarityHomogeneity.chartQ,
    BaseContextAssembly.slowCoordinates_apply]
  field_simp [hQ, hq]

/-- Label relative to the threshold. -/
private noncomputable def relativeLabel (B N0 : ℕ) (L : Label B N0) : UnsignedLabel :=
  ((PrimaryGeometryAssembly.label nominal L).1 - (choice B N0).prepared.N,
    (PrimaryGeometryAssembly.label nominal L).2)

/-- The partition factor is the dyadic tail sum. -/
private theorem partitionFactor_eq_tail (B N0 n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) :
    partitionFactor B N0 n x =
      ∑ᶠ U : UnsignedLabel, mask (CoordinateAlgebra.D h)
        (tailLabel (choice B N0).prepared.N U) (physicalScale n x) (physicalPosition n x) ^ 2 := by
  have relativeLabel_tail (B N0 : ℕ) (L : Label B N0) :
      tailLabel (choice B N0).prepared.N (relativeLabel B N0 L) =
        PrimaryGeometryAssembly.label nominal L :=
    Prod.ext (Nat.sub_add_cancel L.property) rfl
  have physicalScale_forward (n : ℕ) {x : Point}
      (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) :
      SimilarityCoordinates.forwardScalar (2 * h) (physicalPosition n x 1) (physicalScale n x) =
        physicalPosition n x 2 := by
    have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
    have hq := SimilarityCoordinates.coordinateQ_spec
      (by linarith [outgoing.data.h_pos] : 0 < 2 * h)
      (by linarith [outgoing.data.h_lt_half] : 2 * h < 1) hT
    have hs := SimilarityHomogeneity.forwardScalar_scale (ChartScales.Q_pos n) hq.1 (2 * h) x.2.1.2
    change SimilarityCoordinates.forwardScalar (2 * h)
      (ChartScales.Q n ^ CoordinateAlgebra.D h * x.2.1.2)
      (ChartScales.Q n * SimilarityCoordinates.coordinateQ (2 * h) x.2.1) =
        ChartScales.Q n * x.2.1.1
    simpa only [show (1 - 2 * h) / 2 = CoordinateAlgebra.D h by unfold CoordinateAlgebra.D; ring,
      hq.2] using hs
  have relativeLabel_injective (B N0 : ℕ) : Function.Injective (relativeLabel B N0) :=
    fun L M hLM ↦ PrimaryGeometryAssembly.label_injective nominal (by
      rw [← relativeLabel_tail B N0 L, ← relativeLabel_tail B N0 M, hLM])
  have chosen_threshold_four (B N0 : ℕ) : 4 ≤ (choice B N0).prepared.N :=
    ((choice B N0).prepared.large _ le_rfl).four_le
  classical
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  have hR := BaseContextAssembly.nativeStrip_radius nominal standardRegion hx
  have hq := physicalScale_pos n hx
  have hX := (BaseContextAssembly.nativeStrip_active nominal standardRegion hx).1
  have hfinite : (∑ᶠ U : UnsignedLabel, mask (CoordinateAlgebra.D h)
        (tailLabel (choice B N0).prepared.N U) (physicalScale n x) (physicalPosition n x) ^ 2) =
      ∑ U ∈ (unsignedLabels B N0 n).image (relativeLabel B N0), mask (CoordinateAlgebra.D h)
        (tailLabel (choice B N0).prepared.N U) (physicalScale n x) (physicalPosition n x) ^ 2 := by
    refine finsum_eq_sum_of_support_subset _ fun U hU ↦ ?_
    have hm : mask (CoordinateAlgebra.D h) (tailLabel (choice B N0).prepared.N U)
        (physicalScale n x) (physicalPosition n x) ≠ 0 := fun he ↦ hU (by simp [he])
    obtain ⟨L, hL⟩ := PrimaryGeometryAssembly.physicalMask_has_index nominal
      (tailLabel (choice B N0).prepared.N U)
      (show 1 ≤ (tailLabel (choice B N0).prepared.N U).1 by
        have hh := chosen_threshold_four B N0
        change 1 ≤ U.1 + (choice B N0).prepared.N
        omega)
      (Nat.le_add_left _ _) hq
      (show 0 ≤ physicalPosition n x 0 from
        (mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) hR).le)
      (show 0 < physicalPosition n x 2 from mul_pos (ChartScales.Q_pos n) hT)
      (physicalScale_forward n hx)
      (by rw [physicalPosition_normalized n hx]; exact ⟨hX.1.le, hX.2.le⟩) hm
    have hmL : mask (CoordinateAlgebra.D h) (PrimaryGeometryAssembly.label nominal L)
        (physicalScale n x) (physicalPosition n x) ≠ 0 := by simpa only [hL] using hm
    have hactive := activeLabels_cover n hx L (0 : Fin 2)
      (PhysicalWaveSum.physicalMask_support_subset _ _ hmL)
    exact Finset.mem_image.mpr ⟨L, (mem_unsignedLabels n L).mpr hactive,
      tailLabel_injective (choice B N0).prepared.N (by rw [relativeLabel_tail, hL])⟩
  rw [hfinite, Finset.sum_image (relativeLabel_injective B N0).injOn]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [relativeLabel_tail, ← nativePoint_mask n hT]

/-- Above the threshold the partition factor is one. -/
theorem partitionFactor_eq_one (B N0 n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain)
    (hq : physicalScale n x ≤ ChartScales.Q (choice B N0).prepared.N) :
    partitionFactor B N0 n x = 1 := by
  rw [partitionFactor_eq_tail B N0 n hx]
  exact physical_mask_tail_sum_sq _ _ (physicalScale_pos n hx) hq _

/-- `Q` is antitone. -/
theorem Q_antitone : Antitone ChartScales.Q := fun _ _ hmn ↦
  Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.cast_le.2 hmn))

/-- `Q (n + 1) = Q n / 2`. -/
private theorem Q_succ (n : ℕ) : ChartScales.Q (n + 1) = ChartScales.Q n / 2 := by
  simp [SlotColoring.dyadicQ, Real.rpow_add two_pos, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]

/-- Above the threshold the physical scale is in the tail range. -/
theorem physicalScale_tail (B N0 : ℕ) {n : ℕ} (hn : (choice B N0).prepared.N + 1 ≤ n)
    {x : Point} (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) :
    physicalScale n x ≤ ChartScales.Q (choice B N0).prepared.N := by
  have hq := standardRegion.q_mem x.2.1
    ((BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mp hx).1
  change SimilarityCoordinates.coordinateQ (2 * h) x.2.1 ∈ Icc (1 / 2 : ℝ) 2 at hq
  have hnQ := Q_antitone hn
  rw [Q_succ] at hnQ
  exact (mul_le_mul_of_nonneg_left hq.2 (ChartScales.Q_pos n).le).trans (by linarith)

/-! ## Covariance of the initialized tangent pieces -/

/-- Sum of the tangent velocities over active labels. -/
noncomputable def tangentSum (B N0 : ℕ) : CorrectionState.Oscillation Point :=
  fun n z i ↦ ∑ l ∈ activeLabels standardRegion B N0 n,
    (piece standardRegion l.2 l.1).tangentVelocity n z i

/-- Covariance of the tangent sum. -/
noncomputable def tangentCovariance (B N0 : ℕ) (i j : Fin 3) :
    CorrectionState.ScalarField Point :=
  CorrectionState.bilinearCovariance (tangentSum B N0) (tangentSum B N0) i j

/-- Component `i` of the leading virtual stress. -/
noncomputable def leadingStress (i : Fin 2) (n : ℕ) (x : Point) : ℝ :=
  if i = 0 then (BaseContextAssembly.leadingVirtualStress certificate modulation n x).1
  else (BaseContextAssembly.leadingVirtualStress certificate modulation n x).2

/-! ## The exact finite low-band defect -/

/-- Tail sum of squared dyadic masks from index `N`. -/
noncomputable def dyadicTail (N : ℕ) (q : ℝ) : ℝ :=
  ∑ᶠ n : ℕ, SquaredPartition.dyadicMask ((n + N : ℕ) : ℤ) q ^ 2

/-- Squared dyadic masks from `-1` to `N - 1`. -/
noncomputable def missingWeight (N : ℕ) (q : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) - 1), SquaredPartition.dyadicMask m q ^ 2

/-- For `0 < q ≤ 2`, `missingWeight` plus the tail is one. -/
private theorem missingWeight_add_tail (N : ℕ) {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) :
    missingWeight N q + dyadicTail N q = 1 := by
  have dyadicMask_zero_below_minus_one {q : ℝ} (hq : q ≤ 2) {m : ℤ} (hm : m < -1) :
      SquaredPartition.dyadicMask m q = 0 := by
    by_contra hn
    have hs : q ∈ support (SquaredPartition.dyadicMask m) := hn
    rw [SquaredPartition.dyadicMask_support] at hs
    have hmR : (2 : ℝ) ≤ -(m : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ -m by omega)
    have h4 : (4 : ℝ) ≤ SquaredPartition.integerQ m := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmR
    linarith [hs.1]
  let f : ℤ → ℝ := fun m ↦ SquaredPartition.dyadicMask m q ^ 2
  have hf : (support f).Finite :=
    (SquaredPartition.dyadicMask_locallyFinite.point_finite (⟨q, hq⟩ : Ioi (0 : ℝ))).subset
      fun m hm hz ↦ hm (by simp [f, hz])
  have hlo : (∑ᶠ m ∈ Iio (N : ℤ), f m) = missingWeight N q := by
    calc
      _ = ∑ᶠ m ∈ (Finset.Icc (-1 : ℤ) ((N : ℤ) - 1) : Set ℤ), f m := by
        apply finsum_mem_inter_support_eq'
        intro m hm
        have hm1 : -1 ≤ m := by
          by_contra hn
          exact hm (by simp [f, dyadicMask_zero_below_minus_one hq2 (lt_of_not_ge hn)])
        simp only [mem_Iio, Finset.mem_coe, Finset.mem_Icc]
        omega
      _ = _ := finsum_mem_coe_finset _ _
  have hrange : range (fun m : ℕ ↦ ((m + N : ℕ) : ℤ)) = Ici (N : ℤ) := by
    ext k
    simp only [mem_range, mem_Ici]
    exact ⟨by rintro ⟨m, rfl⟩; omega, fun hk ↦ ⟨(k - N).toNat, by omega⟩⟩
  have hhi : (∑ᶠ m ∈ Ici (N : ℤ), f m) = dyadicTail N q := by
    rw [← hrange, finsum_mem_range (show Injective (fun m : ℕ ↦ ((m + N : ℕ) : ℤ)) from
      fun a b hab ↦ by simpa using hab)]
    rfl
  have hs := finsum_mem_union' (f := f) (s := Iio (N : ℤ)) (t := Ici (N : ℤ))
    (Set.disjoint_left.mpr fun _ hi hj ↦ not_le_of_gt (mem_Iio.mp hi) (mem_Ici.mp hj))
    (hf.subset inter_subset_right) (hf.subset inter_subset_right)
  rw [Iio_union_Ici, finsum_mem_univ, hlo, hhi] at hs
  exact hs.symm.trans (SquaredPartition.dyadicMask_sum_sq hq)

/-- Mean tangent covariance minus the leading stress. -/
noncomputable def averagedDefect (B N0 : ℕ) (i : Fin 2) : CorrectionState.ScalarField Point :=
  StateMomentBalances.meanBar (tangentCovariance B N0 0 i.succ) - leadingStress i

/-! ## All-order bounds for the retained finite prefix -/

open WeightedClasses

/-- The physical scale is in the unweighted mean class. -/
private theorem physicalScale_unweighted :
    UnweightedClass (BaseContextAssembly.nativeStrip nominal standardRegion) 0 physicalScale := by
  have hq := (BaseStressClasses.coordinates_unweighted nominal standardRegion).map
    (ContinuousLinearMap.fst ℝ ℝ SlowBorelBase.Inner)
  have hband : BandBound (BaseContextAssembly.nativeStrip nominal standardRegion) 0
      ChartScales.Q := by
    refine ⟨1, zero_le_one, 0, fun n ↦ ?_⟩
    simpa only [Real.norm_of_nonneg (ChartScales.Q_pos n).le, Real.rpow_zero, one_mul,
      pow_zero, mul_one] using ChartScales.Q_le_one n
  have hc := hq.band_smul hband
  simp only [zero_add, smul_eq_mul, BaseStressClasses.coordinates,
    BaseChartJets.normalizedCoordinates_eq, SimilarityHomogeneity.chartQ,
    BaseContextAssembly.slowCoordinates_apply] at hc ⊢
  exact hc

/-- The averaged defect is in every mean class: it equals `-missingWeight N q * leadingStress`,
which is in the mean class of order one, and it vanishes above the threshold `N`. -/
theorem averagedDefect_meanClass (B N0 : ℕ) (i : Fin 2) (beta : ℝ) :
    MeanClass (BaseContextAssembly.nativeStrip nominal standardRegion) beta
      (averagedDefect B N0 i) := by
  have chart_physical_leading (n : ℕ) {x : Point}
      (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) (i : Fin 2) :
      (ChartScales.Q n ^ CoordinateAlgebra.A h) ^ 2 * physicalLeading n x i =
        leadingStress i n x := by
    have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
    have hR := BaseContextAssembly.nativeStrip_radius nominal standardRegion hx
    have hq := standardRegion.chartQ_pos
      ((BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mp hx).1
    change 0 < SimilarityCoordinates.coordinateQ (2 * h) x.2.1 at hq
    have hs : (ChartScales.Q n ^ CoordinateAlgebra.A h) ^ 2 *
        physicalScale n x ^ (-CoordinateAlgebra.A h - 1 / 2) =
        ChartScales.epsilon h n *
          SimilarityCoordinates.coordinateQ (2 * h) x.2.1 ^ (-CoordinateAlgebra.A h - 1 / 2) := by
      unfold physicalScale ChartScales.epsilon CoordinateAlgebra.A
      have := ChartScales.Q_pos n
      cas
    unfold physicalLeading leadingStress
    rw [← mul_assoc, hs, BaseContextAssembly.leadingVirtualStress_eq certificate modulation n hT hR]
    fin_cases i <;>
      simp [AnnularSlowBase.leadingStress, LeadingStressWeights.stress,
        ProfileSpectralCone.stressVector,
        BaseChartJets.normalizedCoordinates_eq, SimilarityHomogeneity.chartQ,
        BaseContextAssembly.slowCoordinates_apply]
  have tangentSum_eq_viewSum (B N0 n : ℕ) {x : Point}
      (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain)
      (Y : Plane) (theta : ℝ) (i : Fin 3) :
      tangentSum B N0 n ((x.1, (x.2.1, Y)), theta) i =
        ChartScales.Q n ^ CoordinateAlgebra.A h * viewSum B N0 n x Y theta i := by
    unfold tangentSum viewSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hr := ((BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mp hx).2
    have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
    have hR := BaseContextAssembly.nativeStrip_radius nominal standardRegion hx
    have hrad : PrimaryTargetBounds.profileRadius h (nativePoint n x l.1) ∈
        Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal) := by
      rwa [nativePoint_profileRadius n hT hR]
    rw [piece_tangent_representation,
      absoluteTangent_eq l.2 l.1 (toAbsolute n (x.1, (x.2.1, Y)), theta) hrad]
    rfl
  have viewSum_covariance_factor (B N0 n : ℕ) {x : Point}
      (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) (i : Fin 2) :
      doubleAverage (fun Y theta ↦ viewSum B N0 n x Y theta 0 * viewSum B N0 n x Y theta i.succ) =
        partitionFactor B N0 n x * physicalLeading n x i := by
    have hprod : (fun Y theta ↦ viewSum B N0 n x Y theta 0 * viewSum B N0 n x Y theta i.succ) =
        fun Y theta ↦ ∑ l ∈ activeLabels standardRegion B N0 n,
          viewTangent n x l Y theta 0 * viewTangent n x l Y theta i.succ := by
      funext Y theta
      exact sum_product_diagonal _ _ _
        (fun _ _ _ _ hne ↦ viewTangent_cross_zero n hx hne Y theta i)
    rw [hprod, doubleAverage_sum _ _
      (fun l hl ↦ (viewTangent_diagonal_continuous n hx l hl i).1)
      (fun l hl ↦ (viewTangent_diagonal_continuous n hx l hl i).2),
      activeLabels_product, Finset.product_eq_sprod, Finset.sum_product, partitionFactor,
      Finset.sum_mul]
    have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [viewTangent_pair_covariance n hx L hL i]
    have hs := physical_covariance_factor L (nativePoint n x L) (nativePoint_time n hT L) i
    rw [nativePoint_scale n hT, nativePoint_inner n hT] at hs
    change _ = spatialMask L (nativePoint n x L) ^ 2 * _
    rw [physicalLeading]
    linear_combination spatialMask L (nativePoint n x L) ^ 2 * hs
  have missingWeight_compact (N : ℕ) : HasCompactSupport (missingWeight N) := by
    convert HasCompactSupport.finset_sum (s := Finset.Icc (-1 : ℤ) ((N : ℤ) - 1))
      fun m _ ↦ (SquaredPartition.dyadicMask_compactSupport m).comp_left
        (g := fun z : ℝ ↦ z ^ 2) (by norm_num) using 1
    ext q
    simp [missingWeight]
  have missingWeight_smooth (N : ℕ) : ContDiff ℝ ∞ (missingWeight N) :=
    ContDiff.sum (fun m _ ↦ (SquaredPartition.dyadicMask_smooth m).pow 2)
  have mask_tail_eq_dyadicTail (D : ℝ) (N : ℕ) {q : ℝ} (hq : 0 < q)
      (x : SlotColoring.Position) :
      (∑ᶠ U : UnsignedLabel, mask D (tailLabel N U) q x ^ 2) = dyadicTail N q := by
    have hf : (support (fun U : UnsignedLabel ↦ mask D (tailLabel N U) q x ^ 2)).Finite :=
      (finite_active_masks D N hq x).subset fun U hU hz ↦ hU (by simp [hz])
    rw [finsum_curry _ hf]
    have hrow (n : ℕ) : (∑ᶠ k : SlotColoring.Grid, mask D (tailLabel N (n, k)) q x ^ 2) =
        SquaredPartition.dyadicMask ((n + N : ℕ) : ℤ) q ^ 2 := by
      simp only [mask, physicalMask, signedLabel, tailLabel, mul_pow]
      rw [← mul_finsum _ _, SquaredPartition.physicalSlowMask_sum_sq, mul_one]
    simp_rw [hrow]
    rfl
  have mean_tangentCovariance_factor (B N0 n : ℕ) {x : Point}
      (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) (i : Fin 2) :
      StateMomentBalances.meanBar (tangentCovariance B N0 0 i.succ) n x =
        partitionFactor B N0 n x * leadingStress i n x := by
    change doubleAverage (fun Y theta ↦ tangentSum B N0 n ((x.1, (x.2.1, Y)), theta) 0 *
      tangentSum B N0 n ((x.1, (x.2.1, Y)), theta) i.succ) = _
    simp_rw [tangentSum_eq_viewSum B N0 n hx]
    have hprod : (fun Y theta ↦
        (ChartScales.Q n ^ CoordinateAlgebra.A h * viewSum B N0 n x Y theta 0) *
        (ChartScales.Q n ^ CoordinateAlgebra.A h * viewSum B N0 n x Y theta i.succ)) =
        fun Y theta ↦ (ChartScales.Q n ^ CoordinateAlgebra.A h) ^ 2 *
          (viewSum B N0 n x Y theta 0 * viewSum B N0 n x Y theta i.succ) := by grind
    rw [hprod, doubleAverage_const_mul, viewSum_covariance_factor B N0 n hx i,
      mul_left_comm, chart_physical_leading n hx i]
  have physicalScale_le_two (n : ℕ) {x : Point}
      (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) :
      physicalScale n x ≤ 2 := by
    have hq := standardRegion.q_mem x.2.1
      ((BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mp hx).1
    change SimilarityCoordinates.coordinateQ (2 * h) x.2.1 ∈ Icc (1 / 2 : ℝ) 2 at hq
    exact (mul_le_mul_of_nonneg_left hq.2 (ChartScales.Q_pos n).le).trans
      (by nlinarith [ChartScales.Q_le_one n])
  have missingWeight_unweighted (N : ℕ) :
      UnweightedClass (BaseContextAssembly.nativeStrip nominal standardRegion) 0
        (fun n x ↦ missingWeight N (physicalScale n x)) := by
    apply BaseStressClasses.class_comp_of_outer_jets (U := Set.univ) isOpen_univ
      (fun _ ↦ (missingWeight_smooth N).contDiffOn) physicalScale_unweighted
      (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ zero_le_one)
    intro j
    obtain ⟨C, hC, hb⟩ := SquaredPartition.exists_uniform_jet_bound
      (missingWeight_smooth N) (missingWeight_compact N) j
    refine ⟨C, hC.le, 0, fun n x _ ↦ ?_⟩
    simpa only [majorant, Real.rpow_zero, pow_zero, mul_one] using hb (physicalScale n x)
  have partitionFactor_eq_one_sub_missing (B N0 n : ℕ) {x : Point}
      (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) :
      partitionFactor B N0 n x = 1 -
        missingWeight (choice B N0).prepared.N (physicalScale n x) := by
    rw [partitionFactor_eq_tail B N0 n hx,
      mask_tail_eq_dyadicTail _ _ (physicalScale_pos n hx)]
    linarith [missingWeight_add_tail (choice B N0).prepared.N (physicalScale_pos n hx)
      (physicalScale_le_two n hx)]
  have hc := BaseStressClasses.leadingVirtualStress_meanClass certificate modulation
    profile.fullTrueCone standardRegion
  have hlead : MeanClass (BaseContextAssembly.nativeStrip nominal standardRegion) 1
      (leadingStress i) := by
    fin_cases i
    exacts [hc.map (ContinuousLinearMap.fst ℝ ℝ ℝ), hc.map (ContinuousLinearMap.snd ℝ ℝ ℝ)]
  have hm : MeanClass (BaseContextAssembly.nativeStrip nominal standardRegion) 1
      (fun n x ↦ -missingWeight (choice B N0).prepared.N (physicalScale n x) *
        leadingStress i n x) := by
    simpa only [MeanClass, UnweightedClass, one_mul, zero_add] using
      (CurlClassBounds.class_neg (missingWeight_unweighted (choice B N0).prepared.N)).mul hlead
  refine FiniteHeadClass.all_exponents (MemClass.congr hm fun n x hx ↦ ?_)
    ((choice B N0).prepared.N + 1) (fun n hn x hx ↦ ?_) _
  · simp only [averagedDefect, Pi.sub_apply]
    rw [mean_tangentCovariance_factor B N0 n hx i, partitionFactor_eq_one_sub_missing B N0 n hx]
    ring
  · simp only [averagedDefect, Pi.sub_apply, mean_tangentCovariance_factor B N0 n hx i,
      partitionFactor_eq_one B N0 n hx (physicalScale_tail B N0 hn hx), one_mul, sub_self]

/-! ## Direct interfaces for the initial mean balance -/

/-- The measured tangent covariance matches the same full virtual stress
up to its order-two Borel remainder and the explicitly retained
finite primary prefix.  This supplies both initial averaged radial fluxes. -/
theorem tangent_virtual_bar_meanClass (B N0 : ℕ) :
    MeanClass (BaseContextAssembly.nativeStrip nominal standardRegion) 2
      (StateMomentBalances.meanBar (tangentCovariance B N0 0 1) -
        StateMomentBalances.meanBar (commonContext B).virtualTheta) ∧
    MeanClass (BaseContextAssembly.nativeStrip nominal standardRegion) 2
      (StateMomentBalances.meanBar (tangentCovariance B N0 0 2) -
        StateMomentBalances.meanBar (commonContext B).virtualAxial) := by
  have meanBar_of_fiber_constant (f : CorrectionState.ScalarField Point)
      (hf : ∀ n x Y, f n (x.1, (x.2.1, Y)) = f n x) : StateMomentBalances.meanBar f = f := by
    funext n x
    change (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f n (x.1, (x.2.1, (z, y)))) = f n x
    simp only [hf, intervalIntegral.integral_const, sub_zero, one_smul]
  have hhigh := CommonBaseContext.context_higher_stress_classes certificate modulation upper B
    standardRegion (CorrectionInitialization.CommonWindow.index h)
  constructor
  · apply MemClass.congr (CurlClassBounds.class_sub
      (averagedDefect_meanClass B N0 0 2) hhigh.1)
    intro n x _
    rw [meanBar_of_fiber_constant (commonContext B).virtualTheta fun _ _ _ ↦ rfl]
    change (StateMomentBalances.meanBar (tangentCovariance B N0 0 1) n x -
      (BaseContextAssembly.leadingVirtualStress certificate modulation n x).1) -
      ((commonContext B).virtualTheta n x -
        (BaseContextAssembly.leadingVirtualStress certificate modulation n x).1) =
      StateMomentBalances.meanBar (tangentCovariance B N0 0 1) n x -
        (commonContext B).virtualTheta n x
    ring
  · apply MemClass.congr (CurlClassBounds.class_sub
      (averagedDefect_meanClass B N0 1 2) hhigh.2)
    intro n x _
    rw [meanBar_of_fiber_constant (commonContext B).virtualAxial fun _ _ _ ↦ rfl]
    change (StateMomentBalances.meanBar (tangentCovariance B N0 0 2) n x -
      (BaseContextAssembly.leadingVirtualStress certificate modulation n x).2) -
      ((commonContext B).virtualAxial n x -
        (BaseContextAssembly.leadingVirtualStress certificate modulation n x).2) =
      StateMomentBalances.meanBar (tangentCovariance B N0 0 2) n x -
        (commonContext B).virtualAxial n x
    ring

/-! ## Closed support and separation on the common chart

The support statements use the cut amplitude.  Compactness of the
padded native rectangle gives closed lifted support on the torus, so passing
from nonzero values to topological support requires no false zero-germ
claim at an edge.  The common-chart disjointness statements retain the
intersection with the open domain.
-/

/-- Auxiliary plane coordinate in absolute units. -/
noncomputable def absoluteAuxiliary (n : ℕ) (x : Point) : Plane :=
  (CommonCoverSolve.coverPower (CorrectionInitialization.CommonWindow.index h n)).symm x.2.2

/-- Window point of `x`: log scale and physical position. -/
noncomputable def physicalWindow (n : ℕ) (x : Point) : LabelSumBounds.WindowPoint :=
  (SquaredPartition.logCoordinate (physicalScale n x), physicalPosition n x)

/-- The physical position is continuous. -/
theorem physicalPosition_continuous (n : ℕ) : Continuous (physicalPosition n) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x : Point ↦ Real.sqrt (ChartScales.Q n) * x.1)
    fun_prop
  · change Continuous (fun x : Point ↦ ChartScales.Q n ^ CoordinateAlgebra.D h * x.2.1.2)
    fun_prop
  · change Continuous (fun x : Point ↦ ChartScales.Q n * x.2.1.1)
    fun_prop

/-- The physical scale is continuous at positive points. -/
private theorem physicalScale_continuousAt (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) :
    ContinuousAt (physicalScale n) x :=
  ((physicalScale_unweighted.smooth n).contDiffAt
    ((BaseContextAssembly.nativeStrip nominal standardRegion).isOpen_domain.mem_nhds
      hx)).continuousAt

/-- The physical window is continuous on positive points. -/
theorem physicalWindow_continuousOn (n : ℕ) :
    ContinuousOn (physicalWindow n)
      (BaseContextAssembly.nativeStrip nominal standardRegion).domain :=
  fun _ hx ↦ (((((physicalScale_continuousAt n hx).log (physicalScale_pos n hx).ne').neg).div_const
    (Real.log 2)).prodMk (physicalPosition_continuous n).continuousAt).continuousWithinAt

/-- Chart amplitude with cutoff. -/
noncomputable def cutAmplitude (j : Fin 2) (L : Label B N0) (n : ℕ) :
    FullPoint → HarmonicCalculus.ComplexVector :=
  ((chartCoefficients j L).withCutoff (chartCutoff j L)).amplitude n

/-- The cut amplitude is the common amplitude. -/
theorem cutAmplitude_eq_common (j : Fin 2) (L : Label B N0) (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) (theta : ℝ) :
    cutAmplitude j L n (x, theta) =
      (ChartScales.Q n ^ CoordinateAlgebra.A h *
        ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h)) •
      commonAmplitude j L (nativePoint n x L) (absoluteAuxiliary n x) := by
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  have hR := BaseContextAssembly.nativeStrip_radius nominal standardRegion hx
  have hr := ((BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mp hx).2
  have hrad : PrimaryTargetBounds.profileRadius h (nativePoint n x L) ∈
      Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal) := by
    rwa [nativePoint_profileRadius n hT hR]
  change periodicGaussian j L (absoluteAuxiliary n x) •
      (ChartScales.Q n ^ CoordinateAlgebra.A h •
        (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h) •
          uncutAmplitude j L (nativePoint n x L) (absoluteAuxiliary n x))) = _
  calc
    _ = (ChartScales.Q n ^ CoordinateAlgebra.A h *
        ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h)) •
        (periodicGaussian j L (absoluteAuxiliary n x) •
          uncutAmplitude j L (nativePoint n x L) (absoluteAuxiliary n x)) := by
      simp only [smul_smul]
      congr 1
      ring
    _ = _ := by rw [periodic_cutoff_amplitude j L _ hrad]

/-- Support of the cut amplitude. -/
private theorem cutAmplitude_support (j : Fin 2) (L : Label B N0) (n : ℕ) {x : Point}
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) (theta : ℝ)
    (hn : cutAmplitude j L n (x, theta) ≠ 0) :
    (physicalScale n x, physicalPosition n x) ∈
        PhysicalWaveSum.labelRegion (CoordinateAlgebra.D h) (signedLabelOf (L, j)) ∧
      absoluteAuxiliary n x ∈ SlotGeometry.liftedSupport
        (SlotColoring.nativeIndex h (signedLabelOf (L, j)).1)
        (slotSet h slots.radius radialVector temporalVector (signedLabelOf (L, j))) := by
  have slotAmplitude_supported {D h : ℝ} {vr vt : Plane}
      {sys : SlotSystem D h vr vt} {U : UnsignedLabel} (P : PairData sys U)
      (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (outer epsilon : ℝ)
      (T : Vec2) (q : ℝ) (x : SlotColoring.Position) (j : Fin 2) {Y : Plane}
      (hY : slotAmplitude P hdet outer epsilon T q x j Y ≠ 0) :
      Y ∈ SlotGeometry.liftedSupport (SlotColoring.nativeIndex h U.1)
        (slotSet h sys.radius vr vt (signedLabel U j)) := by
    by_contra hout
    refine hY (funext fun i ↦ ?_)
    have hz : coveredVector P hdet j Y i = 0 := by
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · rw [coveredVector_zero]
        exact not_not.mp fun hn ↦ hout (covered_support (P.rawRadial_support hdet j) _ hn)
      · rw [coveredVector_succ]
        exact not_not.mp fun hn ↦ hout (covered_support (P.rawTangent_support hdet j k) _ hn)
    simp only [slotAmplitude, hz, mul_zero, Complex.ofReal_zero, Pi.zero_apply]
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  have hc : commonAmplitude j L (nativePoint n x L) (absoluteAuxiliary n x) ≠ 0 :=
    fun hz ↦ hn (by rw [cutAmplitude_eq_common j L n hx, hz, smul_zero])
  have hm : spatialMask L (nativePoint n x L) ≠ 0 :=
    fun hz ↦ hc (commonAmplitude_zero_of_mask j L _ hz _)
  have hp := spatialMask_carrier L (nativePoint_time n hT L) hm
  constructor
  · apply PhysicalWaveSum.physicalMask_support_subset
    change mask (CoordinateAlgebra.D h) (PrimaryGeometryAssembly.label nominal L)
      (physicalScale n x) (physicalPosition n x) ≠ 0
    rwa [← nativePoint_mask n hT L]
  · rw [commonAmplitude_eq_source j L _ hp, SourcePair.slotAmplitude_eq] at hc
    exact slotAmplitude_supported _ vectors_det _ _ _ _ _ j hc

/-- Support of a primary piece. -/
theorem piece_support (l : Label B N0 × Fin 2) (n : ℕ) (x : Point)
    (hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain) (theta : ℝ)
    (ht : (x, theta) ∈ tsupport (((piece standardRegion l.2 l.1).coefficients.withCutoff
      (piece standardRegion l.2 l.1).cutoff).amplitude n)) :
    physicalWindow n x ∈ LabelSumBounds.closedWindow (CoordinateAlgebra.D h) (signedLabelOf l) ∧
      absoluteAuxiliary n x ∈ SlotGeometry.liftedSupport
        (SlotColoring.nativeIndex h (signedLabelOf l).1)
        (slotSet h slots.radius radialVector temporalVector (signedLabelOf l)) := by
  have quotientPoint_eq_of_torusEq {x y : Plane} (hxy : SlotGeometry.TorusEq x y) :
      TorusAverages.quotientPoint x = TorusAverages.quotientPoint y := by
    rcases hxy with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine Prod.ext (sub_eq_zero.mp ?_) (sub_eq_zero.mp ?_)
    · exact (AddCircle.coe_sub (p := (1 : ℝ)) x.1 y.1).symm.trans
        ((AddCircle.coe_eq_zero_iff 1).mpr ⟨a, by simp only [zsmul_eq_mul, mul_one]; exact ha⟩)
    · exact (AddCircle.coe_sub (p := (1 : ℝ)) x.2 y.2).symm.trans
        ((AddCircle.coe_eq_zero_iff 1).mpr ⟨b, by simp only [zsmul_eq_mul, mul_one]; exact hb⟩)
  have liftedSupport_isClosed (n : ℕ) {S : Set Plane} (hS : IsCompact S) :
      IsClosed (SlotGeometry.liftedSupport n S) := by
    have quotientPoint_continuous : Continuous TorusAverages.quotientPoint :=
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)
    have he : SlotGeometry.liftedSupport n S =
        (fun Y ↦ TorusAverages.quotientPoint ((SlotGeometry.cover ^ n) Y)) ⁻¹'
          (TorusAverages.quotientPoint '' S) := by
      ext Y
      exact ⟨fun ⟨x, hx, hYx⟩ ↦ ⟨x, hx, (quotientPoint_eq_of_torusEq hYx).symm⟩,
        fun ⟨x, hx, hYx⟩ ↦ ⟨x, hx, quotient_eq_torusEq hYx.symm⟩⟩
    rw [he]
    exact (hS.image quotientPoint_continuous).isClosed.preimage
      (quotientPoint_continuous.comp (SlotGeometry.cover ^ n).continuous)
  have orientedRectangle_isCompact (c a b : Plane) (r : ℝ) :
      IsCompact (SlotGeometry.orientedRectangle c a b r) := by
    have he : SlotGeometry.orientedRectangle c a b r =
        (fun z : Plane ↦ c + z.1 • a + z.2 • b) '' (Icc (-r) r ×ˢ Icc (-r) r) := by
      ext x
      exact ⟨fun ⟨u, v, hu, hv, hx⟩ ↦ ⟨(u, v), ⟨abs_le.mp hu, abs_le.mp hv⟩, hx.symm⟩,
        fun ⟨⟨u, v⟩, ⟨hu, hv⟩, hx⟩ ↦ ⟨u, v, abs_le.mpr hu, abs_le.mpr hv, hx.symm⟩⟩
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).image
      ((continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const))
  have absoluteAuxiliary_continuous (n : ℕ) : Continuous (absoluteAuxiliary n) :=
    (CommonCoverSolve.coverPower
      (CorrectionInitialization.CommonWindow.index h n)).symm.continuous.comp
      (continuous_snd.comp continuous_snd)
  change (x, theta) ∈ tsupport (cutAmplitude l.2 l.1 n) at ht
  let U : Set FullPoint := Prod.fst ⁻¹'
    (BaseContextAssembly.nativeStrip nominal standardRegion).domain
  have hU : IsOpen U :=
    (BaseContextAssembly.nativeStrip nominal standardRegion).isOpen_domain.preimage continuous_fst
  have hxU : (x, theta) ∈ U := hx
  have hp : (physicalScale n x, physicalPosition n x) ∈
      PhysicalWaveSum.labelRegion (CoordinateAlgebra.D h) (signedLabelOf l) :=
    PhysicalWaveSum.closed_property_on_tsupport hU hxU
      (((physicalScale_continuousAt n hx).prodMk (physicalPosition_continuous n).continuousAt).comp
        continuous_fst.continuousAt)
      (PhysicalWaveSum.labelRegion_closed _ _)
      (fun y hy hn ↦ (cutAmplitude_support l.2 l.1 n hy y.2 hn).1) ht
  exact ⟨LabelSumBounds.labelRegion_subset_closedWindow l.1.val.property.1 hp
    (physicalScale_pos n hx), PhysicalWaveSum.closed_property_on_tsupport hU hxU
      ((absoluteAuxiliary_continuous n).comp continuous_fst).continuousAt
      (liftedSupport_isClosed _ (orientedRectangle_isCompact _ _ _ _))
      (fun y hy hn ↦ (cutAmplitude_support l.2 l.1 n hy y.2 hn).2) ht⟩

/-! ## Inactive physical labels vanish on entire slow fibers

The radial coordinate is unrestricted here.  A nonzero attached
coefficient forces radial interior support and a nonzero mask,
which imply membership in the fixed active-label set.  On an inactive
label the entire raw coefficient is therefore zero in an open slow
neighborhood; this also removes its curl and Gaussian term.
-/

/-- Where the attached velocity vanishes, so does the attached pressure. -/
theorem attachedRawPressure_zero_of_attachedVelocity_zero (j : Fin 2) (L : Label B N0)
    (x : SelectedSignedGeometry.Native) (hv : attachedRawVelocity j L x = 0) :
    attachedRawPressure j L x = 0 := by
  by_cases hr : PrimaryTargetBounds.profileRadius h x.1 ∈
      Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)
  · rw [attachedRawVelocity, WaveEdgeExtension.nativeExtension_inside _ _ hr] at hv
    rw [attachedRawPressure, WaveEdgeExtension.nativeExtension_inside _ _ hr]
    rcases smul_eq_zero.mp hv with hc | ha
    · simp only [outerRawPressure, hc, zero_smul]
    · simp only [outerRawPressure, rawPressure_zero_of_velocity_zero j L x ha, smul_zero]
  · exact WaveEdgeExtension.nativeExtension_outside _ _ hr

/-- Inactive labels have zero native coefficients. -/
private theorem nativeCoefficients_inactive (l : Label B N0 × Fin 2) (n : ℕ) {x : Point}
    (hs : x.2.1 ∈ standardRegion.carrier) (theta : ℝ)
    (hl : l ∉ activeLabels standardRegion B N0 n) :
    (chartCoefficients l.2 l.1).amplitude n (x, theta) = 0 ∧
      (chartCoefficients l.2 l.1).pressure n (x, theta) = 0 := by
  have active_of_native_nonzero (j : Fin 2) (L : Label B N0) (n : ℕ) {x : Point}
      (hs : x.2.1 ∈ standardRegion.carrier)
      (hr : PrimaryTargetBounds.profileRadius h (nativePoint n x L) ∈
        Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal))
      (hm : spatialMask L (nativePoint n x L) ≠ 0) :
      (L, j) ∈ activeLabels standardRegion B N0 n := by
    have hT : 0 < x.2.1.1 := standardRegion.time_pos _ hs
    have hR : 0 < x.1 := by
      by_contra hn
      have hnR : (nativePoint n x L).1 ≤ 0 := by
        change Real.sqrt (ChartScales.Q n) * x.1 /
          Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)) ≤ 0
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (le_of_not_gt hn))
            (Real.sqrt_nonneg _)
      have hp : PrimaryTargetBounds.profileRadius h (nativePoint n x L) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnR (Real.sqrt_nonneg _)
      exact (not_lt_of_ge hp) ((PrimaryTargetBounds.leftRadius_pos nominal).trans hr.1)
    have hx : x ∈ (BaseContextAssembly.nativeStrip nominal standardRegion).domain :=
      (BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mpr
        ⟨hs, by rwa [nativePoint_profileRadius n hT hR] at hr⟩
    apply activeLabels_cover n hx L j
    apply PhysicalWaveSum.physicalMask_support_subset
    change mask (CoordinateAlgebra.D h) (PrimaryGeometryAssembly.label nominal L)
      (physicalScale n x) (physicalPosition n x) ≠ 0
    rwa [← nativePoint_mask n hT L]
  have attachedRawVelocity_zero_inactive (l : Label B N0 × Fin 2) (n : ℕ) {x : Point}
      (hs : x.2.1 ∈ standardRegion.carrier) (hl : l ∉ activeLabels standardRegion B N0 n)
      (Y : Plane) : attachedRawVelocity l.2 l.1 (nativePoint n x l.1, Y) = 0 := by
    by_contra hn
    have hr : PrimaryTargetBounds.profileRadius h (nativePoint n x l.1) ∈
        Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal) :=
      not_not.mp fun hout ↦ hn (WaveEdgeExtension.nativeExtension_outside _ _ hout)
    have ho : outerRawVelocity l.2 l.1 (nativePoint n x l.1, Y) ≠ 0 := by
      simpa only [attachedRawVelocity, WaveEdgeExtension.nativeExtension_inside nominal
        (outerRawVelocity l.2 l.1) (x := (nativePoint n x l.1, Y)) hr] using hn
    have hm : spatialMask l.1 (nativePoint n x l.1) ≠ 0 := fun hz ↦
      ho (by simp only [outerRawVelocity, rawVelocity_zero_of_mask l.2 l.1 _ hz, smul_zero])
    exact hl (active_of_native_nonzero l.2 l.1 n hs hr hm)
  have ha (Y : Plane) := attachedRawVelocity_zero_inactive l n hs hl Y
  have hp (Y : Plane) := attachedRawPressure_zero_of_attachedVelocity_zero l.2 l.1 _ (ha Y)
  have hau : uncutAmplitude l.2 l.1 (nativePoint n x l.1) (absoluteAuxiliary n x) = 0 := by
    simp only [uncutAmplitude, ha, map_zero, tsum_zero]
  have hpu : uncutPressure l.2 l.1 (nativePoint n x l.1) (absoluteAuxiliary n x) = 0 := by
    simp only [uncutPressure, hp, tsum_zero]
  constructor
  · change ChartScales.Q n ^ CoordinateAlgebra.A h •
      (ChartScales.Q (BaseChartJets.cellBand l.1) ^ (-CoordinateAlgebra.A h) •
        uncutAmplitude l.2 l.1 (nativePoint n x l.1) (absoluteAuxiliary n x)) = 0
    rw [hau, smul_zero, smul_zero]
  · change ChartScales.Q n ^ (2 * CoordinateAlgebra.A h) •
      (ChartScales.Q (BaseChartJets.cellBand l.1) ^ (-(2 * CoordinateAlgebra.A h)) •
        uncutPressure l.2 l.1 (nativePoint n x l.1) (absoluteAuxiliary n x)) = 0
    rw [hpu, smul_zero, smul_zero]

/-- Inactive pieces have zero velocity. -/
theorem piece_velocity_inactive (l : Label B N0 × Fin 2) (n : ℕ) {x : Point}
    (hs : x.2.1 ∈ standardRegion.carrier) (theta : ℝ)
    (hl : l ∉ activeLabels standardRegion B N0 n) :
    (piece standardRegion l.2 l.1).velocity n (x, theta) = 0 := by
  have hU : IsOpen {z : FullPoint | z.1.2.1 ∈ standardRegion.carrier} :=
    standardRegion.isOpen.preimage continuous_fst.snd.fst
  have hc : cutAmplitude l.2 l.1 n =ᶠ[𝓝 (x, theta)] fun _ ↦ 0 := by
    filter_upwards [hU.mem_nhds hs] with y hy
    change chartCutoff l.2 l.1 n y • (chartCoefficients l.2 l.1).amplitude n y = 0
    rw [(nativeCoefficients_inactive l n hy y.2 hl).1, smul_zero]
  refine (notMem_tsupport_iff_eventuallyEq.mp fun hv ↦ ?_).eq_of_nhds
  exact notMem_tsupport_iff_eventuallyEq.mpr hc
    ((piece standardRegion l.2 l.1).velocity_tsupport_subset_tangent n hv)

/-- Inactive pieces have zero pressure. -/
theorem piece_pressure_inactive (l : Label B N0 × Fin 2) (n : ℕ) {x : Point}
    (hs : x.2.1 ∈ standardRegion.carrier) (theta : ℝ)
    (hl : l ∉ activeLabels standardRegion B N0 n) :
    (piece standardRegion l.2 l.1).pressure n (x, theta) = 0 := by
  have hp : (piece standardRegion l.2 l.1).exactCoefficients.pressure n (x, theta) = 0 := by
    change chartCutoff l.2 l.1 n (x, theta) • (chartCoefficients l.2 l.1).pressure n (x, theta) = 0
    rw [(nativeCoefficients_inactive l n hs theta hl).2, smul_zero]
  simp only [CorrectionInitialization.PrimaryPiece.pressure, HarmonicCalculus.mode, hp,
    zero_mul, Complex.zero_re]

/-- Inactive pieces have zero excluded part. -/
theorem piece_excluded_inactive (l : Label B N0 × Fin 2) (n : ℕ) {x : Point}
    (hs : x.2.1 ∈ standardRegion.carrier) (theta : ℝ)
    (hl : l ∉ activeLabels standardRegion B N0 n) :
    (piece standardRegion l.2 l.1).excluded n (x, theta) = 0 := by
  have ha : (piece standardRegion l.2 l.1).coefficients.amplitude n (x, theta) = 0 :=
    (nativeCoefficients_inactive l n hs theta hl).1
  funext i
  simp only [CorrectionInitialization.PrimaryPiece.excluded, HarmonicCalculus.vectorMode,
    HarmonicCalculus.mode, LinearWaveBounds.excludedSlotError, ha, Pi.zero_apply,
    smul_zero, add_zero, zero_mul, Complex.zero_re]

end NavierStokes.SelectedPrimaryCovariance
