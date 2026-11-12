/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Physical.Geometry
import NavierStokes.Actual.Signed.Physical.Exterior
import NavierStokes.Actual.Signed.Native.Bounds.Regularity

/-!
# Zeros of the signed physical coefficients

The native dyadic mask vanishes at both dyadic faces and outside the open native band. That zero
carries over to the canonical physical copy family, first to amplitudes, then to single copy terms
and to the periodized sums. Every current band of a label sees the same native slow point as its
reference band, so the zero also holds for the current copy sums, the cylindrical potential and the
pressure mode. The last section gives the same conclusion on the fixed physical exterior. The
current state and the native reference requests are arbitrary. These zeros are the support
statements behind the cutoff errors of Lemma 7.7 and the chart compatibility of Section 8.7.

## Main results

* `current_nativeSlow_reference`: every current band sees the native slow point of the
  reference band.
* `cylindrical_zero_of_nativeQ`: the cylindrical fields vanish where the native mask does.
* `cylindrical_zero_of_exterior`: the cylindrical fields vanish on the fixed physical exterior.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedSignedCoherence (FullPoint)
open NavierStokes.SelectedSignedPhysicalBinding (Label)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.SelectedSignedPhysicalZeros

open Set Function Filter ProblemStatement PhysicalWaveSum PhysicalCopyBounds
open CorrectionInitialization
open CorrectionInitialization.SelectedPrimary hiding FullPoint Label
open SelectedSignedExterior
open scoped Topology ContDiff BigOperators

variable {B N0 : ℕ}

/-- On the physical lift at band `n`, the dyadic coordinate of the native cylinder point is
`physicalQ h w / Q n`. -/
private theorem physicalLift_coordinateQ (n : ℕ) {w : SpaceTime} (hw : w ∈ preterminal) :
    SimilarityCoordinates.coordinateQ (2 * h)
      ((SelectedSignedPhysicalData.cylinderZero (PhysicalGraphBounds.physicalLift h n w)).1.2.1.2,
       (SelectedSignedPhysicalData.cylinderZero (PhysicalGraphBounds.physicalLift h n w)).1.2.1.1) =
      physicalQ h w / ChartScales.Q n := by
  have he := congrArg (fun p : PhaseCalculus.Slow ↦ (p.2.2, p.2.1))
    (physicalLift_slow n w)
  change _ = (PhysicalMeanJetBounds.graph h n 0 w).2.1 at he
  dsimp only at he
  rw [he]
  exact PhysicalMeanJetBounds.graph_q_eq outgoing.data.h_pos outgoing.data.h_lt_half n 0 hw

/-- The primary mask vanishes on the physical lift when `physicalQ h w / Q n` lies outside `(1/2,
2)`. -/
private theorem primary_mask_physicalLift_zero (l : Label B N0) (m n : ℕ)
    {w : SpaceTime} (hw : w ∈ preterminal)
    (hq : physicalQ h w / ChartScales.Q n ∉ Ioo (1 / 2 : ℝ) 2) :
    (SelectedSignedPhysicalBinding.primary l).mask m
      (SelectedSignedPhysicalData.cylinderZero (PhysicalGraphBounds.physicalLift h n w)) = 0 := by
  apply SelectedSignedNativeRegularity.primary_mask_zero_outside
  rwa [physicalLift_coordinateQ n hw]

section CanonicalFamily

variable (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)

/-- The canonical potential copy amplitude vanishes when the dyadic ratio at the reference band lies
outside `(1/2, 2)`. -/
private theorem canonical_potential_amplitude_zero_of_nativeQ (l : Label B N0) (i : Fin 3)
    (k : Frequency) {w : SpaceTime} (hw : w ∈ preterminal)
    (hq : physicalQ h w / ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ∉
      Ioo (1 / 2 : ℝ) 2) :
    ((family s).potentialCopies slots outgoing.data.h_pos.le i).amplitude k
      (SelectedSignedPhysicalData.positiveIndex (nativeLabel l))
      (PhysicalGraphBounds.physicalLift h (SelectedSignedPhysicalBinding.reference l) w) = 0 := by
  classical
  change ((family s).copyAt (fun L ↦ SelectedSignedPhysicalData.potentialFamily
    slots outgoing.data.h_pos.le ((family s).singleton L) i) (nativeLabel l)).amplitude k _ _ = 0
  erw [DependentSignedPhysicalFamily.Family.copyAt_active]
  by_contra hn
  obtain ⟨_, _, hm, _⟩ := SelectedSignedPhysicalData.potential_amplitude_inputs
    slots outgoing.data.h_pos.le ((family s).singleton (nativeLabel l)) i k _ _ hn
  apply hm
  change (SelectedSignedPhysicalBinding.primary (signedLabel (nativeLabel l))).mask
    (SelectedSignedPhysicalBinding.reference l) _ = 0
  rw [signedLabel_nativeLabel]
  exact primary_mask_physicalLift_zero l _ _ hw hq

/-- The canonical pressure copy amplitude vanishes when the dyadic ratio at the reference band lies
outside `(1/2, 2)`. -/
private theorem canonical_pressure_amplitude_zero_of_nativeQ (l : Label B N0)
    (k : Frequency) {w : SpaceTime} (hw : w ∈ preterminal)
    (hq : physicalQ h w / ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ∉
      Ioo (1 / 2 : ℝ) 2) :
    ((family s).pressureCopies slots outgoing.data.h_pos.le).amplitude k
      (SelectedSignedPhysicalData.positiveIndex (nativeLabel l))
      (PhysicalGraphBounds.physicalLift h (SelectedSignedPhysicalBinding.reference l) w) = 0 := by
  classical
  change ((family s).copyAt (fun L ↦ SelectedSignedPhysicalData.pressureFamily
    slots outgoing.data.h_pos.le ((family s).singleton L)) (nativeLabel l)).amplitude k _ _ = 0
  erw [DependentSignedPhysicalFamily.Family.copyAt_active]
  by_contra hn
  obtain ⟨_, _, hm, _⟩ := SelectedSignedPhysicalData.pressure_amplitude_inputs
    slots outgoing.data.h_pos.le ((family s).singleton (nativeLabel l)) k _ _ hn
  apply hm
  change (SelectedSignedPhysicalBinding.primary (signedLabel (nativeLabel l))).mask
    (SelectedSignedPhysicalBinding.reference l) _ = 0
  rw [signedLabel_nativeLabel]
  exact primary_mask_physicalLift_zero l _ _ hw hq

/-- The periodized canonical potential vanishes under the same dyadic condition. -/
theorem canonical_potential_periodized_zero_of_nativeQ (l : Label B N0) (i : Fin 3)
    (a r0 : ℝ) {w : SpaceTime} (hw : w ∈ preterminal)
    (hq : physicalQ h w / ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ∉
      Ioo (1 / 2 : ℝ) 2) :
    ((family s).potentialCopies slots outgoing.data.h_pos.le i).periodized a h r0
      (SelectedSignedPhysicalData.positiveIndex (nativeLabel l)) w = 0 :=
  SelectedSignedExterior.periodized_zero_of_amplitude _ _ a r0 (potential_gap s i _)
    fun k ↦ canonical_potential_amplitude_zero_of_nativeQ s l i k hw hq

/-- The periodized canonical pressure vanishes under the same dyadic condition. -/
theorem canonical_pressure_periodized_zero_of_nativeQ (l : Label B N0)
    (a r0 : ℝ) {w : SpaceTime} (hw : w ∈ preterminal)
    (hq : physicalQ h w / ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ∉
      Ioo (1 / 2 : ℝ) 2) :
    ((family s).pressureCopies slots outgoing.data.h_pos.le).periodized a h r0
      (SelectedSignedPhysicalData.positiveIndex (nativeLabel l)) w = 0 :=
  SelectedSignedExterior.periodized_zero_of_amplitude _ _ a r0 (pressure_gap s _)
    fun k ↦ canonical_pressure_amplitude_zero_of_nativeQ s l k hw hq

end CanonicalFamily

/-! ## The same native slow point in every current band -/

/-- At positive radius, the native slow point of a copy at any current band `n` is the slow point of
the reference band. -/
private theorem current_nativeSlow_reference (l : Label B N0) (n : ℕ) (k : Frequency)
    (z : SpaceTime) (hr : 0 < z.2 0) :
    (SelectedSignedStageControls.nativePoint l n k
      (SelectedSignedPotentialCoherence.nativePoint n z)).1 =
      BaseContextAssembly.slowCoordinates
        (SelectedSignedPotentialCoherence.nativePoint
          (SelectedSignedPhysicalBinding.reference l) z).1 := by
  have he := congrArg Prod.fst
    ((SelectedSignedPotentialCoherence.nativePoint_absolute n z hr).trans
      (SelectedSignedPotentialCoherence.nativePoint_absolute
        (SelectedSignedPhysicalBinding.reference l) z hr).symm)
  change toAbsolute n (SelectedSignedPotentialCoherence.nativePoint n z).1 =
    toAbsolute (SelectedSignedPhysicalBinding.reference l)
      (SelectedSignedPotentialCoherence.nativePoint
        (SelectedSignedPhysicalBinding.reference l) z).1 at he
  change nativeSlow l.1 (toAbsolute n (SelectedSignedPotentialCoherence.nativePoint n z).1) = _
  rw [he]
  exact nativeSlow_toAbsolute l.1 _

/-- The slow coordinates of a native point are the native slow point of the graph map. -/
private theorem nativePoint_slowCoordinates (n : ℕ) (z : SpaceTime) (hr : 0 < z.2 0) :
    BaseContextAssembly.slowCoordinates (SelectedSignedPotentialCoherence.nativePoint n z).1 =
      SelectedSignedPhysicalData.nativeSlow
        (PhysicalMeanJetBounds.graph h n 0 (z.1, CylindricalResidual.chart z.2)) := by
  apply Prod.ext
  · change (SelectedSignedPotentialCoherence.nativePoint n z).1.1 =
      (PhysicalMeanJetBounds.graph h n 0 (z.1, CylindricalResidual.chart z.2)).1
    rw [PhysicalMeanJetBounds.graph_radius, SelectedSignedPhysicalData.scaledRadial_forward,
      PolarCharts.radius_polar,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) hr)]
    simp only [SelectedSignedPotentialCoherence.nativePoint,
      PhysicalResidualBridge.commonGraph_map (ChartScales.Q_pos n) h _ hr,
      PhysicalResidualTZ.swapCylinder_apply, PhysicalResidualTZ.swapSlow_apply]
  · change ((SelectedSignedPotentialCoherence.nativePoint n z).1.2.1.2,
      (SelectedSignedPotentialCoherence.nativePoint n z).1.2.1.1) =
      ((PhysicalMeanJetBounds.graph h n 0 (z.1, CylindricalResidual.chart z.2)).2.1.2,
       (PhysicalMeanJetBounds.graph h n 0 (z.1, CylindricalResidual.chart z.2)).2.1.1)
    rw [SelectedSignedPhysicalGeometry.nativePoint_slow n 0]

/-- The current native slow point is the slow part of the physical lift at the reference band. -/
private theorem current_nativeSlow_physicalLift (l : Label B N0) (n : ℕ) (k : Frequency)
    (z : SpaceTime) (hr : 0 < z.2 0) :
    (SelectedSignedStageControls.nativePoint l n k
      (SelectedSignedPotentialCoherence.nativePoint n z)).1 =
      ((SelectedSignedPhysicalData.cylinderZero
          (PhysicalGraphBounds.physicalLift h (SelectedSignedPhysicalBinding.reference l)
            (z.1, CylindricalResidual.chart z.2))).1.1,
       (SelectedSignedPhysicalData.cylinderZero
          (PhysicalGraphBounds.physicalLift h (SelectedSignedPhysicalBinding.reference l)
            (z.1, CylindricalResidual.chart z.2))).1.2.1) := by
  rw [current_nativeSlow_reference l n k z hr, nativePoint_slowCoordinates _ z hr]
  exact (physicalLift_slow _ _).symm

/-- The current slow mask is the primary mask at the physical lift of the reference band. -/
private theorem current_mask_physicalLift (l : Label B N0) (n : ℕ) (k : Frequency)
    (z : SpaceTime) (hr : 0 < z.2 0) :
    SelectedSignedStageControls.mask l k n (SelectedSignedPotentialCoherence.nativePoint n z) =
      (SelectedSignedPhysicalBinding.primary l).mask n
        (SelectedSignedPhysicalData.cylinderZero
          (PhysicalGraphBounds.physicalLift h (SelectedSignedPhysicalBinding.reference l)
            (z.1, CylindricalResidual.chart z.2))) := by
  change spatialMask l.1 _ = spatialMask l.1 _
  rw [current_nativeSlow_physicalLift l n k z hr]

/-- The current target is `coefficientScale ^ 2` times the primary target at the physical lift of
the reference band. -/
private theorem current_target_physicalLift (l : Label B N0) (n : ℕ) (k : Frequency)
    (z : SpaceTime) (hr : 0 < z.2 0) :
    SelectedSignedStageControls.target l k n (SelectedSignedPotentialCoherence.nativePoint n z) =
      SelectedSignedStageControls.coefficientScale l n ^ 2 •
        (SelectedSignedPhysicalBinding.primary l).target n
          (SelectedSignedPhysicalData.cylinderZero
            (PhysicalGraphBounds.physicalLift h (SelectedSignedPhysicalBinding.reference l)
              (z.1, CylindricalResidual.chart z.2))) := by
  unfold SelectedSignedStageControls.target
  rw [current_nativeSlow_physicalLift l n k z hr]
  rfl

/-! ## Raw zeros pass through the current copy sum -/

/-- If every raw copy amplitude and pressure vanishes, so do the common copy sums. -/
private theorem common_zero_of_raw (l : Label B N0) (u : CorrectionState.State Point)
    (n : ℕ) (x : FullPoint)
    (hz : ∀ k, (SelectedSignedCoherence.copies l u).amplitude n k x = 0 ∧
      (SelectedSignedCoherence.copies l u).pressure n k x = 0) :
    (SelectedSignedCoherence.copies l u).common.amplitude n x = 0 ∧
      (SelectedSignedCoherence.copies l u).common.pressure n x = 0 := by
  constructor
  · change (∑' k, (SelectedSignedCoherence.copies l u).cutoff n k x •
      (SelectedSignedCoherence.copies l u).amplitude n k x) = 0
    simp only [(hz _).1, smul_zero, tsum_zero]
  · change (∑' k, ((SelectedSignedCoherence.copies l u).cutoff n k x : ℂ) *
      (SelectedSignedCoherence.copies l u).pressure n k x) = 0
    simp only [(hz _).2, mul_zero, tsum_zero]

/-- If every raw copy vanishes at a native point, the cylindrical potential and pressure mode vanish
there. -/
private theorem cylindrical_zero_of_raw (l : Label B N0) (u : CorrectionState.State Point)
    (n : ℕ) (z : SpaceTime)
    (hz : ∀ k, (SelectedSignedCoherence.copies l u).amplitude n k
      (SelectedSignedPotentialCoherence.nativePoint n z) = 0 ∧
      (SelectedSignedCoherence.copies l u).pressure n k
        (SelectedSignedPotentialCoherence.nativePoint n z) = 0) :
    SelectedSignedPotentialCoherence.cylindricalPotential l u n z = 0 ∧
      SelectedSignedPotentialCoherence.cylindricalPressureMode l u n z = 0 := by
  have hc := common_zero_of_raw l u n _ hz
  constructor
  · have hp : SelectedSignedPotentialCoherence.potentialCoefficient l u n
        (SelectedSignedPotentialCoherence.nativePoint n z) = 0 := by
      simp [SelectedSignedPotentialCoherence.potentialCoefficient, hc.1,
        CurlClassBounds.normalCoefficient, CurlClassBounds.normalCross]
    have hv : SelectedSignedPotentialCoherence.potential l u n
        (SelectedSignedPotentialCoherence.nativePoint n z) = 0 := by
      rw [SelectedSignedPotentialCoherence.potential_eq_mode]
      ext i
      simp only [HarmonicCalculus.vectorMode, HarmonicCalculus.mode, hp, Pi.zero_apply, zero_mul]
    rw [SelectedSignedPotentialCoherence.cylindricalPotential,
      SelectedSignedPotentialCoherence.rescaledPotential, hv, smul_zero]
  · simp [SelectedSignedPotentialCoherence.cylindricalPressureMode,
      SelectedSignedPotentialCoherence.rescaledPressureMode,
      SelectedSignedPotentialCoherence.pressureMode, HarmonicCalculus.mode, hc.2]

/-- The current raw copies vanish when the dyadic ratio at the reference band lies outside `(1/2,
2)`. -/
private theorem current_raw_zero_of_nativeQ (l : Label B N0) (u : CorrectionState.State Point)
    (n : ℕ) (k : Frequency) (z : SpaceTime) (hr : 0 < z.2 0)
    (hw : (z.1, CylindricalResidual.chart z.2) ∈ preterminal)
    (hq : physicalQ h (z.1, CylindricalResidual.chart z.2) /
      ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ∉ Ioo (1 / 2 : ℝ) 2) :
    (SelectedSignedCoherence.copies l u).amplitude n k
      (SelectedSignedPotentialCoherence.nativePoint n z) = 0 ∧
      (SelectedSignedCoherence.copies l u).pressure n k
        (SelectedSignedPotentialCoherence.nativePoint n z) = 0 := by
  apply (SelectedSignedStageControls.parameters l).raw_zero_of_mask
  change SelectedSignedStageControls.mask l k n
    (SelectedSignedPotentialCoherence.nativePoint n z) = 0
  rw [current_mask_physicalLift l n k z hr]
  exact primary_mask_physicalLift_zero l _ _ hw hq

/-- The cylindrical potential and pressure mode vanish under the same dyadic condition. -/
theorem cylindrical_zero_of_nativeQ (l : Label B N0) (u : CorrectionState.State Point)
    (n : ℕ) (z : SpaceTime) (hr : 0 < z.2 0)
    (hw : (z.1, CylindricalResidual.chart z.2) ∈ preterminal)
    (hq : physicalQ h (z.1, CylindricalResidual.chart z.2) /
      ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ∉ Ioo (1 / 2 : ℝ) 2) :
    SelectedSignedPotentialCoherence.cylindricalPotential l u n z = 0 ∧
      SelectedSignedPotentialCoherence.cylindricalPressureMode l u n z = 0 :=
  cylindrical_zero_of_raw l u n z fun k ↦ current_raw_zero_of_nativeQ l u n k z hr hw hq

/-! ## The fixed physical exterior -/

/-- At preterminal times the current raw copies vanish outside the active physical region. -/
private theorem current_raw_zero_of_exterior (l : Label B N0) (u : CorrectionState.State Point)
    (n : ℕ) (k : Frequency) (z : SpaceTime) (hr : 0 < z.2 0)
    (hw : (z.1, CylindricalResidual.chart z.2) ∈ preterminal)
    (hout : (z.1, CylindricalResidual.chart z.2) ∉ active) :
    (SelectedSignedCoherence.copies l u).amplitude n k
      (SelectedSignedPotentialCoherence.nativePoint n z) = 0 ∧
      (SelectedSignedCoherence.copies l u).pressure n k
        (SelectedSignedPotentialCoherence.nativePoint n z) = 0 := by
  rcases primary_mask_or_target_zero l n
    (SelectedSignedPhysicalBinding.reference l) hw hout with hm | ht
  · apply (SelectedSignedStageControls.parameters l).raw_zero_of_mask
    change SelectedSignedStageControls.mask l k n
      (SelectedSignedPotentialCoherence.nativePoint n z) = 0
    rw [current_mask_physicalLift l n k z hr, hm]
  · apply SelectedWaveRegularityData.raw_zero_of_target
    rw [current_target_physicalLift l n k z hr, ht, smul_zero]

/-- The cylindrical potential and pressure mode vanish outside the active physical region. -/
theorem cylindrical_zero_of_exterior (l : Label B N0) (u : CorrectionState.State Point)
    (n : ℕ) (z : SpaceTime) (hr : 0 < z.2 0)
    (hw : (z.1, CylindricalResidual.chart z.2) ∈ preterminal)
    (hout : (z.1, CylindricalResidual.chart z.2) ∉ active) :
    SelectedSignedPotentialCoherence.cylindricalPotential l u n z = 0 ∧
      SelectedSignedPotentialCoherence.cylindricalPressureMode l u n z = 0 :=
  cylindrical_zero_of_raw l u n z fun k ↦ current_raw_zero_of_exterior l u n k z hr hw hout

end NavierStokes.SelectedSignedPhysicalZeros
