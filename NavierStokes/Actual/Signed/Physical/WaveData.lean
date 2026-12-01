/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Physical.Exterior
import NavierStokes.Actual.Signed.Native.Profiles
import NavierStokes.Actual.Primary.PhaseJetBounds
import NavierStokes.Waves.Native.Extension.PositiveTimeCopyFamily
import NavierStokes.Actual.Signed.Positive.TimeData
import NavierStokes.Actual.Signed.Native.Geometry.ReferenceGeometry
import NavierStokes.Actual.Signed.FamilySupport
import NavierStokes.Actual.Signed.Native.Bounds.Regularity
import NavierStokes.Actual.Signed.Native.Bounds.Basic
import NavierStokes.Actual.Iteration.Candidate.GluedStageEstimates

/-!
# Physical wave data for the signed cycle fields

The native signed family of `SelectedSignedExterior` becomes the physical wave records consumed
by the glued stage estimates. The potential and pressure copies of every active label are joined
into one copy family, gated to positive lift time, and given support cells and carrier bounds;
before `t = 1` their sums are the signed potential and pressure. The carrier frequencies are
bounded by `SelectedPhaseJetBounds.phaseSize`. The Cartesian sources are the joint native
sources pulled back along the cylindrical map, with weight the square root of the strip cutoff.
Geometry, profiles and native source bounds are fixed before any physical estimate is applied.
The last section runs this at every stage of the cycle sequence and produces the signed inputs
of the schedule, the signed pulses of Lemma 7.4 with the exact curls of Lemma 7.7.

## Main definitions

* `potentialCopies`, `pressureCopies`: the joined copy families of the signed fields.
* `potentialCarrier`, `pressureCarrier`: their carrier bounds.
* `signedInputs`: the signed inputs of the schedule at every stage.

## Main results

* `potential_frequencies`, `pressure_frequencies`: the carrier frequency bounds.
* `signedInputs_potential_eq`, `signedInputs_pressure_eq`: before `t = 1` the signed inputs
  agree with the signed cycle potential and pressure of each stage.
-/

open NavierStokes.SelectedSignedPhysicalBinding (Label)

noncomputable section

namespace NavierStokes.SelectedSignedWaveData

open Set Function Filter ProblemStatement CorrectionState CorrectionStep
open CorrectionInitialization
open CorrectionInitialization.SelectedPrimary hiding Label
open PhysicalWaveSum PhysicalCopyBounds
open DependentSignedPhysicalFamily.Family (branchCells_cells_active branchCells_cells_inactive)
open scoped Topology ContDiff BigOperators

/-- A band label paired with the index of one native signed source. -/
abbrev SourceIndex := Σ (_ : BandLabel), SelectedSignedPhysicalData.SourceIndex

variable {B N0 : ℕ}

/-- The native state data of label `l`, built from the primitive `H` and the moving pressure `hp`.
-/
noncomputable def nativeStates (P : SignedStressPrimitive.Patch)
    (u : State LocalSignedRequest.Point)
    (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
    (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure)
    (l : Label B N0) : (SelectedSignedPhysicalBinding.nativeViews l).StateData :=
  SelectedSignedPhysicalBinding.nativeStateData l P u H hp

section CopyFamilies

variable (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)

/-- Support cells of the joined potential copies, localized at each active label. -/
noncomputable def originalPotentialCells (i : Fin 3) :
    SupportCells ((SelectedSignedExterior.family s).potentialCopies slots
      outgoing.data.h_pos.le i) :=
  DependentSignedPhysicalFamily.diagonalCells _
    ((SelectedSignedExterior.family s).branchCells
      (fun L ↦ SelectedSignedPhysicalData.potentialFamily slots outgoing.data.h_pos.le
        ((SelectedSignedExterior.family s).singleton L) i)
      (fun L ↦ SelectedSignedPhysicalData.localizedPotentialCells slots outgoing.data.h_pos.le
        ((SelectedSignedExterior.family s).singleton L) i))

/-- Support cells of the joined pressure copies, localized at each active label. -/
noncomputable def originalPressureCells :
    SupportCells ((SelectedSignedExterior.family s).pressureCopies slots outgoing.data.h_pos.le) :=
  DependentSignedPhysicalFamily.diagonalCells _
    ((SelectedSignedExterior.family s).branchCells
      (fun L ↦ SelectedSignedPhysicalData.pressureFamily slots outgoing.data.h_pos.le
        ((SelectedSignedExterior.family s).singleton L))
      (fun L ↦ SelectedSignedPhysicalData.localizedPressureCells slots outgoing.data.h_pos.le
        ((SelectedSignedExterior.family s).singleton L)))

/-- Carrier bounds for the joined potential copies on the polar annulus. -/
noncomputable def originalPotentialCarrier (i : Fin 3) :
    CarrierBounds ((SelectedSignedExterior.family s).potentialCopies slots outgoing.data.h_pos.le i)
      (originalPotentialCells s i) SelectedPolarCoverage.inner SelectedPolarCoverage.outer h
        slots.radius where
  region _ L := SelectedSignedNativeProfiles.region B N0 L
  open_region _ := SelectedSignedNativeProfiles.region_open B N0
  jets := SelectedSignedNativeProfiles.potential_profiles_jets s i
  contains k I w hw _ _ hc j hj := by
    classical
    change LocalPhysicalCopyBounds.slotSlow
      (((SelectedSignedExterior.family s).potentialCopies slots outgoing.data.h_pos.le
        i).carrier k I.1
        |>.withChart j) SelectedPolarCoverage.inner h I.1.val.1 slots.radius w ∈ _
    rw [SelectedSignedPhysicalData.slotSlow_eq_nativeSlow SelectedPolarCoverage.inner_pos
      (hj := hj)]
    by_cases hL : I.1 ∈ SelectedSignedExterior.labels B N0
    · let L : SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.labels B N0) :=
        ⟨I.1.val, I.1.property, hL⟩
      have he : (originalPotentialCells s i).cells I.1 =
          (SelectedSignedPhysicalData.localizedPotentialCells slots outgoing.data.h_pos.le
          ((SelectedSignedExterior.family s).singleton L) i).cells L :=
        branchCells_cells_active (SelectedSignedExterior.family s) _ _ L L
      rw [he, SelectedSignedExterior.potential_gap,
        SelectedSignedPhysicalData.commonLift_zero] at hc
      exact SelectedSignedNativeProfiles.closure_covers s L I.1 w hw hc.2
    · rw [show (originalPotentialCells s i).cells I.1 =
        (DependentSignedPhysicalFamily.zeroCells (H := 1)).cells I.1
        from branchCells_cells_inactive (SelectedSignedExterior.family s) _ _ _ _ hL] at hc
      exact hc.elim

/-- Carrier bounds for the joined pressure copies on the polar annulus. -/
noncomputable def originalPressureCarrier :
    CarrierBounds ((SelectedSignedExterior.family s).pressureCopies slots outgoing.data.h_pos.le)
      (originalPressureCells s) SelectedPolarCoverage.inner SelectedPolarCoverage.outer h
        slots.radius where
  region _ L := SelectedSignedNativeProfiles.region B N0 L
  open_region _ := SelectedSignedNativeProfiles.region_open B N0
  jets := SelectedSignedNativeProfiles.pressure_profiles_jets s
  contains k I w hw _ _ hc j hj := by
    classical
    change LocalPhysicalCopyBounds.slotSlow
      (((SelectedSignedExterior.family s).pressureCopies slots outgoing.data.h_pos.le).carrier k I.1
        |>.withChart j) SelectedPolarCoverage.inner h I.1.val.1 slots.radius w ∈ _
    rw [SelectedSignedPhysicalData.slotSlow_eq_nativeSlow SelectedPolarCoverage.inner_pos
      (hj := hj)]
    by_cases hL : I.1 ∈ SelectedSignedExterior.labels B N0
    · let L : SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.labels B N0) :=
        ⟨I.1.val, I.1.property, hL⟩
      have he : (originalPressureCells s).cells I.1 =
          (SelectedSignedPhysicalData.localizedPressureCells slots outgoing.data.h_pos.le
          ((SelectedSignedExterior.family s).singleton L)).cells L :=
        branchCells_cells_active (SelectedSignedExterior.family s) _ _ L L
      rw [he, SelectedSignedExterior.pressure_gap, SelectedSignedPhysicalData.commonLift_zero] at hc
      exact SelectedSignedNativeProfiles.closure_covers s L I.1 w hw hc.2
    · rw [show (originalPressureCells s).cells I.1 =
        (DependentSignedPhysicalFamily.zeroCells (H := 1)).cells I.1
        from branchCells_cells_inactive (SelectedSignedExterior.family s) _ _ _ _ hL] at hc
      exact hc.elim

/-- The assembled potential copies, extended by zero outside positive lift time. Their fields agree
with the original signed fields before `t = 1`. -/
noncomputable def potentialCopies (i : Fin 3) : CopyFamily 1 TorusInverse.Frequency :=
  PositiveTimeCopyFamily.gate
    ((SelectedSignedExterior.family s).potentialCopies slots outgoing.data.h_pos.le i)

/-- The assembled pressure copies, extended by zero outside positive lift time. -/
noncomputable def pressureCopies : CopyFamily 1 TorusInverse.Frequency :=
  PositiveTimeCopyFamily.gate
    ((SelectedSignedExterior.family s).pressureCopies slots outgoing.data.h_pos.le)

/-- Support cells of the gated potential copies. -/
noncomputable def potentialCells (i : Fin 3) : SupportCells (potentialCopies s i) :=
  PositiveTimeCopyFamily.gateCells (originalPotentialCells s i)

/-- Support cells of the gated pressure copies. -/
noncomputable def pressureCells : SupportCells (pressureCopies s) :=
  PositiveTimeCopyFamily.gateCells (originalPressureCells s)

/-- Carrier bounds of the gated potential copies. -/
noncomputable def potentialCarrier (i : Fin 3) :
    CarrierBounds (potentialCopies s i) (potentialCells s i)
      SelectedPolarCoverage.inner SelectedPolarCoverage.outer h slots.radius :=
  PositiveTimeCopyFamily.gateCarrier (originalPotentialCells s i) (originalPotentialCarrier s i)

/-- Carrier bounds of the gated pressure copies. -/
noncomputable def pressureCarrier :
    CarrierBounds (pressureCopies s) (pressureCells s)
      SelectedPolarCoverage.inner SelectedPolarCoverage.outer h slots.radius :=
  PositiveTimeCopyFamily.gateCarrier (originalPressureCells s) (originalPressureCarrier s)

/-- The carrier coefficients stay bounded by `phaseSize` after label selection. -/
private theorem singleton_frequencies_of_states
    (L : SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.family s).active)
    (K : SelectedSignedPhysicalData.NativeLabel
      ((SelectedSignedExterior.family s).singleton L).active) :
    |(((((SelectedSignedExterior.family s).singleton L).primary K).pulse
      (((SelectedSignedExterior.family s).singleton L).column K)).phase.p K.val.1)| ≤
      SelectedPhaseJetBounds.phaseSize B N0 ∧
    |(((((SelectedSignedExterior.family s).singleton L).primary K).pulse
      (((SelectedSignedExterior.family s).singleton L).column K)).phase.pz K.val.1)| ≤
      SelectedPhaseJetBounds.phaseSize B N0 ∧
    |(((((SelectedSignedExterior.family s).singleton L).primary K).pulse
      (((SelectedSignedExterior.family s).singleton L).column K)).phase.x0 K.val.1)| ≤
      SelectedPhaseJetBounds.phaseSize B N0 := by
  rw [SelectedSignedReferenceGeometry.singleton_index_eq (SelectedSignedExterior.family s) L K]
  exact SelectedPhaseJetBounds.phase_constants_bound
    ((SelectedSignedExterior.signedLabel L).2, (SelectedSignedExterior.signedLabel L).1)

/-- Every potential carrier frequency is bounded by `phaseSize` in each component. -/
theorem potential_frequencies (i : Fin 3) (k : TorusInverse.Frequency) (L : BandLabel) :
    |((potentialCopies s i).carrier k L).angular| ≤ SelectedPhaseJetBounds.phaseSize B N0 ∧
    |((potentialCopies s i).carrier k L).axial| ≤ SelectedPhaseJetBounds.phaseSize B N0 ∧
    |((potentialCopies s i).carrier k L).radial| ≤ SelectedPhaseJetBounds.phaseSize B N0 := by
  classical
  have he : (potentialCopies s i).carrier k L =
      ((SelectedSignedExterior.family s).copyAt
        (fun M ↦ SelectedSignedPhysicalData.potentialFamily slots outgoing.data.h_pos.le
          ((SelectedSignedExterior.family s).singleton M) i) L).carrier k L := rfl
  rw [he]
  by_cases hL : L ∈ (SelectedSignedExterior.family s).active
  · let M : SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.family s).active :=
      ⟨L.val, L.property, hL⟩
    rw [DependentSignedPhysicalFamily.Family.copyAt_active _ _ M]
    exact SelectedSignedPhysicalData.carrier_frequencies
      ((SelectedSignedExterior.family s).singleton M) SelectedPhaseJetBounds.one_le_phaseSize
      (singleton_frequencies_of_states s M) k L
  · rw [DependentSignedPhysicalFamily.Family.copyAt_inactive _ _ hL]
    have hP := zero_le_one.trans (SelectedPhaseJetBounds.one_le_phaseSize (B := B) (N0 := N0))
    exact ⟨by simpa [DependentSignedPhysicalFamily.zeroCopies] using hP,
      by simpa [DependentSignedPhysicalFamily.zeroCopies] using hP,
      by simpa [DependentSignedPhysicalFamily.zeroCopies] using hP⟩

/-- Every pressure carrier frequency is bounded by `phaseSize` in each component. -/
theorem pressure_frequencies (k : TorusInverse.Frequency) (L : BandLabel) :
    |((pressureCopies s).carrier k L).angular| ≤ SelectedPhaseJetBounds.phaseSize B N0 ∧
    |((pressureCopies s).carrier k L).axial| ≤ SelectedPhaseJetBounds.phaseSize B N0 ∧
    |((pressureCopies s).carrier k L).radial| ≤ SelectedPhaseJetBounds.phaseSize B N0 := by
  classical
  have he : (pressureCopies s).carrier k L =
      ((SelectedSignedExterior.family s).copyAt
        (fun M ↦ SelectedSignedPhysicalData.pressureFamily slots outgoing.data.h_pos.le
          ((SelectedSignedExterior.family s).singleton M)) L).carrier k L := rfl
  rw [he]
  by_cases hL : L ∈ (SelectedSignedExterior.family s).active
  · let M : SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.family s).active :=
      ⟨L.val, L.property, hL⟩
    rw [DependentSignedPhysicalFamily.Family.copyAt_active _ _ M]
    exact SelectedSignedPhysicalData.carrier_frequencies
      ((SelectedSignedExterior.family s).singleton M) SelectedPhaseJetBounds.one_le_phaseSize
      (singleton_frequencies_of_states s M) k L
  · rw [DependentSignedPhysicalFamily.Family.copyAt_inactive _ _ hL]
    have hP := zero_le_one.trans (SelectedPhaseJetBounds.one_le_phaseSize (B := B) (N0 := N0))
    exact ⟨by simpa [DependentSignedPhysicalFamily.zeroCopies] using hP,
      by simpa [DependentSignedPhysicalFamily.zeroCopies] using hP,
      by simpa [DependentSignedPhysicalFamily.zeroCopies] using hP⟩

/-! ## The jointly indexed Cartesian sources -/

/-- The source strip pulled back to Cartesian lift points on the polar annulus. -/
noncomputable def sourceStrip : WeightedClasses.StripData PhysicalGraphBounds.LiftPoint :=
  CartesianCopySource.pullStrip SelectedPrimaryBounds.strip
    SelectedPolarCoverage.inner SelectedPolarCoverage.outer SelectedPolarCoverage.inner_pos

/-- The joint potential source, rotated to Cartesian components. -/
noncomputable def potentialSource :
    (Fin 3 × SourceIndex) → ℕ → PhysicalGraphBounds.LiftPoint → ℂ :=
  fun I n x ↦ CartesianCopySource.rotatedSource
    (DependentSignedPhysicalFamily.jointSource
      ((SelectedSignedExterior.family s).potentialSource slots outgoing.data.h_pos.le)) I.2 n x I.1

/-- The joint pressure source, evaluated through the cylindrical map. -/
noncomputable def pressureSource : SourceIndex → ℕ → PhysicalGraphBounds.LiftPoint → ℂ :=
  fun I n x ↦ DependentSignedPhysicalFamily.jointSource
    ((SelectedSignedExterior.family s).pressureSource slots outgoing.data.h_pos.le) I n
      (PhysicalClassBounds.cylindricalMap x)

/-- The source weight: the square root of the strip cutoff at the cylindrical point. -/
noncomputable def sourceWeight (_ : SourceIndex) (_ : ℕ)
    (x : PhysicalGraphBounds.LiftPoint) : ℝ :=
  Real.sqrt (SelectedPrimaryBounds.strip.zeta (PhysicalClassBounds.cylindricalMap x))

/-- The potential weight is the source weight of the source label. -/
noncomputable def potentialWeight (I : Fin 3 × SourceIndex) (n : ℕ)
    (x : PhysicalGraphBounds.LiftPoint) : ℝ := sourceWeight I.2 n x

/-- Each potential amplitude is `Q ^ (-h)` times the Cartesian potential source. -/
theorem potential_amplitude_eq_source (i : Fin 3) (k : TorusInverse.Frequency)
    (I : WaveIndex 1) (x : PhysicalGraphBounds.LiftPoint) :
    ((SelectedSignedExterior.family s).potentialCopies slots outgoing.data.h_pos.le
      i).amplitude k I x =
      ChartScales.Q I.1.val.1 ^ (-h) • potentialSource s (i, ⟨I.1, (I, k)⟩) I.1.val.1 x :=
  DependentSignedPhysicalFamily.Family.potential_amplitude_eq_source _ _ _ _ _ _ _

/-- Each pressure amplitude is `Q ^ (-2A)` times the pressure source. -/
theorem pressure_amplitude_eq_source (k : TorusInverse.Frequency)
    (I : WaveIndex 1) (x : PhysicalGraphBounds.LiftPoint) :
    ((SelectedSignedExterior.family s).pressureCopies slots
      outgoing.data.h_pos.le).amplitude k I x =
      ChartScales.Q I.1.val.1 ^ (-(2 * CoordinateAlgebra.A h)) •
        pressureSource s ⟨I.1, (I, k)⟩ I.1.val.1 x :=
  DependentSignedPhysicalFamily.Family.pressure_amplitude_eq_source _ _ _ _ _ _

/-- Native potential source bounds give the Cartesian potential source bounds. -/
theorem potential_source_bounds {α : ℝ}
    (hs : LocalPhysicalCopyBounds.LocalSourceBounds SelectedPrimaryBounds.strip h α
      (fun (_ : SourceIndex) _ y ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta y))
      (DependentSignedPhysicalFamily.jointSource
        ((SelectedSignedExterior.family s).potentialSource slots outgoing.data.h_pos.le))) :
    LocalPhysicalCopyBounds.LocalSourceBounds sourceStrip h α potentialWeight (potentialSource s) :=
  SelectedSignedPhysicalData.localSourceBounds_components
    (CartesianCopySource.sourceBounds_rotated (b := SelectedPolarCoverage.outer)
      SelectedPolarCoverage.inner_pos hs)

/-- Native pressure source bounds give the Cartesian pressure source bounds. -/
theorem pressure_source_bounds {α : ℝ}
    (hs : LocalPhysicalCopyBounds.LocalSourceBounds SelectedPrimaryBounds.strip h α
      (fun (_ : SourceIndex) _ y ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta y))
      (DependentSignedPhysicalFamily.jointSource
        ((SelectedSignedExterior.family s).pressureSource slots outgoing.data.h_pos.le))) :
    LocalPhysicalCopyBounds.LocalSourceBounds sourceStrip h α sourceWeight (pressureSource s) :=
  CartesianCopySource.sourceBounds_pullback (b := SelectedPolarCoverage.outer)
    SelectedPolarCoverage.inner_pos hs

end CopyFamilies

section NativeAssembly

variable (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)
  (hgeo : ∀ L : SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.family s).active,
    SelectedSignedPhysicalData.ReferenceGeometry slots
      ((SelectedSignedExterior.family s).singleton L))
  (hn : ∀ L : SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.family s).active,
    SelectedSignedPhysicalData.NativeRegular slots outgoing.data.h_pos.le
      ((SelectedSignedExterior.family s).singleton L))
  {α : ℝ}

/-- The physical potential record, assembled once over all source labels. The source estimate and
the profile constants are chosen before those labels. -/
noncomputable def potentialOfNative
    (hs : LocalPhysicalCopyBounds.LocalSourceBounds SelectedPrimaryBounds.strip h α
      (fun (_ : SourceIndex) _ y ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta y))
      (DependentSignedPhysicalFamily.jointSource
        ((SelectedSignedExterior.family s).potentialSource slots outgoing.data.h_pos.le))) :
    PhysicalStageBounds.WaveData h PhysicalGraphBounds.LiftPoint
      (Fin 3 × SourceIndex) TorusInverse.Frequency (Fin 3) where
  lowerRadius := SelectedPolarCoverage.inner
  upperRadius := SelectedPolarCoverage.outer
  nativeWidth := slots.radius
  slowBound := 2
  frequencyBound := SelectedPhaseJetBounds.phaseSize B N0
  alpha := α
  shift := -h
  harmonics := 1
  gapBound := 0
  lower_pos := SelectedPolarCoverage.inner_pos
  width_nonneg := slots.radius_pos.le
  slow_nonneg := by norm_num
  frequency_one_le := SelectedPhaseJetBounds.one_le_phaseSize
  strip := sourceStrip
  weight := potentialWeight
  source := potentialSource s
  source_bounds := potential_source_bounds s hs
  copies := potentialCopies s
  cells := potentialCells s
  chart i := PositiveTimeSignedData.identitySourceChart _ (originalPotentialCells s i)
    SelectedPolarCoverage.inner_pos (SelectedSignedFamilySupport.potential_support s hgeo i)
    sourceStrip (potentialSource s) (fun k I ↦ (i, ⟨I.1, (I, k)⟩))
    (potential_amplitude_eq_source s i)
    (SelectedSignedFamilySupport.potential_source_domain s i)
  chart_maps _ _ _ := fun _ hx ↦ hx.1
  carrier := potentialCarrier s
  support := SelectedSignedFamilySupport.potential_support s hgeo
  smooth := SelectedSignedFamilySupport.potential_smooth s hgeo hn
  frequencies := potential_frequencies s

/-- The physical pressure record, assembled once over all source labels. -/
noncomputable def pressureOfNative
    (hs : LocalPhysicalCopyBounds.LocalSourceBounds SelectedPrimaryBounds.strip h α
      (fun (_ : SourceIndex) _ y ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta y))
      (DependentSignedPhysicalFamily.jointSource
        ((SelectedSignedExterior.family s).pressureSource slots outgoing.data.h_pos.le))) :
    PhysicalStageBounds.WaveData h PhysicalGraphBounds.LiftPoint
      SourceIndex TorusInverse.Frequency Unit where
  lowerRadius := SelectedPolarCoverage.inner
  upperRadius := SelectedPolarCoverage.outer
  nativeWidth := slots.radius
  slowBound := 2
  frequencyBound := SelectedPhaseJetBounds.phaseSize B N0
  alpha := α
  shift := -(2 * CoordinateAlgebra.A h)
  harmonics := 1
  gapBound := 0
  lower_pos := SelectedPolarCoverage.inner_pos
  width_nonneg := slots.radius_pos.le
  slow_nonneg := by norm_num
  frequency_one_le := SelectedPhaseJetBounds.one_le_phaseSize
  strip := sourceStrip
  weight := sourceWeight
  source := pressureSource s
  source_bounds := pressure_source_bounds s hs
  copies _ := pressureCopies s
  cells _ := pressureCells s
  chart _ := PositiveTimeSignedData.identitySourceChart _ (originalPressureCells s)
    SelectedPolarCoverage.inner_pos (SelectedSignedFamilySupport.pressure_support s hgeo)
    sourceStrip (pressureSource s) (fun k I ↦ ⟨I.1, (I, k)⟩)
    (pressure_amplitude_eq_source s)
    (SelectedSignedFamilySupport.pressure_source_domain s)
  chart_maps _ _ _ := fun _ hx ↦ hx.1
  carrier _ := pressureCarrier s
  support _ := SelectedSignedFamilySupport.pressure_support s hgeo
  smooth _ := SelectedSignedFamilySupport.pressure_smooth s hgeo hn
  frequencies _ := pressure_frequencies s

end NativeAssembly

section Producers

open WeightedClasses

variable (u : State LocalSignedRequest.Point)
  (H : MeanStateRegularity.PrimitiveData standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b (commonContext B) u)
  (hp : GaugeMomentBalances.MovingField standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b u.pressure)
  (α : ℝ)
  (hfixed : VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
    (commonContext B) u = u)
  (hθ : MeanClass SelectedInitialization.geometry.strip α (u.thetaResidual (commonContext B)))
  (hz : MeanClass SelectedInitialization.geometry.strip α (u.axialResidual (commonContext B)))

/-- A primitive with measured residual classes produces the full potential record. Native regularity
and native output bounds are derived. -/
noncomputable def potentialFromResiduals :
    PhysicalStageBounds.WaveData h PhysicalGraphBounds.LiftPoint
      (Fin 3 × SourceIndex) TorusInverse.Frequency (Fin 3) :=
  potentialOfNative (α := α) (nativeStates (N0 := N0) SelectedInitialization.patch u H hp)
    (SelectedSignedReferenceGeometry.singletonGeometry SelectedInitialization.patch u H hp)
    (SelectedSignedNativeRegularity.nativeRegular_from_residuals u H hp α hfixed hθ hz)
    (by
      have hb := SelectedSignedNativeBounds.source_bounds SelectedInitialization.patch u H hp
        (SelectedSignedNativeRegularity.request_jets_from_residuals
          (N0 := N0) u α H hfixed hθ hz)
      have he := hb.1
      simp only [sub_add_cancel] at he
      exact he)

/-- A primitive with measured residual classes produces the full pressure record. -/
noncomputable def pressureFromResiduals :
    PhysicalStageBounds.WaveData h PhysicalGraphBounds.LiftPoint
      SourceIndex TorusInverse.Frequency Unit :=
  pressureOfNative (α := α) (nativeStates (N0 := N0) SelectedInitialization.patch u H hp)
    (SelectedSignedReferenceGeometry.singletonGeometry SelectedInitialization.patch u H hp)
    (SelectedSignedNativeRegularity.nativeRegular_from_residuals u H hp α hfixed hθ hz)
    (by
      have hb := SelectedSignedNativeBounds.source_bounds SelectedInitialization.patch u H hp
        (SelectedSignedNativeRegularity.request_jets_from_residuals
          (N0 := N0) u α H hfixed hθ hz)
      have he := hb.2
      simp only [sub_add_cancel] at he
      exact he)

end Producers

section Cycle

variable {σ : ℝ} (x : CycleState (Label B N0))
  (R : SelectedParticularMeanGain.Result x σ)

/-- The potential record at a cycle state. The post-particular result supplies every analytic
hypothesis, and the copies use its reconstructed state and pressure primitive. -/
noncomputable def cyclePotentialData :
    PhysicalStageBounds.WaveData h PhysicalGraphBounds.LiftPoint
      (Fin 3 × SourceIndex) TorusInverse.Frequency (Fin 3) :=
  potentialFromResiduals (N0 := N0) (SelectedParticularMeanGain.postParticular x) R.primitive
    (SelectedSignedPhysicalBinding.afterParticular_pressure x R.primitive)
    (1 + σ - ChartScales.kappa) R.reconstructed R.theta R.axial

/-- The pressure record at a cycle state. -/
noncomputable def cyclePressureData :
    PhysicalStageBounds.WaveData h PhysicalGraphBounds.LiftPoint
      SourceIndex TorusInverse.Frequency Unit :=
  pressureFromResiduals (N0 := N0) (SelectedParticularMeanGain.postParticular x) R.primitive
    (SelectedSignedPhysicalBinding.afterParticular_pressure x R.primitive)
    (1 + σ - ChartScales.kappa) R.reconstructed R.theta R.axial

end Cycle

/-! ## The infinite stage sequence -/

/-- The post-particular gain at stage `j` of the cycle sequence. -/
theorem stageResult (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    SelectedParticularMeanGain.Result (SelectedCyclePreservation.state B N0 j)
      (SelectedIterationLedger.sigma j) :=
  SelectedParticularMeanGain.postParticular_gain
    (SelectedCyclePreservation.state_invariant B N0 hN j)
    (SelectedCyclePreservation.state_particularInputs B N0 hN j)
    (SelectedIterationLedger.sigma_admissible j)

/-- The signed part of the schedule. It takes no wave data, physical bound or native
output-regularity hypothesis as input. -/
noncomputable def signedInputs (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    GluedStageEstimates.SignedInputs PhysicalGraphBounds.LiftPoint SourceIndex
      TorusInverse.Frequency where
  potential j := cyclePotentialData (SelectedCyclePreservation.state B N0 j) (stageResult B N0 hN j)
  pressure j := cyclePressureData (SelectedCyclePreservation.state B N0 j) (stageResult B N0 hN j)
  potential_exponent j := by
    change 1 / 2 + SelectedIterationLedger.sigma j - ChartScales.kappa ≤
      1 + SelectedIterationLedger.sigma j - ChartScales.kappa
    linarith
  pressure_exponent _ := le_rfl
  potential_shift _ := rfl
  pressure_shift _ := rfl

/-- The potential of stage `j` agrees with the signed cycle potential before `t = 1`. -/
theorem signedInputs_potential_eq (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    EqOn ((signedInputs B N0 hN).potential j).vector
      (SelectedSignedExterior.cyclePotential (SelectedCyclePreservation.state B N0 j)
        (stageResult B N0 hN j).primitive
        (SelectedSignedPhysicalBinding.afterParticular_pressure
          (SelectedCyclePreservation.state B N0 j)
          (stageResult B N0 hN j).primitive)) preterminal :=
  fun _ hw ↦ PositiveTimeCopyFamily.vectorSum_eq _ _ _ _ hw

/-- The pressure of stage `j` agrees with the signed cycle pressure before `t = 1`. -/
theorem signedInputs_pressure_eq (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (j : ℕ) :
    EqOn ((signedInputs B N0 hN).pressure j).pressure
      (SelectedSignedExterior.cyclePressure (SelectedCyclePreservation.state B N0 j)
        (stageResult B N0 hN j).primitive
        (SelectedSignedPhysicalBinding.afterParticular_pressure
          (SelectedCyclePreservation.state B N0 j)
          (stageResult B N0 hN j).primitive)) preterminal :=
  fun _ hw ↦ congrArg Complex.re (PositiveTimeCopyFamily.sum_eq _ _ _ _ hw)

end NavierStokes.SelectedSignedWaveData
