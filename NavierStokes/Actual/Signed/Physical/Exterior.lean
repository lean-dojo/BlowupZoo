/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Physical.Binding
import NavierStokes.Actual.Cycle.Parameters
import NavierStokes.Actual.Signed.Physical.DependentPhysicalFamily
import NavierStokes.Actual.Carrier.PolarCoverage

/-!
# Exterior support of the signed physical fields

The spatial mask and the leading target of the primary family force every signed copy to vanish
outside the fixed nominal active annulus at preterminal times. The argument keeps the normalized
radial coordinate, which is the same in every band, and does not depend on the request. All primary
labels and both signs form one dependent signed physical family (`family`), with the reference index
moved only by proof transport. Every potential and pressure copy, copy term and copy sum then
vanishes on the exterior, and the summed potential and pressure have zero germs there
(`zero_germs`). The last section specializes to the state of the correction cycle after the
particular step (`cycle_zero_germs`); the candidate assembly takes from it the shrinking support of
the signed increments and their zeros outside the active annulus.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.6: the signed amplitudes, defined on `Xa < X < Xb`, with smooth zero extension at
  the shell edges.
-/

open NavierStokes.SelectedSignedPhysicalBinding (Label)

noncomputable section

namespace NavierStokes.SelectedSignedExterior

open Set Function Filter ProblemStatement CorrectionInitialization
open PhysicalWaveSum PhysicalCopyBounds
open CorrectionInitialization.SelectedPrimary hiding Label
open scoped Topology ContDiff BigOperators

variable {B N0 : ℕ}

/-- The nominal active region of the polar coverage. -/
noncomputable def active : Set SpaceTime := SelectedPolarCoverage.active

/-! ## The normalized radial coordinate does not depend on the band -/

/-- The normalized radial coordinate of the graph point is the Cartesian chart coordinate, in every
band. -/
private theorem normalizedX_graph (n d : ℕ) {w : SpaceTime} (hw : w ∈ preterminal) :
    (BaseChartJets.normalizedCoordinates h
      (SelectedSignedPhysicalData.nativeSlow (PhysicalMeanJetBounds.graph h n d w))).2.1 =
        (SlowBorelBase.cartesianChart h w).2.1 := by
  have ht := PhysicalMeanJetBounds.graph_time_pos h n d hw
  rw [← PrimaryTargetBounds.profileRadius_sq (F := outgoing)
    (p := SelectedSignedPhysicalData.nativeSlow (PhysicalMeanJetBounds.graph h n d w)) ht]
  simpa only [PrimaryTargetBounds.profileRadius, BaseChartJets.normalizedCoordinates_eq,
    SimilarityHomogeneity.chartQ, SelectedSignedPhysicalData.nativeSlow,
    VariableGaugeMean.qLength] using
      SelectedPolarCoverage.graph_profileRadius_sq outgoing.data.h_pos
        outgoing.data.h_lt_half n d hw

/-- The slow part of the native cylinder point of the physical lift is the native slow point of the
graph map. -/
theorem physicalLift_slow (n : ℕ) (w : SpaceTime) :
    ((SelectedSignedPhysicalData.cylinderZero (PhysicalGraphBounds.physicalLift h n w)).1.1,
      (SelectedSignedPhysicalData.cylinderZero (PhysicalGraphBounds.physicalLift h n w)).1.2.1) =
        SelectedSignedPhysicalData.nativeSlow (PhysicalMeanJetBounds.graph h n 0 w) := by rfl

/-- Outside the active region at preterminal times, the primary mask or the primary target vanishes
on the physical lift. Only the primary mask and target enter, and nothing about the signed output or
the request. -/
theorem primary_mask_or_target_zero (l : Label B N0) (n m : ℕ)
    {w : SpaceTime} (hw : w ∈ preterminal) (hout : w ∉ active) :
    (SelectedSignedPhysicalBinding.primary l).mask n
        (SelectedSignedPhysicalData.cylinderZero (PhysicalGraphBounds.physicalLift h m w)) = 0 ∨
      (SelectedSignedPhysicalBinding.primary l).target n
        (SelectedSignedPhysicalData.cylinderZero (PhysicalGraphBounds.physicalLift h m w)) = 0 := by
  let p := SelectedSignedPhysicalData.nativeSlow (PhysicalMeanJetBounds.graph h m 0 w)
  have ht : 0 < p.2.2 := PhysicalMeanJetBounds.graph_time_pos h m 0 hw
  by_cases hm : spatialMask l.1 p = 0
  · left
    change spatialMask l.1 _ = 0
    rwa [physicalLift_slow]
  · right
    have hc := spatialMask_carrier l.1 ht hm
    have hr := (choice B N0).prepared.radius_pos l.1 p hc
    have hn : (BaseChartJets.normalizedCoordinates h p).2.1 ∉
        Ioo (NominalConeAssembly.activeLeft nominal) (NominalConeAssembly.activeRight nominal) := by
      intro hi
      apply hout
      change (SlowBorelBase.cartesianChart h w).2.1 ∈
        Icc (NominalConeAssembly.activeLeft nominal) (NominalConeAssembly.activeRight nominal)
      have he := normalizedX_graph m 0 hw
      change (BaseChartJets.normalizedCoordinates h p).2.1 = _ at he
      rw [← he]
      exact ⟨hi.1.le, hi.2.le⟩
    have hz := PrimaryTargetBounds.stress_zero_of_not_active modulation
      (ProfileSpectralCone.normalized_X_pos outgoing.data.h_pos outgoing.data.h_lt_half ht hr)
      (abs_le.mp (BaseChartJets.normalizedCoordinates_eta outgoing.data.h_pos
        outgoing.data.h_lt_half ht).le) hn
    have htarget : PrimaryTargetBounds.leadingTarget modulation p = 0 := by
      simp only [PrimaryTargetBounds.leadingTarget, hz, smul_zero]
    change (fun j ↦ PrimaryTargetBounds.leadingTarget modulation _ j) = 0
    rw [physicalLift_slow]
    change (fun j ↦ PrimaryTargetBounds.leadingTarget modulation p j) = 0
    simp only [htarget, WithLp.ofLp_zero, Pi.zero_apply]
    rfl

/-! ## All primary labels, with their dependent data -/

/-- The spatial band label of a signed label. -/
noncomputable def bandLabel (l : Label B N0) : BandLabel :=
  ⟨SelectedSignedPhysicalBinding.spatialLabel l, SelectedPrimaryBounds.label_large (l.2, l.1)⟩

/-- `bandLabel` is injective. -/
theorem bandLabel_injective : Injective (bandLabel (B := B) (N0 := N0)) := by
  intro l k hlk
  have he : SelectedSignedPhysicalBinding.spatialLabel l =
      SelectedSignedPhysicalBinding.spatialLabel k := congrArg Subtype.val hlk
  have hu : PrimaryGeometryAssembly.label nominal l.1 =
      PrimaryGeometryAssembly.label nominal k.1 := by
    apply Prod.ext
    · exact congrArg (fun L : SlotColoring.Label ↦ L.1) he
    · exact congrArg (fun L : SlotColoring.Label ↦ L.2.1) he
  have hfirst := PrimaryGeometryAssembly.label_injective nominal hu
  apply Prod.ext hfirst
  apply PartitionedCovariance.signedLabel_injective (PrimaryGeometryAssembly.label nominal k.1)
  simpa only [bandLabel, SelectedSignedPhysicalBinding.spatialLabel, hfirst] using he

/-- The band labels of all signed labels. -/
noncomputable def labels (B N0 : ℕ) : Set BandLabel := range (bandLabel (B := B) (N0 := N0))

/-- A signed label as a native label of the family. -/
noncomputable def nativeLabel (l : Label B N0) :
    SelectedSignedPhysicalData.NativeLabel (labels B N0) :=
  ⟨SelectedSignedPhysicalBinding.spatialLabel l, SelectedPrimaryBounds.label_large (l.2, l.1),
    Set.mem_range_self l⟩

/-- The signed label chosen for a native label. -/
noncomputable def signedLabel (L : SelectedSignedPhysicalData.NativeLabel (labels B N0)) :
    Label B N0 := Classical.choose L.mem

/-- `signedLabel` inverts `bandLabel`. -/
theorem bandLabel_signedLabel (L : SelectedSignedPhysicalData.NativeLabel (labels B N0)) :
    bandLabel (signedLabel L) = (L : BandLabel) := Classical.choose_spec L.mem

/-- `signedLabel` inverts `nativeLabel`. -/
@[simp] theorem signedLabel_nativeLabel (l : Label B N0) :
    signedLabel (nativeLabel l) = l :=
  bandLabel_injective (bandLabel_signedLabel (nativeLabel l))

/-- Native labels with the same band label are equal. -/
theorem nativeLabel_ext {S : Set BandLabel}
    {L M : SelectedSignedPhysicalData.NativeLabel S} (he : L.val = M.val) : L = M := by
  cases L
  cases M
  cases he
  rfl

/-- The reference band of `signedLabel L` is the band of `L`. -/
theorem signedLabel_reference (L : SelectedSignedPhysicalData.NativeLabel (labels B N0)) :
    SelectedSignedPhysicalBinding.reference (signedLabel L) = L.val.1 :=
  congrArg (fun L : BandLabel ↦ L.val.1) (bandLabel_signedLabel L)

/-- Transport of a view and its state data along an equality of reference bands. -/
noncomputable def rebandPayload {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow}
    {P : PhysicalSignedWave.PrimaryData U} {n m : ℕ} (he : n = m)
    (V : P.Views n) (s : V.StateData) : Σ W : P.Views m, W.StateData :=
  he ▸ ⟨V, s⟩

/-- Transport keeps the reference request. -/
private theorem rebandPayload_referenceRequest {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow}
    {P : PhysicalSignedWave.PrimaryData U} {n m : ℕ} (he : n = m)
    (V : P.Views n) (s : V.StateData) :
    (rebandPayload he V s).2.referenceRequest = s.referenceRequest := by
  cases he
  rfl

/-- The view and state of a native label, transported to its band. -/
noncomputable def payload (s : ∀ l : Label B N0,
    (SelectedSignedPhysicalBinding.nativeViews l).StateData)
    (L : SelectedSignedPhysicalData.NativeLabel (labels B N0)) :
    Σ V : (SelectedSignedPhysicalBinding.primary (signedLabel L)).Views L.val.1, V.StateData :=
  rebandPayload (signedLabel_reference L)
    (SelectedSignedPhysicalBinding.nativeViews (signedLabel L))
    (s (signedLabel L))

/-- The dependent signed physical family of all primary labels and both signs. Only proof transport
of the reference index enters the view and state fields. -/
noncomputable def family (s : ∀ l : Label B N0,
    (SelectedSignedPhysicalBinding.nativeViews l).StateData) :
    DependentSignedPhysicalFamily.Family where
  active := labels B N0
  domain L := SelectedSignedPhysicalBinding.domain (signedLabel L)
  primary L := SelectedSignedPhysicalBinding.primary (signedLabel L)
  view L := (payload s L).1
  state L := (payload s L).2
  column L := (signedLabel L).2

/-- The reference request of the family at a native label. -/
@[simp] theorem family_referenceRequest
    (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)
    (L : SelectedSignedPhysicalData.NativeLabel (labels B N0)) :
    ((family s).state L).referenceRequest = (s (signedLabel L)).referenceRequest :=
  rebandPayload_referenceRequest _ _ _

/-- The reference request of the family at `nativeLabel l` is that of `l`. -/
theorem family_referenceRequest_nativeLabel
    (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)
    (l : Label B N0) :
    ((family s).state (nativeLabel l)).referenceRequest = (s l).referenceRequest := by
  rw [family_referenceRequest, signedLabel_nativeLabel]

/-! ## Every physical copy vanishes on the exact exterior -/

section Fields

variable (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)

/-- The potential copies have no gap. -/
theorem potential_gap (i : Fin 3) (L : BandLabel) :
    ((family s).potentialCopies slots outgoing.data.h_pos.le i).gap L = 0 := by
  classical
  change ((family s).copyAt (fun L ↦ SelectedSignedPhysicalData.potentialFamily
    slots outgoing.data.h_pos.le ((family s).singleton L) i) L).gap L = 0
  by_cases hL : L ∈ (family s).active
  · simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_left hL]
    rfl
  · simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_right hL]
    rfl

/-- The pressure copies have no gap. -/
theorem pressure_gap (L : BandLabel) :
    ((family s).pressureCopies slots outgoing.data.h_pos.le).gap L = 0 := by
  classical
  change ((family s).copyAt (fun L ↦ SelectedSignedPhysicalData.pressureFamily
    slots outgoing.data.h_pos.le ((family s).singleton L)) L).gap L = 0
  by_cases hL : L ∈ (family s).active
  · simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_left hL]
    rfl
  · simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_right hL]
    rfl

/-- Every potential copy amplitude vanishes outside the active region at preterminal times. -/
theorem potential_amplitude_zero (i : Fin 3) (I : WaveIndex 1) (k : TorusInverse.Frequency)
    {w : SpaceTime} (hw : w ∈ preterminal) (hout : w ∉ active) :
    ((family s).potentialCopies slots outgoing.data.h_pos.le i).amplitude k I
      (PhysicalGraphBounds.physicalLift h I.1.val.1 w) = 0 := by
  classical
  change ((family s).copyAt (fun L ↦ SelectedSignedPhysicalData.potentialFamily
    slots outgoing.data.h_pos.le ((family s).singleton L) i) I.1).amplitude k I _ = 0
  by_cases hL : I.1 ∈ (family s).active
  · let L : SelectedSignedPhysicalData.NativeLabel (family s).active :=
      ⟨I.1.val, I.1.property, hL⟩
    change ((family s).copyAt _ (L : BandLabel)).amplitude k I _ = 0
    rw [DependentSignedPhysicalFamily.Family.copyAt_active]
    by_contra hn
    obtain ⟨hL', _, hm, ht⟩ := SelectedSignedPhysicalData.potential_amplitude_inputs
      slots outgoing.data.h_pos.le ((family s).singleton L) i k I _ hn
    rcases primary_mask_or_target_zero (signedLabel L) I.1.val.1 I.1.val.1 hw hout with hz | hz
    · exact hm hz
    · exact ht hz
  · simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_right hL]
    rfl

/-- Every pressure copy amplitude vanishes outside the active region at preterminal times. -/
theorem pressure_amplitude_zero (I : WaveIndex 1) (k : TorusInverse.Frequency)
    {w : SpaceTime} (hw : w ∈ preterminal) (hout : w ∉ active) :
    ((family s).pressureCopies slots outgoing.data.h_pos.le).amplitude k I
      (PhysicalGraphBounds.physicalLift h I.1.val.1 w) = 0 := by
  classical
  change ((family s).copyAt (fun L ↦ SelectedSignedPhysicalData.pressureFamily
    slots outgoing.data.h_pos.le ((family s).singleton L)) I.1).amplitude k I _ = 0
  by_cases hL : I.1 ∈ (family s).active
  · let L : SelectedSignedPhysicalData.NativeLabel (family s).active :=
      ⟨I.1.val, I.1.property, hL⟩
    change ((family s).copyAt _ (L : BandLabel)).amplitude k I _ = 0
    rw [DependentSignedPhysicalFamily.Family.copyAt_active]
    by_contra hn
    obtain ⟨hL', _, hm, ht⟩ := SelectedSignedPhysicalData.pressure_amplitude_inputs
      slots outgoing.data.h_pos.le ((family s).singleton L) k I _ hn
    rcases primary_mask_or_target_zero (signedLabel L) I.1.val.1 I.1.val.1 hw hout with hz | hz
    · exact hm hz
    · exact ht hz
  · simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_right hL]
    rfl

/-- A copy family with zero gap at `I` whose amplitudes of index `I` vanish on the physical lift at
`w` has vanishing periodized field at `w`. -/
theorem periodized_zero_of_amplitude (C : CopyFamily 1 TorusInverse.Frequency) (I : WaveIndex 1)
    (a r0 : ℝ) {w : SpaceTime} (hgap : C.gap I.1 = 0)
    (hC : ∀ k, C.amplitude k I (PhysicalGraphBounds.physicalLift h I.1.val.1 w) = 0) :
    C.periodized a h r0 I w = 0 := by
  refine (tsum_congr fun k ↦ globalWave_eq_zero ?_).trans tsum_zero
  change C.amplitude k I (commonLift h I.1.val.1 (C.gap I.1) w) = 0
  rw [hgap, SelectedSignedPhysicalData.commonLift_zero]
  exact hC k

/-- The summed potential of the dependent family, at the fixed physical chart radius. -/
noncomputable def potential : VelocityField :=
  PhysicalCopyBounds.vectorSum ((family s).potentialCopies slots outgoing.data.h_pos.le)
    SelectedPolarCoverage.inner h slots.radius

/-- The summed pressure of the dependent family, at the fixed physical chart radius. -/
noncomputable def pressure : PressureField :=
  fun w ↦ (((family s).pressureCopies slots outgoing.data.h_pos.le).sum
    SelectedPolarCoverage.inner h slots.radius w).re

/-- The summed potential and pressure have zero germs on the preterminal exterior. -/
private theorem zero_germs {w : SpaceTime} (hw : w ∈ preterminal) (hout : w ∉ active) :
    (potential s =ᶠ[𝓝 w] fun _ ↦ 0) ∧ (pressure s =ᶠ[𝓝 w] fun _ ↦ 0) := by
  constructor <;>
    filter_upwards [SelectedPolarCoverage.exterior_open.mem_nhds ⟨hw, hout⟩] with y ⟨hy, hyo⟩
  · have hz := fun i I ↦ periodized_zero_of_amplitude _ I SelectedPolarCoverage.inner slots.radius
      (potential_gap s i I.1) fun k ↦ potential_amplitude_zero s i I k hy hyo
    simp only [potential, PhysicalCopyBounds.vectorSum, CopyFamily.sum, hz, finsum_zero, map_zero,
      Finset.sum_const_zero]
  · have hz := fun I ↦ periodized_zero_of_amplitude _ I SelectedPolarCoverage.inner slots.radius
      (pressure_gap s I.1) fun k ↦ pressure_amplitude_zero s I k hy hyo
    simp only [pressure, CopyFamily.sum, hz, finsum_zero, Complex.zero_re]

end Fields

/-! ## The state and request of the correction cycle -/

section Cycle

variable (x : CorrectionStep.CycleState (Label B N0))
  (H : MeanStateRegularity.PrimitiveData standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b (commonContext B)
      ((SelectedCycleParameters.fixedParameters B N0).afterParticular
        x.coefficients (commonContext B) x.state))
  (hp : GaugeMomentBalances.MovingField standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b
      ((SelectedCycleParameters.fixedParameters B N0).afterParticular
        x.coefficients (commonContext B) x.state).pressure)

/-- The native state data of the cycle state after the particular step. -/
noncomputable def cycleNativeStates (l : Label B N0) :
    (SelectedSignedPhysicalBinding.nativeViews l).StateData :=
  SelectedSignedPhysicalBinding.nativeStateData l SelectedInitialization.patch
    ((SelectedCycleParameters.fixedParameters B N0).afterParticular
      x.coefficients (commonContext B) x.state) H hp

/-- The summed potential of the cycle state. -/
noncomputable def cyclePotential : VelocityField := potential (cycleNativeStates x H hp)

/-- The summed pressure of the cycle state. -/
noncomputable def cyclePressure : PressureField := pressure (cycleNativeStates x H hp)

/-- The cycle potential and pressure have zero germs on the preterminal exterior. -/
theorem cycle_zero_germs {w : SpaceTime} (hw : w ∈ preterminal) (hout : w ∉ active) :
    (cyclePotential x H hp =ᶠ[𝓝 w] fun _ ↦ 0) ∧
      (cyclePressure x H hp =ᶠ[𝓝 w] fun _ ↦ 0) :=
  zero_germs (cycleNativeStates x H hp) hw hout

end Cycle

end NavierStokes.SelectedSignedExterior
