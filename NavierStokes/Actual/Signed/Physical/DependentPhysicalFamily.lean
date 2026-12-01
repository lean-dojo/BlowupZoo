/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Physical.Data

/-!
# Signed physical families with label-dependent phase domains

Each active primary label retains its own phase domain, primary data, views, and state.
Homogeneous singleton views permit reuse of the existing per-label constructors. Physical
copies are then assembled before the locally finite sum is estimated, so no maximum over
infinitely many per-label constants occurs. The assembled potential and pressure copies are the
physical pieces of the local field of §9.5 of the paper, with the curl potential of (7.38)
and the pressure of (7.13).

## Main definitions

* `Family`: signed families whose active labels carry their own phase domains.
* `Family.singleton`: one label as a homogeneous singleton family.
* `diagonal`: the copy family assembled label by label.
* `Family.potentialCopies`, `Family.pressureCopies`: the assembled potential and pressure.

## Main results

* `diagonalSupport`, `diagonalSmooth`: support and smoothness of the diagonal family.
* `Family.branchCells_cells_active`, `Family.branchCells_cells_inactive`: the branch support
  cells are the chosen cells on an active label and the zero cells on an inactive label.
* `Family.potential_amplitude_eq_source`, `Family.pressure_amplitude_eq_source`: the assembled
  amplitudes are the native sources.
-/

open NavierStokes.SelectedSignedPhysicalData (NativeLabel)

noncomputable section

namespace NavierStokes.DependentSignedPhysicalFamily

open Set Function Filter ProblemStatement PhysicalWaveSum PhysicalCopyBounds
open WeightedClasses
open scoped Topology ContDiff BigOperators

/-- Only active labels carry primary data, and their phase domains may differ. -/
structure Family where
  /-- The set of active band labels. -/
  active : Set BandLabel
  /-- The phase domain of each active label. -/
  domain : NativeLabel active → PhaseJetBounds.Domain ℕ PhaseCalculus.Slow
  /-- The primary data of each active label, on its own phase domain. -/
  primary : (L : NativeLabel active) → PhysicalSignedWave.PrimaryData (domain L)
  /-- The band views of each active label. -/
  view : (L : NativeLabel active) → (primary L).Views L.val.1
  /-- The state data of each active label. -/
  state : (L : NativeLabel active) → (view L).StateData
  /-- The choice of one of the two primary pulses for each active label. -/
  column : NativeLabel active → Fin 2

namespace Family

variable (f : Family)

/-- An active label viewed as the unique label of its singleton set. -/
noncomputable def singletonLabel (L : NativeLabel f.active) :
    NativeLabel ({(L : BandLabel)} : Set BandLabel) :=
  ⟨L.val, L.property, Set.mem_singleton _⟩

/-- Every label of the singleton set has the value of the given label. -/
theorem singleton_label_val (L : NativeLabel f.active)
    (K : NativeLabel ({(L : BandLabel)} : Set BandLabel)) : K.val = L.val :=
  congrArg Subtype.val (Set.mem_singleton_iff.mp K.mem)

/-- The view and state of the given label, transported to any label of its
singleton set. -/
noncomputable def singletonPayload (L : NativeLabel f.active)
    (K : NativeLabel ({(L : BandLabel)} : Set BandLabel)) :
    Σ V : (f.primary L).Views K.val.1, V.StateData := by
  have hband : K.val.1 = L.val.1 := congrArg Prod.fst (f.singleton_label_val L K)
  rw [hband]
  exact ⟨f.view L, f.state L⟩

/-- Reuse the old homogeneous interface for exactly one label.
There is no choice of data for an omitted label. -/
noncomputable def singleton (L : NativeLabel f.active) :
    SelectedSignedPhysicalData.SignedFamily (f.domain L) where
  active := {(L : BandLabel)}
  primary _ := f.primary L
  view K := (f.singletonPayload L K).1
  state K := (f.singletonPayload L K).2
  column _ := f.column L

/-- The singleton family has exactly the given label active. -/
@[simp] theorem singleton_active (L : NativeLabel f.active) :
    (f.singleton L).active = {(L : BandLabel)} := rfl

/-- The singleton family keeps the reference request of the given label. -/
@[simp] theorem singleton_referenceRequest (L : NativeLabel f.active) :
    ((f.singleton L).state (f.singletonLabel L)).referenceRequest =
      (f.state L).referenceRequest := by rfl

/-- Extend values by zero without extending their primary data. -/
noncomputable def valueAt {V : Type*} [Zero V]
    (value : NativeLabel f.active → V) (L : BandLabel) : V := by
  classical
  exact if hL : L ∈ f.active then value ⟨L.val, L.property, hL⟩ else 0

/-- On an active label, `valueAt` returns the given value. -/
@[simp] private theorem valueAt_active {V : Type*} [Zero V]
    (value : NativeLabel f.active → V) (L : NativeLabel f.active) :
    f.valueAt value L = value L := by
  classical
  simp only [valueAt, dite_eq_left L.mem]

/-- On an inactive label, `valueAt` returns zero. -/
theorem valueAt_inactive {V : Type*} [Zero V]
    (value : NativeLabel f.active → V) {L : BandLabel} (hL : L ∉ f.active) :
    f.valueAt value L = 0 := by
  classical
  simp only [valueAt, dite_eq_right hL]

end Family

/-! ## One physical copy family, selected label by label -/

variable {H : ℕ} {K : Type*}

/-- The copy family with zero gap, zero carrier and zero amplitude. -/
noncomputable def zeroCopies : CopyFamily H K where
  gap _ := 0
  carrier _ _ := ⟨0, 0, 0, 0, 0, fun _ ↦ 0, fun _ ↦ 0⟩
  amplitude _ _ _ := 0

/-- Empty support cells for the zero copy family. -/
noncomputable def zeroCells : SupportCells (zeroCopies : CopyFamily H K) where
  cells _ := {
    carrier := fun _ _ ↦ ∅
    closed := fun _ _ ↦ isClosed_empty
    locallyFinite := fun _ _ ↦ ⟨univ, univ_mem, by simp⟩
    unique := fun _ _ _ _ hx _ ↦ hx.elim }
  support _ _ _ hx := (hx rfl).elim

/-- The zero copy family satisfies every support condition. -/
private theorem zeroSupport {a b h r0 Z : ℝ} {Δ : ℕ} :
    LocalPhysicalCopyBounds.SupportData (zeroCopies : CopyFamily H K) a b h r0 Z Δ where
  gap_le _ := Nat.zero_le _
  gap_native _ := Nat.zero_le _
  angular_integer _ _ := ⟨0, by simp [zeroCopies]⟩
  geometry_support _ _ _ hx := (hx rfl).elim
  mask_support _ _ _ _ hx := (hx rfl).elim

/-- The zero copy family is smooth. -/
private theorem zeroSmooth {a h r0 : ℝ} :
    LocalPhysicalCopyBounds.SmoothData (zeroCopies : CopyFamily H K) a h r0 where
  amplitude _ _ _ _ _ := ⟨univ, isOpen_univ, mem_univ _, contDiffOn_const⟩
  profiles _ _ _ _ _ _ _ :=
    ⟨⟨univ, isOpen_univ, mem_univ _, contDiffOn_const⟩,
      ⟨univ, isOpen_univ, mem_univ _, contDiffOn_const⟩⟩

/-- The copy family that uses, for each band label, the copies of the family
indexed by that label. -/
noncomputable def diagonal (f : BandLabel → CopyFamily H K) : CopyFamily H K where
  gap L := (f L).gap L
  carrier k L := (f L).carrier k L
  amplitude k I := (f I.1).amplitude k I

/-- The periodized term of the diagonal family at an index. -/
@[simp] private theorem diagonal_periodized (f : BandLabel → CopyFamily H K) (a h r0 : ℝ)
    (I : WaveIndex H) :
    (diagonal f).periodized a h r0 I = (f I.1).periodized a h r0 I := rfl

/-- Support cells of the diagonal family, taken label by label. -/
noncomputable def diagonalCells (f : BandLabel → CopyFamily H K)
    (c : ∀ L, SupportCells (f L)) : SupportCells (diagonal f) where
  cells L := (c L).cells L
  support I k := (c I.1).support I k

/-- Support data pass to the diagonal family label by label. -/
theorem diagonalSupport (f : BandLabel → CopyFamily H K) {a b h r0 Z : ℝ} {Δ : ℕ}
    (s : ∀ L, LocalPhysicalCopyBounds.SupportData (f L) a b h r0 Z Δ) :
    LocalPhysicalCopyBounds.SupportData (diagonal f) a b h r0 Z Δ where
  gap_le L := (s L).gap_le L
  gap_native L := (s L).gap_native L
  angular_integer k L := (s L).angular_integer k L
  geometry_support k I := (s I.1).geometry_support k I
  mask_support k I := (s I.1).mask_support k I

/-- Smoothness data pass to the diagonal family label by label. -/
theorem diagonalSmooth (f : BandLabel → CopyFamily H K) {a h r0 : ℝ}
    (s : ∀ L, LocalPhysicalCopyBounds.SmoothData (f L) a h r0) :
    LocalPhysicalCopyBounds.SmoothData (diagonal f) a h r0 where
  amplitude k I := (s I.1).amplitude k I
  profiles k I := (s I.1).profiles k I

namespace Family

variable (f : Family)

/-- The missing labels receive zero copies, never invented primary data. -/
noncomputable def copyAt (copies : NativeLabel f.active → CopyFamily H K)
    (L : BandLabel) : CopyFamily H K := by
  classical
  exact if hL : L ∈ f.active then copies ⟨L.val, L.property, hL⟩ else zeroCopies

/-- On an active label, `copyAt` returns the given copies. -/
@[simp] theorem copyAt_active (copies : NativeLabel f.active → CopyFamily H K)
    (L : NativeLabel f.active) : f.copyAt copies L = copies L := by
  classical
  simp only [copyAt, dite_eq_left L.mem]

/-- On an inactive label, `copyAt` returns the zero copies. -/
theorem copyAt_inactive (copies : NativeLabel f.active → CopyFamily H K)
    {L : BandLabel} (hL : L ∉ f.active) :
    f.copyAt copies L = zeroCopies := by
  classical
  simp only [copyAt, dite_eq_right hL]

/-- The diagonal assembly of the per-label copies. -/
noncomputable def assembled (copies : NativeLabel f.active → CopyFamily H K) :
    CopyFamily H K := diagonal (f.copyAt copies)

/-- Support cells of `copyAt` at each band label. -/
noncomputable def branchCells (copies : NativeLabel f.active → CopyFamily H K)
    (c : ∀ L, SupportCells (copies L)) (L : BandLabel) :
    SupportCells (f.copyAt copies L) := by
  classical
  by_cases hL : L ∈ f.active
  · simp only [copyAt, dite_eq_left hL]
    exact c ⟨L.val, L.property, hL⟩
  · rw [f.copyAt_inactive copies hL]
    exact zeroCells

/-- Cells transported along an equality of copy families are unchanged. -/
private theorem cells_mpr {H : ℕ} {K : Type*} {f g : CopyFamily H K}
    (he : f = g) (c : SupportCells g) (L : BandLabel) :
    (Eq.mpr (congrArg SupportCells he) c).cells L = c.cells L := by
  cases he
  rfl

/-- The branch cells of an active label are the chosen cells of that label. -/
theorem branchCells_cells_active (f : Family)
    {H : ℕ} {K : Type*}
    (copies : SelectedSignedPhysicalData.NativeLabel f.active → CopyFamily H K)
    (c : ∀ L, SupportCells (copies L))
    (L : SelectedSignedPhysicalData.NativeLabel f.active) (M : BandLabel) :
    (f.branchCells copies c L).cells M = (c L).cells M := by
  classical
  simp only [DependentSignedPhysicalFamily.Family.branchCells, dite_eq_left L.mem]
  exact cells_mpr (f.copyAt_active copies L) (c L) M

/-- The branch cells of an inactive label are the zero cells. -/
theorem branchCells_cells_inactive (f : Family)
    {H : ℕ} {K : Type*}
    (copies : SelectedSignedPhysicalData.NativeLabel f.active → CopyFamily H K)
    (c : ∀ L, SupportCells (copies L)) (L M : BandLabel) (hL : L ∉ f.active) :
    (f.branchCells copies c L).cells M =
      (DependentSignedPhysicalFamily.zeroCells (H := H) (K := K)).cells M := by
  classical
  simp only [DependentSignedPhysicalFamily.Family.branchCells, dite_eq_right hL]
  exact cells_mpr (f.copyAt_inactive copies hL) DependentSignedPhysicalFamily.zeroCells M

/-- Support data of `copyAt` at each band label. -/
theorem branchSupport (copies : NativeLabel f.active → CopyFamily H K)
    {a b h r0 Z : ℝ} {Δ : ℕ}
    (s : ∀ L, LocalPhysicalCopyBounds.SupportData (copies L) a b h r0 Z Δ)
    (L : BandLabel) :
    LocalPhysicalCopyBounds.SupportData (f.copyAt copies L) a b h r0 Z Δ := by
  classical
  by_cases hL : L ∈ f.active
  · simp only [copyAt, dite_eq_left hL]
    exact s ⟨L.val, L.property, hL⟩
  · rw [f.copyAt_inactive copies hL]
    exact zeroSupport

/-- Smoothness data of `copyAt` at each band label. -/
theorem branchSmooth (copies : NativeLabel f.active → CopyFamily H K)
    {a h r0 : ℝ}
    (s : ∀ L, LocalPhysicalCopyBounds.SmoothData (copies L) a h r0)
    (L : BandLabel) :
    LocalPhysicalCopyBounds.SmoothData (f.copyAt copies L) a h r0 := by
  classical
  by_cases hL : L ∈ f.active
  · simp only [copyAt, dite_eq_left hL]
    exact s ⟨L.val, L.property, hL⟩
  · rw [f.copyAt_inactive copies hL]
    exact zeroSmooth

section SignedCopies

variable {D h : ℝ}
  (sys : PartitionedCovariance.SlotSystem D h
    SelectedSignedGeometry.radialVector SelectedSignedGeometry.temporalVector)
  (hh : 0 ≤ h)

/-- The exact native source belonging to a primary label. Uniform bounds
must hold jointly over this label and the native source index. -/
noncomputable def potentialSource (L : BandLabel) :
    SelectedSignedPhysicalData.SourceIndex → ℕ → CartesianCopySource.Native →
      HarmonicCalculus.ComplexVector :=
  f.valueAt (fun L ↦ SelectedSignedPhysicalData.nativePotentialSource sys hh (f.singleton L)) L

/-- The native pressure source of a primary label, zero on inactive labels. -/
noncomputable def pressureSource (L : BandLabel) :
    SelectedSignedPhysicalData.SourceIndex → ℕ → CartesianCopySource.Native → ℂ :=
  f.valueAt (fun L ↦ SelectedSignedPhysicalData.nativePressureSource sys hh (f.singleton L)) L

/-- On an active label, the potential source is the singleton native source. -/
@[simp] theorem potentialSource_active (L : NativeLabel f.active) :
    f.potentialSource sys hh L =
      SelectedSignedPhysicalData.nativePotentialSource sys hh (f.singleton L) :=
  f.valueAt_active _ L

/-- On an active label, the pressure source is the singleton native source. -/
@[simp] theorem pressureSource_active (L : NativeLabel f.active) :
    f.pressureSource sys hh L =
      SelectedSignedPhysicalData.nativePressureSource sys hh (f.singleton L) :=
  f.valueAt_active _ L

/-- The assembled potential copies of the dependent family. -/
noncomputable def potentialCopies (i : Fin 3) :
    CopyFamily 1 TorusInverse.Frequency :=
  f.assembled (fun L ↦ SelectedSignedPhysicalData.potentialFamily sys hh (f.singleton L) i)

/-- The assembled pressure copies of the dependent family. -/
noncomputable def pressureCopies : CopyFamily 1 TorusInverse.Frequency :=
  f.assembled (fun L ↦ SelectedSignedPhysicalData.pressureFamily sys hh (f.singleton L))

/-- Native Cartesian rotation and the physical factor are retained
exactly by the dependent assembly. -/
theorem potential_amplitude_eq_source (i : Fin 3) (k : TorusInverse.Frequency)
    (I : WaveIndex 1) (x : PhysicalGraphBounds.LiftPoint) :
    (f.potentialCopies sys hh i).amplitude k I x =
      (ChartScales.Q I.1.val.1 ^ (-h) : ℝ) •
        CartesianCopySource.rotatedSource (f.potentialSource sys hh I.1)
          (I, k) I.1.val.1 x i := by
  classical
  change (f.copyAt (fun L ↦ SelectedSignedPhysicalData.potentialFamily sys hh
    (f.singleton L) i) I.1).amplitude k I x = _
  by_cases hL : I.1 ∈ f.active
  · simp only [copyAt, potentialSource, valueAt, dite_eq_left hL]
    exact SelectedSignedPhysicalData.potential_amplitude_eq_source sys hh
      (f.singleton ⟨I.1.val, I.1.property, hL⟩) i k I x
  · simp [copyAt, potentialSource, valueAt, hL, zeroCopies,
      CartesianCopySource.rotatedSource]

/-- The pressure amplitude of the dependent assembly is the native pressure
source read through the cylindrical map, with the physical factor
`Q^(-2 A)`. -/
theorem pressure_amplitude_eq_source (k : TorusInverse.Frequency)
    (I : WaveIndex 1) (x : PhysicalGraphBounds.LiftPoint) :
    (f.pressureCopies sys hh).amplitude k I x =
      (ChartScales.Q I.1.val.1 ^ (-(2 * CoordinateAlgebra.A h)) : ℝ) •
        f.pressureSource sys hh I.1 (I, k) I.1.val.1 (PhysicalClassBounds.cylindricalMap x) := by
  classical
  change (f.copyAt (fun L ↦ SelectedSignedPhysicalData.pressureFamily sys hh
    (f.singleton L)) I.1).amplitude k I x = _
  by_cases hL : I.1 ∈ f.active
  · simp only [copyAt, pressureSource, valueAt, dite_eq_left hL]
    exact SelectedSignedPhysicalData.pressure_amplitude_eq_source sys hh
      (f.singleton ⟨I.1.val, I.1.property, hL⟩) k I x
  · simp [copyAt, pressureSource, valueAt, hL, zeroCopies]

/-- At an active label, the periodized potential copy is the singleton one. -/
theorem potential_periodized_active (L : NativeLabel f.active) (i : Fin 3)
    (a r0 : ℝ) :
    (f.potentialCopies sys hh i).periodized a h r0
        (SelectedSignedPhysicalData.positiveIndex L) =
      (SelectedSignedPhysicalData.potentialFamily sys hh (f.singleton L) i).periodized
        a h r0 (SelectedSignedPhysicalData.positiveIndex L) := by
  change (diagonal (f.copyAt _)).periodized _ _ _ _ = _
  rw [diagonal_periodized]
  simp only [SelectedSignedPhysicalData.positiveIndex, copyAt_active]

/-- At an active label, the periodized pressure copy is the singleton one. -/
theorem pressure_periodized_active (L : NativeLabel f.active) (a r0 : ℝ) :
    (f.pressureCopies sys hh).periodized a h r0 (SelectedSignedPhysicalData.positiveIndex L) =
      (SelectedSignedPhysicalData.pressureFamily sys hh (f.singleton L)).periodized
        a h r0 (SelectedSignedPhysicalData.positiveIndex L) := by
  change (diagonal (f.copyAt _)).periodized _ _ _ _ = _
  rw [diagonal_periodized]
  simp only [SelectedSignedPhysicalData.positiveIndex, copyAt_active]

end SignedCopies

end Family

/-! ## Sources retain their label in a dependent index -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : BandLabel → Type*}

/-- A label-dependent source family read on the dependent sum of its indices. -/
noncomputable def jointSource {V : Type*}
    (source : (L : BandLabel) → ι L → ℕ → E → V) :
    (Σ L, ι L) → ℕ → E → V := fun I ↦ source I.1 I.2

end NavierStokes.DependentSignedPhysicalFamily
