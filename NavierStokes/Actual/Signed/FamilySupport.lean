/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Positive.TimeData

/-!
# Support and local smoothness of the assembled signed copy family

The assembled signed family keeps the singleton copy family at each active label and is zero at
omitted labels. Gating to positive lift time commutes with this assembly, so support and local
smoothness of the gated aggregate follow from the same facts for each singleton. The support
bounds use only the reference geometry of the singletons, and the smoothness bounds use only
their native regularity near copy support. The last two theorems place every nonzero ungated
amplitude at positive lift time in the source strip. These are the support conditions of
Proposition 7.5 and Corollary 7.8 for the signed copies.

## Main results

* `potential_support`, `pressure_support`: support of the gated aggregate copies.
* `potential_smooth`, `pressure_smooth`: local smoothness of the gated aggregate copies.
* `potential_source_domain`, `pressure_source_domain`: nonzero ungated amplitudes at positive lift
  time lie in the source strip.
-/

open NavierStokes.SelectedSignedPhysicalBinding (Label)

noncomputable section

namespace NavierStokes.SelectedSignedFamilySupport

open Set Function Filter ProblemStatement CorrectionInitialization
open PhysicalWaveSum PhysicalCopyBounds
open CorrectionInitialization.SelectedPrimary hiding Label
open scoped Topology ContDiff

/-- Gating the zero copy family gives the zero copy family. -/
private theorem gate_zeroCopies {H : ℕ} {K : Type*} :
    PositiveTimeCopyFamily.gate
      (DependentSignedPhysicalFamily.zeroCopies : CopyFamily H K) =
        DependentSignedPhysicalFamily.zeroCopies := by
  simp only [PositiveTimeCopyFamily.gate, DependentSignedPhysicalFamily.zeroCopies, ite_self]

/-- Gating commutes with selecting the copies of one band label. -/
private theorem gate_copyAt {H : ℕ} {K : Type*}
    (f : DependentSignedPhysicalFamily.Family)
    (copies : SelectedSignedPhysicalData.NativeLabel f.active → CopyFamily H K)
    (L : BandLabel) :
    PositiveTimeCopyFamily.gate (f.copyAt copies L) =
      f.copyAt (fun l ↦ PositiveTimeCopyFamily.gate (copies l)) L := by
  classical
  by_cases hL : L ∈ f.active
  · simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_left hL]
  · simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_right hL, gate_zeroCopies]

/-- Gating commutes with assembling the per-label copy families. -/
private theorem gate_assembled {H : ℕ} {K : Type*}
    (f : DependentSignedPhysicalFamily.Family)
    (copies : SelectedSignedPhysicalData.NativeLabel f.active → CopyFamily H K) :
    PositiveTimeCopyFamily.gate (f.assembled copies) =
      f.assembled (fun L ↦ PositiveTimeCopyFamily.gate (copies L)) := by
  unfold DependentSignedPhysicalFamily.Family.assembled
  exact congrArg DependentSignedPhysicalFamily.diagonal (funext (gate_copyAt f copies))

/-- Support bounds for every gated singleton give the same bounds for the gated aggregate. -/
private theorem gated_assembled_support {H : ℕ} {K : Type*}
    (f : DependentSignedPhysicalFamily.Family)
    (copies : SelectedSignedPhysicalData.NativeLabel f.active → CopyFamily H K)
    {a b h r Z : ℝ} {gap : ℕ}
    (hs : ∀ L, LocalPhysicalCopyBounds.SupportData
      (PositiveTimeCopyFamily.gate (copies L)) a b h r Z gap) :
    LocalPhysicalCopyBounds.SupportData
      (PositiveTimeCopyFamily.gate (f.assembled copies)) a b h r Z gap := by
  rw [gate_assembled]
  exact DependentSignedPhysicalFamily.diagonalSupport _ (f.branchSupport _ hs)

/-- Smoothness bounds for every gated singleton give the same bounds for the gated aggregate. -/
private theorem gated_assembled_smooth {H : ℕ} {K : Type*}
    (f : DependentSignedPhysicalFamily.Family)
    (copies : SelectedSignedPhysicalData.NativeLabel f.active → CopyFamily H K)
    {a h r : ℝ}
    (hs : ∀ L, LocalPhysicalCopyBounds.SmoothData
      (PositiveTimeCopyFamily.gate (copies L)) a h r) :
    LocalPhysicalCopyBounds.SmoothData
      (PositiveTimeCopyFamily.gate (f.assembled copies)) a h r := by
  rw [gate_assembled]
  exact DependentSignedPhysicalFamily.diagonalSmooth _ (f.branchSmooth _ hs)

variable {B N0 : ℕ}
  (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)

/-- The assembled potential copies of component `i`, gated to positive lift time. -/
noncomputable def potentialCopies (i : Fin 3) : CopyFamily 1 TorusInverse.Frequency :=
  PositiveTimeCopyFamily.gate
    ((SelectedSignedExterior.family s).potentialCopies slots outgoing.data.h_pos.le i)

/-- The assembled pressure copies, gated to positive lift time. -/
noncomputable def pressureCopies : CopyFamily 1 TorusInverse.Frequency :=
  PositiveTimeCopyFamily.gate
    ((SelectedSignedExterior.family s).pressureCopies slots outgoing.data.h_pos.le)

variable
  (hgeo : ∀ L : SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.family s).active,
    SelectedSignedPhysicalData.ReferenceGeometry slots
      ((SelectedSignedExterior.family s).singleton L))

include hgeo

/-- Support bounds for the gated potential copies: annulus `[inner, outer]`, slot radius, axial
radius `2` and gap `0`. They follow from the masks and targets of the singletons. -/
theorem potential_support (i : Fin 3) :
    LocalPhysicalCopyBounds.SupportData (potentialCopies s i)
      SelectedPolarCoverage.inner SelectedPolarCoverage.outer h slots.radius 2 0 :=
  gated_assembled_support _ _ fun L ↦
    PositiveTimeSignedData.potential_support slots outgoing.data.h_pos.le
      ((SelectedSignedExterior.family s).singleton L)
      (PositiveTimeSignedData.singletonLocalization s L) (hgeo L)
      outgoing.data.h_pos outgoing.data.h_lt_half
      (PrimaryTargetBounds.leftRadius_pos nominal)
      (PrimaryTargetBounds.rightRadius_pos nominal) i

/-- Support bounds for the gated pressure copies, with the same constants as `potential_support`. -/
theorem pressure_support :
    LocalPhysicalCopyBounds.SupportData (pressureCopies s)
      SelectedPolarCoverage.inner SelectedPolarCoverage.outer h slots.radius 2 0 :=
  gated_assembled_support _ _ fun L ↦
    PositiveTimeSignedData.pressure_support slots outgoing.data.h_pos.le
      ((SelectedSignedExterior.family s).singleton L)
      (PositiveTimeSignedData.singletonLocalization s L) (hgeo L)
      outgoing.data.h_pos outgoing.data.h_lt_half
      (PrimaryTargetBounds.leftRadius_pos nominal)
      (PrimaryTargetBounds.rightRadius_pos nominal)

variable
  (hn : ∀ L : SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.family s).active,
    SelectedSignedPhysicalData.NativeRegular slots outgoing.data.h_pos.le
      ((SelectedSignedExterior.family s).singleton L))

include hn

/-- Local smoothness of the gated potential copies. Only the native regularity of the singletons
near copy support is used. -/
theorem potential_smooth (i : Fin 3) :
    LocalPhysicalCopyBounds.SmoothData (potentialCopies s i)
      SelectedPolarCoverage.inner h slots.radius :=
  gated_assembled_smooth _ _ fun L ↦
    PositiveTimeSignedData.potentialSmooth slots outgoing.data.h_pos.le
      ((SelectedSignedExterior.family s).singleton L)
      (PositiveTimeSignedData.singletonLocalization s L) (hgeo L)
      outgoing.data.h_pos outgoing.data.h_lt_half
      (PrimaryTargetBounds.leftRadius_pos nominal)
      (PrimaryTargetBounds.rightRadius_pos nominal)
      (SelectedSignedNativeProfiles.nativeProfiles s L) (hn L) i

/-- Local smoothness of the gated pressure copies. -/
theorem pressure_smooth :
    LocalPhysicalCopyBounds.SmoothData (pressureCopies s)
      SelectedPolarCoverage.inner h slots.radius :=
  gated_assembled_smooth _ _ fun L ↦
    PositiveTimeSignedData.pressureSmooth slots outgoing.data.h_pos.le
      ((SelectedSignedExterior.family s).singleton L)
      (PositiveTimeSignedData.singletonLocalization s L) (hgeo L)
      outgoing.data.h_pos outgoing.data.h_lt_half
      (PrimaryTargetBounds.leftRadius_pos nominal)
      (PrimaryTargetBounds.rightRadius_pos nominal)
      (SelectedSignedNativeProfiles.nativeProfiles s L) (hn L)

omit hgeo hn

/-- A nonzero ungated potential amplitude at positive lift time lies in the source strip. No
geometry or output estimate is assumed. -/
theorem potential_source_domain (i : Fin 3) (k : TorusInverse.Frequency)
    (I : WaveIndex 1) (x : PhysicalGraphBounds.LiftPoint)
    (hx : x ∈ PositiveTimeCopyFamily.liftPast)
    (hne : ((SelectedSignedExterior.family s).potentialCopies
      slots outgoing.data.h_pos.le i).amplitude k I x ≠ 0) :
    x ∈ (CartesianCopySource.pullStrip SelectedPrimaryBounds.strip
      SelectedPolarCoverage.inner SelectedPolarCoverage.outer
      SelectedPolarCoverage.inner_pos).domain := by
  classical
  change ((SelectedSignedExterior.family s).copyAt
    (fun L ↦ SelectedSignedPhysicalData.potentialFamily slots outgoing.data.h_pos.le
      ((SelectedSignedExterior.family s).singleton L) i) I.1).amplitude k I x ≠ 0 at hne
  by_cases hI : I.1 ∈ (SelectedSignedExterior.family s).active
  · simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_left hI] at hne
    exact PositiveTimeSignedData.potential_source_domain slots outgoing.data.h_pos.le
      ((SelectedSignedExterior.family s).singleton ⟨I.1.val, I.1.property, hI⟩)
      (PositiveTimeSignedData.singletonLocalization s ⟨I.1.val, I.1.property, hI⟩)
      outgoing.data.h_pos outgoing.data.h_lt_half
      (PrimaryTargetBounds.leftRadius_pos nominal)
      (PrimaryTargetBounds.rightRadius_pos nominal) i k I x hx hne
  · exact (hne (by simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_right hI,
      DependentSignedPhysicalFamily.zeroCopies])).elim

/-- A nonzero ungated pressure amplitude at positive lift time lies in the source strip. -/
theorem pressure_source_domain (k : TorusInverse.Frequency)
    (I : WaveIndex 1) (x : PhysicalGraphBounds.LiftPoint)
    (hx : x ∈ PositiveTimeCopyFamily.liftPast)
    (hne : ((SelectedSignedExterior.family s).pressureCopies slots outgoing.data.h_pos.le).amplitude
      k I x ≠ 0) :
    x ∈ (CartesianCopySource.pullStrip SelectedPrimaryBounds.strip
      SelectedPolarCoverage.inner SelectedPolarCoverage.outer
      SelectedPolarCoverage.inner_pos).domain := by
  classical
  change ((SelectedSignedExterior.family s).copyAt
    (fun L ↦ SelectedSignedPhysicalData.pressureFamily slots outgoing.data.h_pos.le
      ((SelectedSignedExterior.family s).singleton L)) I.1).amplitude k I x ≠ 0 at hne
  by_cases hI : I.1 ∈ (SelectedSignedExterior.family s).active
  · simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_left hI] at hne
    exact PositiveTimeSignedData.pressure_source_domain slots outgoing.data.h_pos.le
      ((SelectedSignedExterior.family s).singleton ⟨I.1.val, I.1.property, hI⟩)
      (PositiveTimeSignedData.singletonLocalization s ⟨I.1.val, I.1.property, hI⟩)
      outgoing.data.h_pos outgoing.data.h_lt_half
      (PrimaryTargetBounds.leftRadius_pos nominal)
      (PrimaryTargetBounds.rightRadius_pos nominal) k I x hx hne
  · exact (hne (by simp only [DependentSignedPhysicalFamily.Family.copyAt, dite_eq_right hI,
      DependentSignedPhysicalFamily.zeroCopies])).elim

end NavierStokes.SelectedSignedFamilySupport
