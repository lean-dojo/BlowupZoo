/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Physical.Exterior

/-!
# Reference geometry of the signed singleton families

Each singleton family keeps the primary label, phase, native view and current-state request of the
label it came from. Reindexing the dependent payload changes only the proof of the reference-band
equality. These identities give the four fields of `SelectedSignedPhysicalData.ReferenceGeometry`
(frequency, phase, angular invariance and chart geometry). The phases are the clock phases of
Lemma 7.1 in the paper, and the charts are the dyadic charts of Section 6.1.

## Main definitions

* `singletonGeometry`: the reference geometry of a signed singleton family.
-/

open NavierStokes.SelectedSignedPhysicalBinding (Label)

noncomputable section

namespace NavierStokes.SelectedSignedReferenceGeometry

open Set Function CorrectionState CorrectionInitialization
open CorrectionInitialization.SelectedPrimary hiding Label

variable {B N0 : ℕ}

/-- A native label of a singleton family is the unique label of that family. -/
theorem singleton_index_eq (f : DependentSignedPhysicalFamily.Family)
    (L : SelectedSignedPhysicalData.NativeLabel f.active)
    (K : SelectedSignedPhysicalData.NativeLabel (f.singleton L).active) :
    K = f.singletonLabel L :=
  SelectedSignedExterior.nativeLabel_ext (f.singleton_label_val L K)

/-- The reference geometry of a singleton family, for any native state family whose requests are
angularly invariant. Angular invariance is the only state-dependent input. -/
noncomputable def singletonGeometryOfAngular
    (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)
    (ha : ∀ l, (SelectedSignedPhysicalBinding.primary l).Angular
      (s l).referenceRequest (SelectedSignedPhysicalBinding.reference l))
    (L : SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.family s).active) :
    SelectedSignedPhysicalData.ReferenceGeometry (h := h) slots
      ((SelectedSignedExterior.family s).singleton L) where
  frequency K := by
    rw [singleton_index_eq (SelectedSignedExterior.family s) L K]
    change (SelectedSignedPhysicalBinding.primary
      (SelectedSignedExterior.signedLabel L)).base.frequency L.val.1 = _
    erw [SelectedSignedPhysicalBinding.primary_frequency,
      SelectedSignedExterior.signedLabel_reference]
    rfl
  phase K := by
    rw [singleton_index_eq (SelectedSignedExterior.family s) L K]
    change (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).base.phase
      L.val.1 = _
    rw [SelectedSignedPhysicalBinding.primary_phase]
    have hl : SelectedSignedPhysicalBinding.spatialLabel
      (SelectedSignedExterior.signedLabel L) = L.val :=
      congrArg Subtype.val (SelectedSignedExterior.bandLabel_signedLabel L)
    erw [hl, SelectedSignedExterior.signedLabel_reference]
    rfl
  angular K := by
    rw [singleton_index_eq (SelectedSignedExterior.family s) L K]
    change (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).Angular
      (((SelectedSignedExterior.family s).singleton L).state
        ((SelectedSignedExterior.family s).singletonLabel L)).referenceRequest L.val.1
    erw [DependentSignedPhysicalFamily.Family.singleton_referenceRequest,
      SelectedSignedExterior.family_referenceRequest,
        ← SelectedSignedExterior.signedLabel_reference L]
    exact ha (SelectedSignedExterior.signedLabel L)
  chart K := by
    rw [singleton_index_eq (SelectedSignedExterior.family s) L K]
    change PhysicalSignedWave.ChartGeometry
      (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).base
      (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).strip
      (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).directions
      L.val.1 h (ChartScales.Q L.val.1) (ChartScales.nativeIndex h L.val.1)
    simpa only [SelectedSignedExterior.signedLabel_reference L] using
      SelectedSignedPhysicalBinding.primary_chart (SelectedSignedExterior.signedLabel L) L.val.1

/-- The reference geometry of the singleton families built from the measured request of the current
state, with the prepared primary choice. -/
noncomputable def singletonGeometry (P : SignedStressPrimitive.Patch)
    (u : State LocalSignedRequest.Point)
    (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
    (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure)
    (L : SelectedSignedPhysicalData.NativeLabel
      (SelectedSignedExterior.family (fun l : Label B N0 ↦
        SelectedSignedPhysicalBinding.nativeStateData l P u H hp)).active) :
    SelectedSignedPhysicalData.ReferenceGeometry (h := h) slots
      ((SelectedSignedExterior.family (fun l : Label B N0 ↦
        SelectedSignedPhysicalBinding.nativeStateData l P u H hp)).singleton L) :=
  singletonGeometryOfAngular _
    (fun l ↦ SelectedSignedPhysicalBinding.primaryAngular l P u H hp) L

end NavierStokes.SelectedSignedReferenceGeometry
