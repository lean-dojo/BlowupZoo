/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Native.Unmasked.Bounds
import NavierStokes.Actual.Signed.Physical.Exterior

/-!
# Native-source factorization for the signed family

The singleton branches of the signed family are rebuilt here from the primitive state, the
primary choice, the request and the lattice copy, and each raw amplitude, pressure and potential
is identified with the reference copies of `SelectedSignedPhysicalBinding`. After the wave mask is
applied, each source factors as a dyadic profile times the unmasked potential or pressure of
`SelectedSignedUnmaskedBounds`. The identities keep the single Gaussian already present in the
native cutoff and add no further cutoff. They hold on the whole native coordinate space, before
any smoothness claim or own-band and harmonic gate. These are the cutoff identities behind the
exact curls of Lemma 7.7.

## Main definitions

* `states`: the native state data of a signed label.
* `branch`, `branchLabel`: the singleton branch of the signed family and its active label.

## Main results

* `cylinder_potential_factor`, `cylinder_pressure_factor`: on the cylinder, each masked source is
  the dyadic factor times the unmasked potential or pressure.
* `native_potential_factor`, `native_pressure_factor`: the same factorization in native
  coordinates, with the dyadic profile in `coordinateQ`.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.PhysicalResidualBridge (Cylinder)
open NavierStokes.SelectedSignedPhysicalBinding (Label)
open NavierStokes.CartesianCopySource (Native)

noncomputable section

namespace NavierStokes.SelectedSignedUnmaskedBinding

open Set Function Filter CorrectionState CorrectionInitialization
open scoped ContDiff Topology

/-- Native labels over the band labels of all signed labels. -/
abbrev NativeLabel (B N0 : ℕ) :=
  SelectedSignedPhysicalData.NativeLabel (SelectedSignedExterior.labels B N0)
/-- Lattice copies, indexed by torus frequencies. -/
abbrev Copy := TorusInverse.Frequency

variable {B N0 : ℕ}

/-- The full signed request on the primary strip, for the common context of band count `B`. -/
noncomputable def request (P : SignedStressPrimitive.Patch) (u : State Point) :=
  LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P (2 * SelectedPrimary.h)
    (SelectedPrimary.commonContext B) u

variable (P : SignedStressPrimitive.Patch) (u : State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedPrimary.standardRegion P.a P.b
      (SelectedPrimary.commonContext B) u)
    (hp : GaugeMomentBalances.MovingField SelectedPrimary.standardRegion P.a P.b u.pressure)

/-- The native state data of a signed label, built from the primitive state and pressure. -/
noncomputable def states (l : Label B N0) :
    (SelectedSignedPhysicalBinding.nativeViews l).StateData :=
  SelectedSignedPhysicalBinding.nativeStateData l P u H hp

/-- The singleton branch of the signed family at a native label. -/
noncomputable def branch (L : NativeLabel B N0) :=
  (SelectedSignedExterior.family (states P u H hp)).singleton L

/-- The unique active label of `branch`. -/
noncomputable def branchLabel (L : NativeLabel B N0) :
    SelectedSignedPhysicalData.NativeLabel (branch P u H hp L).active :=
  (SelectedSignedExterior.family (states P u H hp)).singletonLabel L

/-- The reference request of a branch is the reference request of its primary label. -/
private theorem branch_request (L : NativeLabel B N0) :
    ((branch P u H hp L).state (branchLabel P u H hp L)).referenceRequest =
      (SelectedSignedPhysicalBinding.nativeStateData (SelectedSignedExterior.signedLabel L)
        P u H hp).referenceRequest := by
  exact ((SelectedSignedExterior.family (states P u H hp)).singleton_referenceRequest L).trans
    (SelectedSignedExterior.family_referenceRequest (states P u H hp) L)

omit P u H hp in
/-- The physical layout of a native label agrees with the binding layout of its primary label. -/
private theorem layout_eq (L : NativeLabel B N0) :
    SelectedSignedPhysicalData.layout SelectedPrimary.slots SelectedPrimary.outgoing.data.h_pos.le
      L.val L.property 0 =
        SelectedSignedPhysicalBinding.layout (SelectedSignedExterior.signedLabel L) := by
  have he :
      SelectedSignedPhysicalBinding.spatialLabel (SelectedSignedExterior.signedLabel L) = L.val :=
    congrArg Subtype.val (SelectedSignedExterior.bandLabel_signedLabel L)
  unfold SelectedSignedPhysicalBinding.layout
  congr 1
  exact he.symm

omit P u H hp in
/-- With identity view maps the native unit pulse is the reference native unit, with no support or
nonvanishing hypothesis. -/
private theorem unit_reference (l : Label B N0) (k : Copy) (x : Cylinder) :
    SelectedPeriodizedSignedRealization.nativeUnit (SelectedSignedPhysicalBinding.primary l)
      (SelectedSignedPhysicalBinding.layout l) (SelectedSignedPhysicalBinding.nativeViews l) l.2 k
      (SelectedSignedPhysicalBinding.reference l) x =
    SelectedPeriodizedSignedRealization.referenceNativeUnit
      (SelectedSignedPhysicalBinding.primary l) (SelectedSignedPhysicalBinding.layout l) l.2
      (SelectedSignedPhysicalBinding.reference l) k x := by
  simp only [SelectedPeriodizedSignedRealization.nativeUnit,
    SelectedPeriodizedSignedRealization.referenceNativeUnit,
    SelectedSignedPhysicalBinding.nativeViews_map]

/-- The raw signed amplitude of a branch is the reference amplitude of its primary label. -/
private theorem branch_amplitude_reference (L : NativeLabel B N0) (k : Copy) (x : Cylinder) :
    SelectedSignedPhysicalData.rawSignedAmplitude SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le
      (branch P u H hp L) (branchLabel P u H hp L) k x =
    (SelectedSignedPhysicalBinding.referenceCopies (SelectedSignedExterior.signedLabel L)
      P u H hp).amplitude
      (SelectedSignedPhysicalBinding.reference (SelectedSignedExterior.signedLabel L)) k x := by
  conv_rhs =>
    change (SelectedSignedPhysicalData.dynamicCoefficients SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le (SelectedSignedPhysicalBinding.spatialLabel _)
      (SelectedSignedPhysicalBinding.four_le_spatialLabel _) 0
          (SelectedSignedPhysicalBinding.primary _)
      (SelectedSignedPhysicalBinding.nativeViews _)
      (SelectedSignedPhysicalBinding.nativeStateData _ P u H hp).referenceRequest _ k).amplitude
        (SelectedSignedPhysicalBinding.reference _) x
    rw [SelectedSignedPhysicalBinding.dynamicCoefficients_eq]
    unfold SelectedSignedPhysicalBinding.nativeCoefficients
    rw [SelectedPeriodizedSignedRealization.coefficients_amplitude_at, unit_reference]
  unfold SelectedSignedPhysicalData.rawSignedAmplitude
  rw [branch_request]
  change SelectedPeriodizedSignedRealization.referenceScalar _ _ _ L.val.1 x •
    CurlClassBounds.complexify (SelectedPeriodizedSignedRealization.referenceNativeUnit _
      (SelectedSignedPhysicalData.layout SelectedPrimary.slots
        SelectedPrimary.outgoing.data.h_pos.le
        L.val L.property 0) _ L.val.1 k x) = _
  rw [layout_eq, ← SelectedSignedExterior.signedLabel_reference L]
  rfl

/-- The raw pressure of a branch is the reference pressure of its primary label. -/
private theorem branch_pressure_reference (L : NativeLabel B N0) (k : Copy) (x : Cylinder) :
    SelectedSignedPhysicalData.rawPressure SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le
      (branch P u H hp L) (branchLabel P u H hp L) k x =
    (SelectedSignedPhysicalBinding.referenceCopies (SelectedSignedExterior.signedLabel L)
      P u H hp).pressure
      (SelectedSignedPhysicalBinding.reference (SelectedSignedExterior.signedLabel L)) k x := by
  conv_rhs =>
    change (SelectedSignedPhysicalData.dynamicCoefficients SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le (SelectedSignedPhysicalBinding.spatialLabel _)
      (SelectedSignedPhysicalBinding.four_le_spatialLabel _) 0
          (SelectedSignedPhysicalBinding.primary _)
      (SelectedSignedPhysicalBinding.nativeViews _)
      (SelectedSignedPhysicalBinding.nativeStateData _ P u H hp).referenceRequest _ k).pressure
        (SelectedSignedPhysicalBinding.reference _) x
    rw [SelectedSignedPhysicalBinding.dynamicCoefficients_eq]
    unfold SelectedSignedPhysicalBinding.nativeCoefficients
    rw [SelectedPeriodizedSignedRealization.coefficients_pressure_at, unit_reference]
  unfold SelectedSignedPhysicalData.rawPressure
  rw [branch_request]
  change SelectedPeriodizedSignedRealization.referenceScalar _ _ _ L.val.1 x •
    SelectedPeriodizedSignedRealization.homogeneousPressure _ _ _ _
      (SelectedPeriodizedSignedRealization.referenceNativeUnit _
        (SelectedSignedPhysicalData.layout SelectedPrimary.slots
          SelectedPrimary.outgoing.data.h_pos.le
          L.val L.property 0) _ L.val.1 k x) = _
  rw [layout_eq, ← SelectedSignedExterior.signedLabel_reference L]
  rfl

/-- The raw potential of a branch is the potential map applied to the reference amplitude. -/
private theorem branch_potential_reference (L : NativeLabel B N0) (k : Copy) (x : Cylinder) :
    SelectedSignedPhysicalData.rawPotential SelectedPrimary.slots
      SelectedPrimary.outgoing.data.h_pos.le
      (branch P u H hp L) (branchLabel P u H hp L) k x =
    SelectedSignedPhysicalData.potentialMap
      ((SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).base.frequency
        (SelectedSignedPhysicalBinding.reference (SelectedSignedExterior.signedLabel L)))
      ((SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).base.normal
        (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).strip
        (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).directions
        (SelectedSignedPhysicalBinding.reference (SelectedSignedExterior.signedLabel L)) x)
      ((SelectedSignedPhysicalBinding.referenceCopies (SelectedSignedExterior.signedLabel L)
        P u H hp).amplitude
        (SelectedSignedPhysicalBinding.reference (SelectedSignedExterior.signedLabel L)) k x) := by
  unfold SelectedSignedPhysicalData.rawPotential
  rw [branch_amplitude_reference]
  change CurlClassBounds.inverseCarrier
    ((SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).base.frequency
      L.val.1) •
    CurlClassBounds.normalCoefficient
      ((SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).base.normal
        (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).strip
        (SelectedSignedPhysicalBinding.primary (SelectedSignedExterior.signedLabel L)).directions
          L.val.1 x) _ = _
  rw [← SelectedSignedExterior.signedLabel_reference L]
  rfl

/-- The wave mask of a branch is the cutoff of the reference copies. -/
private theorem waveMask_reference (L : NativeLabel B N0) (k : Copy) (x : Cylinder) :
    SelectedSignedPhysicalData.waveMask SelectedPrimary.slots L.val
      ((SelectedSignedPhysicalData.geometry SelectedPrimary.slots L.val 0).coordinates k x.1.2.2) =
    (SelectedSignedPhysicalBinding.referenceCopies (SelectedSignedExterior.signedLabel L)
      P u H hp).cutoff
      (SelectedSignedPhysicalBinding.reference (SelectedSignedExterior.signedLabel L)) k x := by
  have he :
      SelectedSignedPhysicalBinding.spatialLabel (SelectedSignedExterior.signedLabel L) = L.val :=
    congrArg Subtype.val (SelectedSignedExterior.bandLabel_signedLabel L)
  rw [← he]
  simp only [SelectedSignedPhysicalBinding.referenceCopies,
    SelectedSignedPhysicalData.dynamicCopyData, SelectedSignedPhysicalBinding.nativeViews_map]
  rfl

/-- On the cylinder, the masked raw potential is the dyadic factor times the unmasked potential. The
scalar factor is removed after the one native Gaussian has been applied, and no additional cutoff is
introduced. -/
private theorem cylinder_potential_factor (L : NativeLabel B N0) (k : Copy) (x : Cylinder) :
    SelectedSignedPhysicalData.waveMask SelectedPrimary.slots L.val
      ((SelectedSignedPhysicalData.geometry SelectedPrimary.slots L.val 0).coordinates k x.1.2.2) •
      SelectedSignedPhysicalData.rawPotential SelectedPrimary.slots
        SelectedPrimary.outgoing.data.h_pos.le
        (branch P u H hp L) (branchLabel P u H hp L) k x =
    SelectedSignedUnmaskedBounds.dyadicFactor (SelectedSignedExterior.signedLabel L) k
      (SelectedSignedUnmaskedBounds.reference (SelectedSignedExterior.signedLabel L))
      (SelectedSignedPhysicalBinding.toCommonCylinder (SelectedSignedExterior.signedLabel L) x) •
      SelectedSignedUnmaskedBounds.potential (request (B := B) P u)
        (SelectedSignedExterior.signedLabel L) k
        (SelectedSignedUnmaskedBounds.reference (SelectedSignedExterior.signedLabel L))
        (SelectedSignedPhysicalBinding.toCommonCylinder
          (SelectedSignedExterior.signedLabel L) x) := by
  let l := SelectedSignedExterior.signedLabel L
  rw [branch_potential_reference P u H hp L k x, waveMask_reference P u H hp L k x]
  rw [← map_smul]
  change SelectedSignedPhysicalData.potentialMap _ _
    (((SelectedSignedPhysicalBinding.referenceCopies l P u H hp).localized k).amplitude
      (SelectedSignedPhysicalBinding.reference l) x) = _
  rw [SelectedSignedPhysicalData.potentialMap_apply,
    SelectedSignedPhysicalBinding.primary_normal_reference,
    ← SelectedSignedPhysicalBinding.localized_amplitude_reference l P u H hp k x]
  exact SelectedSignedUnmaskedBounds.potential_factor (request (B := B) P u) l k
    (SelectedSignedUnmaskedBounds.reference l) (SelectedSignedPhysicalBinding.toCommonCylinder l x)

/-- On the cylinder, the masked raw pressure is the dyadic factor times the unmasked pressure. -/
private theorem cylinder_pressure_factor (L : NativeLabel B N0) (k : Copy) (x : Cylinder) :
    SelectedSignedPhysicalData.waveMask SelectedPrimary.slots L.val
      ((SelectedSignedPhysicalData.geometry SelectedPrimary.slots L.val 0).coordinates k x.1.2.2) •
      SelectedSignedPhysicalData.rawPressure SelectedPrimary.slots
        SelectedPrimary.outgoing.data.h_pos.le
        (branch P u H hp L) (branchLabel P u H hp L) k x =
    SelectedSignedUnmaskedBounds.dyadicFactor (SelectedSignedExterior.signedLabel L) k
      (SelectedSignedUnmaskedBounds.reference (SelectedSignedExterior.signedLabel L))
      (SelectedSignedPhysicalBinding.toCommonCylinder (SelectedSignedExterior.signedLabel L) x) •
      SelectedSignedUnmaskedBounds.pressure (request (B := B) P u)
        (SelectedSignedExterior.signedLabel L) k
        (SelectedSignedUnmaskedBounds.reference (SelectedSignedExterior.signedLabel L))
        (SelectedSignedPhysicalBinding.toCommonCylinder
          (SelectedSignedExterior.signedLabel L) x) := by
  let l := SelectedSignedExterior.signedLabel L
  rw [branch_pressure_reference P u H hp L k x, waveMask_reference P u H hp L k x]
  change (((SelectedSignedPhysicalBinding.referenceCopies l P u H hp).localized k).pressure
    (SelectedSignedPhysicalBinding.reference l) x) = _
  rw [← SelectedSignedPhysicalBinding.localized_pressure_reference l P u H hp k x]
  exact SelectedSignedUnmaskedBounds.pressure_factor (request (B := B) P u) l k
    (SelectedSignedUnmaskedBounds.reference l) (SelectedSignedPhysicalBinding.toCommonCylinder l x)

/-- In native coordinates, the masked raw potential is the dyadic profile in `coordinateQ` times the
unmasked potential. -/
theorem native_potential_factor (L : NativeLabel B N0) (k : Copy) (y : Native) :
    SelectedSignedPhysicalData.waveMask SelectedPrimary.slots L.val
      ((SelectedSignedPhysicalData.geometry SelectedPrimary.slots L.val 0).coordinates k y.2.2) •
      SelectedSignedPhysicalData.rawPotential SelectedPrimary.slots
        SelectedPrimary.outgoing.data.h_pos.le (branch P u H hp L) (branchLabel P u H hp L) k
        (SelectedSignedPhysicalData.nativeCylinder y) =
    SquaredPartition.dyadicProfile
        (SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) y.2.1) •
      SelectedSignedUnmaskedBounds.potential (request (B := B) P u)
        (SelectedSignedExterior.signedLabel L) k
        (SelectedSignedUnmaskedBounds.reference (SelectedSignedExterior.signedLabel L))
        (SelectedSignedPhysicalBinding.toCommonCylinder (SelectedSignedExterior.signedLabel L)
          (SelectedSignedPhysicalData.nativeCylinder y)) := by
  have he := cylinder_potential_factor P u H hp L k (SelectedSignedPhysicalData.nativeCylinder y)
  rw [SelectedSignedUnmaskedBounds.dyadicFactor_reference] at he
  exact he

/-- In native coordinates, the masked raw pressure is the dyadic profile in `coordinateQ` times the
unmasked pressure. -/
theorem native_pressure_factor (L : NativeLabel B N0) (k : Copy) (y : Native) :
    SelectedSignedPhysicalData.waveMask SelectedPrimary.slots L.val
      ((SelectedSignedPhysicalData.geometry SelectedPrimary.slots L.val 0).coordinates k y.2.2) •
      SelectedSignedPhysicalData.rawPressure SelectedPrimary.slots
        SelectedPrimary.outgoing.data.h_pos.le (branch P u H hp L) (branchLabel P u H hp L) k
        (SelectedSignedPhysicalData.nativeCylinder y) =
    SquaredPartition.dyadicProfile
        (SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) y.2.1) •
      SelectedSignedUnmaskedBounds.pressure (request (B := B) P u)
        (SelectedSignedExterior.signedLabel L) k
        (SelectedSignedUnmaskedBounds.reference (SelectedSignedExterior.signedLabel L))
        (SelectedSignedPhysicalBinding.toCommonCylinder (SelectedSignedExterior.signedLabel L)
          (SelectedSignedPhysicalData.nativeCylinder y)) := by
  have he := cylinder_pressure_factor P u H hp L k (SelectedSignedPhysicalData.nativeCylinder y)
  rw [SelectedSignedUnmaskedBounds.dyadicFactor_reference] at he
  exact he

end NavierStokes.SelectedSignedUnmaskedBinding
