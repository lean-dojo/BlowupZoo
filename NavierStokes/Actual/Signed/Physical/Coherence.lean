/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.PotentialCoherence
import NavierStokes.Actual.Signed.Physical.Exterior
import NavierStokes.Actual.Signed.Native.Bounds.Regularity
import NavierStokes.Actual.Iteration.Physical.PrefixFields
import NavierStokes.Actual.Signed.Native.Geometry.ReferenceGeometry
import NavierStokes.Actual.Signed.Physical.Geometry
import NavierStokes.Actual.Signed.CurrentSupport
import NavierStokes.Actual.Signed.Physical.Zeros
import NavierStokes.Waves.Signed.Physical.PhysicalSumCalculus
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The canonical signed physical family and its current-band realization

The dependent signed family of `SelectedSignedExterior` keeps both signs of every primary label and
only its positive physical harmonic. Its copy sums therefore reduce to finite sums over signed
labels, and at the reference band each copy is the periodized reference output of
`SelectedPeriodizedSignedRealization`. On a native dyadic face or outside the active region the
zero mask gives zero for both the canonical field and the current cylindrical field. Inside a
current chart the dyadic ratio lies in `(1/2, 2)`, and the canonical potential and pressure agree
with the current-band cylindrical fields. The curl is taken only after this equality holds on an
open set, which identifies the curl of the canonical potential and the canonical pressure with
the signed velocity and pressure of the correction cycle. This is the chart compatibility of
Section 8.7 for the exact curls of Lemma 7.7.

## Main definitions

* `measuredStates`: the native state data of every signed label, from one primitive state and
  pressure.
* `canonicalPotential`, `canonicalPressure`: the periodized potential and pressure of a signed
  label in the canonical family.
* `cycleInput`: the state of the correction cycle after the particular step.

## Main results

* `canonical_current_values`: on a current chart the canonical fields equal the current
  cylindrical fields, and vanish for inactive labels.
* `measuredPotential_curl`, `measuredPressure_eq`: the curl of the measured potential and the
  measured pressure are the signed velocity and pressure on each chart domain.
* `cyclePotential_curl`, `cyclePressure_eq`: the same identities for a correction cycle state.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.7: the velocity `curl∗ Am` of the potential (7.38); Section 8.7: the agreement between
  charts.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.ProblemStatement (SpaceTime)
open NavierStokes.SelectedSignedCoherence (FullPoint)
open NavierStokes.SelectedSignedPhysicalBinding (Label)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.SelectedSignedPhysicalCoherence

open Set Function Filter HarmonicCalculus PhysicalWaveSum PhysicalCopyBounds
open CorrectionInitialization
open CorrectionInitialization.SelectedPrimary hiding FullPoint Label
open scoped Topology ContDiff BigOperators

variable {B N0 : ℕ}

section FiniteSums

variable {α β V : Type*} [AddCommMonoid V]

/-- A finite sum over a type equals the sum over an injective image when the summand vanishes off
the image. -/
private theorem finsum_eq_finsum_comp_of_injective (e : α → β) (he : Injective e) (f : β → V)
    (hz : ∀ b, b ∉ range e → f b = 0) :
    (∑ᶠ b, f b) = ∑ᶠ a, f (e a) := by
  rw [← finsum_mem_range he, ← finsum_mem_univ f]
  exact finsum_mem_inter_support_eq' _ _ _ fun b hb ↦
    ⟨fun _ ↦ by_contra fun h ↦ hb (hz b h), fun _ ↦ mem_univ b⟩

end FiniteSums

/-- The positive physical wave index of a signed label. -/
noncomputable def physicalIndex (l : Label B N0) : WaveIndex 1 :=
  SelectedSignedPhysicalData.positiveIndex (SelectedSignedExterior.nativeLabel l)

/-- `physicalIndex` is injective. -/
private theorem physicalIndex_injective : Injective (physicalIndex (B := B) (N0 := N0)) := by
  intro l k he
  apply SelectedSignedExterior.bandLabel_injective
  exact congrArg Prod.fst he

/-- The range of `physicalIndex` is the positive harmonic of the active labels. -/
private theorem mem_range_physicalIndex (I : WaveIndex 1) :
    I ∈ range (physicalIndex (B := B) (N0 := N0)) ↔
      I.1 ∈ SelectedSignedExterior.labels B N0 ∧ I.2.val = 1 := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨Set.mem_range_self l, rfl⟩
  · rintro ⟨⟨l, hl⟩, hj⟩
    refine ⟨l, Prod.ext hl ?_⟩
    exact Subtype.ext hj.symm

section PositiveHarmonic

variable (f : DependentSignedPhysicalFamily.Family)

/-- A potential copy amplitude vanishes off the active labels and off the positive harmonic. -/
private theorem potential_amplitude_eq_zero (i : Fin 3) (I : WaveIndex 1)
    (hbad : I.1 ∉ f.active ∨ I.2.val ≠ 1) (k : Frequency) (x : PhysicalGraphBounds.LiftPoint) :
    (f.potentialCopies slots outgoing.data.h_pos.le i).amplitude k I x = 0 := by
  classical
  change (f.copyAt (fun L ↦ SelectedSignedPhysicalData.potentialFamily slots
    outgoing.data.h_pos.le (f.singleton L) i) I.1).amplitude k I x = 0
  by_cases hI : I.1 ∈ f.active
  · rw [f.copyAt_active _
      (⟨I.1.val, I.1.property, hI⟩ : SelectedSignedPhysicalData.NativeLabel f.active)]
    have hj : I.2.val ≠ 1 := hbad.resolve_left (not_not.mpr hI)
    simp [SelectedSignedPhysicalData.potentialFamily, hj]
  · rw [f.copyAt_inactive _ hI]
    rfl

/-- A pressure copy amplitude vanishes off the active labels and off the positive harmonic. -/
private theorem pressure_amplitude_eq_zero (I : WaveIndex 1)
    (hbad : I.1 ∉ f.active ∨ I.2.val ≠ 1) (k : Frequency) (x : PhysicalGraphBounds.LiftPoint) :
    (f.pressureCopies slots outgoing.data.h_pos.le).amplitude k I x = 0 := by
  classical
  change (f.copyAt (fun L ↦ SelectedSignedPhysicalData.pressureFamily slots
    outgoing.data.h_pos.le (f.singleton L)) I.1).amplitude k I x = 0
  by_cases hI : I.1 ∈ f.active
  · rw [f.copyAt_active _
      (⟨I.1.val, I.1.property, hI⟩ : SelectedSignedPhysicalData.NativeLabel f.active)]
    have hj : I.2.val ≠ 1 := hbad.resolve_left (not_not.mpr hI)
    simp [SelectedSignedPhysicalData.pressureFamily, hj]
  · rw [f.copyAt_inactive _ hI]
    rfl

end PositiveHarmonic

section CanonicalSums

variable (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)

/-- A copy family whose amplitudes vanish off the active labels and off the positive harmonic sums
to a finite sum over signed labels of periodized copies. -/
private theorem sum_labels (C : CopyFamily 1 Frequency)
    (hC : ∀ I : WaveIndex 1, I.1 ∉ (SelectedSignedExterior.family s).active ∨ I.2.val ≠ 1 →
      ∀ k x, C.amplitude k I x = 0) (a r0 : ℝ) (w : SpaceTime) :
    C.sum a h r0 w = ∑ᶠ l : Label B N0, C.periodized a h r0 (physicalIndex l) w := by
  unfold CopyFamily.sum
  apply finsum_eq_finsum_comp_of_injective physicalIndex physicalIndex_injective
  intro I hI
  have hbad : I.1 ∉ (SelectedSignedExterior.family s).active ∨ I.2.val ≠ 1 := by
    by_cases hL : I.1 ∈ SelectedSignedExterior.labels B N0
    · exact Or.inr fun hj ↦ hI ((mem_range_physicalIndex I).mpr ⟨hL, hj⟩)
    · exact Or.inl hL
  change (∑' k, C.term a h r0 I k w) = 0
  simp only [CopyFamily.term, CopyFamily.copy, WaveFamily.term, globalWave_eq_zero (hC I hbad _ _),
    tsum_zero]

/-- The potential copy sum is a finite sum over signed labels of periodized copies. -/
private theorem potential_sum_labels (i : Fin 3) (a r0 : ℝ) (w : SpaceTime) :
    ((SelectedSignedExterior.family s).potentialCopies slots outgoing.data.h_pos.le i).sum
        a h r0 w =
      ∑ᶠ l : Label B N0,
        ((SelectedSignedExterior.family s).potentialCopies slots outgoing.data.h_pos.le
          i).periodized a h r0 (physicalIndex l) w :=
  sum_labels s _ (fun I hI k ↦ potential_amplitude_eq_zero _ i I hI k) a r0 w

/-- The pressure copy sum is a finite sum over signed labels of periodized copies. -/
private theorem pressure_sum_labels (a r0 : ℝ) (w : SpaceTime) :
    ((SelectedSignedExterior.family s).pressureCopies slots outgoing.data.h_pos.le).sum a h r0 w =
      ∑ᶠ l : Label B N0,
        ((SelectedSignedExterior.family s).pressureCopies slots outgoing.data.h_pos.le).periodized
          a h r0 (physicalIndex l) w :=
  sum_labels s _ (fun I hI k ↦ pressure_amplitude_eq_zero _ I hI k) a r0 w

end CanonicalSums

/-! ## The exact native-to-common physical graph -/

/-- At positive radius, the common graph of the reference band maps to the native point of that
band. -/
private theorem toCommon_nativeGraph (l : Label B N0) (z : SpaceTime) (hr : 0 < z.2 0) :
    SelectedSignedPhysicalBinding.toCommonCylinder l
      ((PhysicalResidualBridge.commonGraph
        (ChartScales.Q (SelectedSignedPhysicalBinding.reference l)) h
        (ChartScales.nativeIndex h (SelectedSignedPhysicalBinding.reference l))).map z) =
      SelectedSignedPotentialCoherence.nativePoint
        (SelectedSignedPhysicalBinding.reference l) z := by
  let m := SelectedSignedPhysicalBinding.reference l
  have he (Y : Plane) :
      (CommonCoverSolve.coverPower (ChartScales.nativeIndex h m - CommonWindow.index h m)).symm
        ((SlotGeometry.cover ^ ChartScales.nativeIndex h m) Y) =
          (SlotGeometry.cover ^ CommonWindow.index h m) Y := by
    apply (CommonCoverSolve.coverPower
      (ChartScales.nativeIndex h m - CommonWindow.index h m)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [← CommonCoverSolve.coverPower_apply, ← CommonCoverSolve.coverPower_apply]
    rw [← CopySolveCompatibility.coverPower_add,
      Nat.sub_add_cancel (CommonWindow.index_le_native h m)]
  simp only [SelectedSignedPotentialCoherence.nativePoint,
    PhysicalResidualBridge.commonGraph_map (ChartScales.Q_pos _) h _ hr,
    SelectedSignedPhysicalBinding.toCommonCylinder_apply, PhysicalResidualTZ.swapCylinder_apply]
  exact congrArg (fun Y ↦ ((ChartScales.Q m ^ (-(1 / 2 : ℝ)) * z.2 0,
    (((1 - z.1) / ChartScales.Q m, ChartScales.Q m ^ (-CoordinateAlgebra.D h) * z.2 2), Y)), z.2 1))
      (he _)

section ReferenceAlgebra

variable (l : Label B N0) (P : SignedStressPrimitive.Patch) (u : CorrectionState.State Point)
  (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
  (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure)

/-- The cutoff of the reference copies is the wave mask in the chart coordinates of the copy. -/
private theorem reference_cutoff_formula (k : Frequency) (x : FullPoint) :
    (SelectedSignedPhysicalBinding.referenceCopies l P u H hp).cutoff
        (SelectedSignedPhysicalBinding.reference l) k x =
      SelectedSignedPhysicalData.waveMask slots (SelectedSignedPhysicalBinding.spatialLabel l)
        ((SelectedSignedPhysicalData.geometry slots
          (SelectedSignedPhysicalBinding.spatialLabel l) 0).coordinates k x.1.2.2) := by
  simp only [SelectedSignedPhysicalBinding.referenceCopies,
    SelectedSignedPhysicalData.dynamicCopyData, SelectedSignedPhysicalBinding.nativeViews_map]
  rfl

/-- The common reference amplitude is the raw periodized output. -/
private theorem reference_raw_amplitude (x : FullPoint) :
    (SelectedSignedPhysicalBinding.referenceCopies l P u H hp).common.amplitude
        (SelectedSignedPhysicalBinding.reference l) x =
      (SelectedPeriodizedSignedRealization.periodizedPrimary
        (SelectedSignedPhysicalBinding.primary l) (SelectedSignedPhysicalBinding.layout l)).raw
          (SelectedSignedPhysicalBinding.nativeStateData l P u H hp).referenceRequest l.2
          (SelectedSignedPhysicalBinding.reference l) x := by
  rw [SelectedPeriodizedSignedRealization.reference_raw_eq_sum]
  change (∑' k : Frequency, _ •
    (SelectedSignedPhysicalData.dynamicCoefficients slots outgoing.data.h_pos.le
      (SelectedSignedPhysicalBinding.spatialLabel l)
          (SelectedSignedPhysicalBinding.four_le_spatialLabel l) 0
      (SelectedSignedPhysicalBinding.primary l) (SelectedSignedPhysicalBinding.nativeViews l)
      (SelectedSignedPhysicalBinding.nativeStateData l P u H hp).referenceRequest l.2 k).amplitude
        (SelectedSignedPhysicalBinding.reference l) x) = _
  apply tsum_congr
  intro k
  rw [SelectedSignedPhysicalBinding.dynamicCoefficients_eq]
  rw [SelectedSignedPhysicalBinding.nativeCoefficients,
    SelectedPeriodizedSignedRealization.coefficients_amplitude_at]
  simp only [SelectedSignedPhysicalBinding.nativeViews_map,
    SelectedPeriodizedSignedRealization.nativeUnit]
  rw [reference_cutoff_formula]
  erw [SelectedSignedPhysicalData.waveMask_eq_compact]
  rw [mul_smul]
  rfl

/-- The common reference pressure is the raw periodized pressure. -/
private theorem reference_raw_pressure (x : FullPoint) :
    (SelectedSignedPhysicalBinding.referenceCopies l P u H hp).common.pressure
        (SelectedSignedPhysicalBinding.reference l) x =
      (SelectedPeriodizedSignedRealization.periodizedPrimary
          (SelectedSignedPhysicalBinding.primary l)
          (SelectedSignedPhysicalBinding.layout l)).rawPressure
        (SelectedSignedPhysicalBinding.nativeStateData l P u H hp).referenceRequest l.2
        (SelectedSignedPhysicalBinding.reference l) x := by
  let A := SelectedSignedPhysicalBinding.primary l
  let L := SelectedSignedPhysicalBinding.layout l
  let R := (SelectedSignedPhysicalBinding.nativeStateData l P u H hp).referenceRequest
  let m := SelectedSignedPhysicalBinding.reference l
  have hs : SignedWaveUpdate.signedScalar
      (SelectedPeriodizedSignedRealization.periodizedPrimary A L).strip
      (SelectedPeriodizedSignedRealization.periodizedPrimary A L).matrix
      (SelectedPeriodizedSignedRealization.periodizedPrimary A L).target R
      (SelectedPeriodizedSignedRealization.periodizedPrimary A L).mask l.2 m x =
        L.mask m x.1.2.2 * SelectedPeriodizedSignedRealization.referenceScalar A R l.2 m x :=
    SelectedPeriodizedSignedRealization.signedScalar_mul_mask _ _ _ _ _ _ _ _ _
  symm
  change L.gaussian m x.1.2.2 •
      ((SelectedPeriodizedSignedRealization.periodizedPrimary A L).coefficients R
        l.2).pressure m x = _
  rw [PhysicalSignedWave.PrimaryData.coefficients,
    SelectedPeriodizedSignedRealization.coefficients_pressure_at, hs, mul_smul,
    ← L.gaussian_mask_sum]
  change (∑' k : Frequency, _) = ∑' k : Frequency,
    (_ : ℝ) • (SelectedSignedPhysicalData.dynamicCoefficients slots outgoing.data.h_pos.le
      (SelectedSignedPhysicalBinding.spatialLabel l)
          (SelectedSignedPhysicalBinding.four_le_spatialLabel l) 0
      A (SelectedSignedPhysicalBinding.nativeViews l) R l.2 k).pressure m x
  apply tsum_congr
  intro k
  rw [SelectedSignedPhysicalBinding.dynamicCoefficients_eq,
    SelectedSignedPhysicalBinding.nativeCoefficients,
    SelectedPeriodizedSignedRealization.coefficients_pressure_at]
  simp only [SelectedPeriodizedSignedRealization.nativeUnit,
    SelectedSignedPhysicalBinding.nativeViews_map, Complex.ofReal_re]
  rw [reference_cutoff_formula]
  change L.nativeGaussian m k x.1.2.2 • (L.nativeMask m k x.1.2.2 •
    (SelectedPeriodizedSignedRealization.referenceScalar A R l.2 m x • _)) =
      SelectedSignedPhysicalData.waveMask slots (SelectedSignedPhysicalBinding.spatialLabel l)
        ((SelectedSignedPhysicalData.geometry slots
          (SelectedSignedPhysicalBinding.spatialLabel l) 0).coordinates k x.1.2.2) • (_ : ℂ)
  by_cases hk : L.nativeMask m k x.1.2.2 = 0
  · have hk' : SelectedSignedPhysicalData.nativeMask slots
        (SelectedSignedPhysicalBinding.spatialLabel l)
        ((SelectedSignedPhysicalData.geometry slots
          (SelectedSignedPhysicalBinding.spatialLabel l) 0).coordinates k x.1.2.2) = 0 := hk
    erw [SelectedSignedPhysicalData.waveMask_eq_compact]
    simp only [hk, zero_smul, smul_zero, hk', zero_mul]
  · rw [SelectedPeriodizedSignedRealization.referenceUnit_eq_native A L _ _ _ _ hk]
    erw [SelectedSignedPhysicalData.waveMask_eq_compact]
    change L.nativeGaussian m k x.1.2.2 • (L.nativeMask m k x.1.2.2 • (_ : ℂ)) =
      (L.nativeMask m k x.1.2.2 * L.nativeGaussian m k x.1.2.2) • _
    exact (smul_comm (L.nativeGaussian m k x.1.2.2) (L.nativeMask m k x.1.2.2) _).trans
      (mul_smul (L.nativeMask m k x.1.2.2) (L.nativeGaussian m k x.1.2.2) _).symm

/-- The vector mode of the potential of the raw periodized output is the common curl potential. -/
private theorem reference_vectorMode (x : FullPoint) :
    vectorMode ((SelectedSignedPhysicalBinding.primary l).base.frequency
        (SelectedSignedPhysicalBinding.reference l))
      ((SelectedSignedPhysicalBinding.primary l).base.phase
        (SelectedSignedPhysicalBinding.reference l))
      (fun y ↦ CurlClassBounds.inverseCarrier
          ((SelectedSignedPhysicalBinding.primary l).base.frequency
            (SelectedSignedPhysicalBinding.reference l)) •
        CurlClassBounds.normalCoefficient
          ((SelectedSignedPhysicalBinding.primary l).base.normal
            (SelectedSignedPhysicalBinding.primary l).strip
            (SelectedSignedPhysicalBinding.primary l).directions
            (SelectedSignedPhysicalBinding.reference l) y)
          ((SelectedPeriodizedSignedRealization.periodizedPrimary
            (SelectedSignedPhysicalBinding.primary l) (SelectedSignedPhysicalBinding.layout l)).raw
              (SelectedSignedPhysicalBinding.nativeStateData l P u H hp).referenceRequest l.2
              (SelectedSignedPhysicalBinding.reference l) y)) x =
      (SelectedSignedPhysicalBinding.referenceCopies l P u H hp).common.curlPotential
        (SelectedSignedPhysicalBinding.primary l).strip
        (SelectedSignedPhysicalBinding.primary l).directions
        (SelectedSignedPhysicalBinding.reference l) x := by
  let C := SelectedSignedPhysicalBinding.referenceCopies l P u H hp
  let m := SelectedSignedPhysicalBinding.reference l
  have hK : C.common.frequency m = (SelectedSignedPhysicalBinding.primary l).base.frequency m :=
    congrArg (fun c ↦ c.frequency m)
      (SelectedSignedPhysicalBinding.reference_background l P u H hp)
  have hPhi : C.common.phase m = (SelectedSignedPhysicalBinding.primary l).base.phase m :=
    congrArg (fun c ↦ c.phase m) (SelectedSignedPhysicalBinding.reference_background l P u H hp)
  change _ = vectorMode (C.common.frequency m) (C.common.phase m)
    (fun y ↦ CurlClassBounds.inverseCarrier (C.common.frequency m) •
      CurlClassBounds.normalCoefficient
        (C.common.normal (SelectedSignedPhysicalBinding.primary l).strip
          (SelectedSignedPhysicalBinding.primary l).directions m y)
        (C.common.amplitude m y)) x
  rw [hK, hPhi, SelectedSignedPhysicalBinding.reference_common_normal]
  dsimp only [C, m]
  simp_rw [reference_raw_amplitude l P u H hp]

/-- The pressure mode of the raw periodized pressure is the common pressure mode. -/
private theorem reference_pressureMode (x : FullPoint) :
    mode ((SelectedSignedPhysicalBinding.primary l).base.frequency
      (SelectedSignedPhysicalBinding.reference l))
      ((SelectedSignedPhysicalBinding.primary l).base.phase
        (SelectedSignedPhysicalBinding.reference l))
      ((SelectedPeriodizedSignedRealization.periodizedPrimary
        (SelectedSignedPhysicalBinding.primary l)
          (SelectedSignedPhysicalBinding.layout l)).rawPressure
          (SelectedSignedPhysicalBinding.nativeStateData l P u H hp).referenceRequest l.2
          (SelectedSignedPhysicalBinding.reference l)) x =
      mode ((SelectedSignedPhysicalBinding.referenceCopies l P u H hp).common.frequency
          (SelectedSignedPhysicalBinding.reference l))
        ((SelectedSignedPhysicalBinding.referenceCopies l P u H hp).common.phase
          (SelectedSignedPhysicalBinding.reference l))
        ((SelectedSignedPhysicalBinding.referenceCopies l P u H hp).common.pressure
          (SelectedSignedPhysicalBinding.reference l)) x := by
  have hK : (SelectedSignedPhysicalBinding.referenceCopies l P u H hp).common.frequency
      (SelectedSignedPhysicalBinding.reference l) =
      (SelectedSignedPhysicalBinding.primary l).base.frequency
        (SelectedSignedPhysicalBinding.reference l) :=
    congrArg (fun c ↦ c.frequency (SelectedSignedPhysicalBinding.reference l))
      (SelectedSignedPhysicalBinding.reference_background l P u H hp)
  have hPhi : (SelectedSignedPhysicalBinding.referenceCopies l P u H hp).common.phase
      (SelectedSignedPhysicalBinding.reference l) =
      (SelectedSignedPhysicalBinding.primary l).base.phase
        (SelectedSignedPhysicalBinding.reference l) :=
    congrArg (fun c ↦ c.phase (SelectedSignedPhysicalBinding.reference l))
      (SelectedSignedPhysicalBinding.reference_background l P u H hp)
  unfold mode carrier
  rw [reference_raw_pressure, hK, hPhi]

end ReferenceAlgebra

/-- The native state data of every signed label, from one primitive state and pressure. -/
noncomputable def measuredStates (P : SignedStressPrimitive.Patch) (u : CorrectionState.State Point)
    (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
    (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure) :
    ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData :=
  fun l ↦ SelectedSignedPhysicalBinding.nativeStateData l P u H hp

/-- The vector mode of the singleton family of a signed label. -/
noncomputable def singletonVectorMode
    (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)
    (l : Label B N0) (x : FullPoint) : ComplexVector :=
  let f := (SelectedSignedExterior.family s).singleton (SelectedSignedExterior.nativeLabel l)
  let L := (SelectedSignedExterior.family s).singletonLabel (SelectedSignedExterior.nativeLabel l)
  vectorMode ((f.primary L).base.frequency L.val.1) ((f.primary L).base.phase L.val.1)
    (SelectedSignedPhysicalData.referencePotentialCoefficient slots outgoing.data.h_pos.le f L) x

/-- The pressure mode of the singleton family of a signed label. -/
noncomputable def singletonPressureMode
    (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)
    (l : Label B N0) (x : FullPoint) : ℂ :=
  let f := (SelectedSignedExterior.family s).singleton (SelectedSignedExterior.nativeLabel l)
  let L := (SelectedSignedExterior.family s).singletonLabel (SelectedSignedExterior.nativeLabel l)
  mode ((f.primary L).base.frequency L.val.1) ((f.primary L).base.phase L.val.1)
    ((SelectedPeriodizedSignedRealization.periodizedPrimary (f.primary L)
      (SelectedSignedPhysicalData.layout slots outgoing.data.h_pos.le L.val L.property
        0)).rawPressure
        (f.state L).referenceRequest (f.column L) L.val.1) x

section MeasuredModes

variable (l : Label B N0) (u : CorrectionState.State Point)
  (H : MeanStateRegularity.PrimitiveData standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b (commonContext B) u)
  (hp : GaugeMomentBalances.MovingField standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b u.pressure)

/-- For the measured states, the singleton vector mode is the reference vector mode. -/
private theorem singletonVectorMode_eq (x : FullPoint) :
    singletonVectorMode (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l x =
      SelectedSignedPotentialCoherence.potential l u (SelectedSignedPhysicalBinding.reference l)
        (SelectedSignedPhysicalBinding.toCommonCylinder l x) := by
  have he := (reference_vectorMode l SelectedInitialization.patch u H hp x).trans
    (SelectedSignedPhysicalBinding.curlPotential_reference l SelectedInitialization.patch u H hp x)
  apply Eq.trans ?_ he
  funext i
  dsimp only [singletonVectorMode, vectorMode, mode,
    SelectedSignedPhysicalData.referencePotentialCoefficient]
  erw [DependentSignedPhysicalFamily.Family.singleton_referenceRequest,
    SelectedSignedExterior.family_referenceRequest_nativeLabel]
  dsimp only [DependentSignedPhysicalFamily.Family.singleton]
  dsimp only [SelectedSignedExterior.family, DependentSignedPhysicalFamily.Family.singletonLabel]
  generalize_proofs
  erw [SelectedSignedExterior.signedLabel_nativeLabel]
  rfl

/-- For the measured states, the singleton pressure mode is the reference pressure mode. -/
private theorem singletonPressureMode_eq (x : FullPoint) :
    singletonPressureMode (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l x =
      SelectedSignedPotentialCoherence.pressureMode l u (SelectedSignedPhysicalBinding.reference l)
        (SelectedSignedPhysicalBinding.toCommonCylinder l x) := by
  have he : mode ((SelectedSignedPhysicalBinding.primary l).base.frequency
      (SelectedSignedPhysicalBinding.reference l))
      ((SelectedSignedPhysicalBinding.primary l).base.phase
        (SelectedSignedPhysicalBinding.reference l))
      ((SelectedPeriodizedSignedRealization.periodizedPrimary
        (SelectedSignedPhysicalBinding.primary l)
        (SelectedSignedPhysicalBinding.layout l)).rawPressure
        (SelectedSignedPhysicalBinding.nativeStateData l SelectedInitialization.patch u H
          hp).referenceRequest l.2
        (SelectedSignedPhysicalBinding.reference l)) x =
      SelectedSignedPotentialCoherence.pressureMode l u (SelectedSignedPhysicalBinding.reference l)
        (SelectedSignedPhysicalBinding.toCommonCylinder l x) := by
    rw [reference_pressureMode l SelectedInitialization.patch u H hp x]
    unfold mode carrier
    rw [← SelectedSignedPhysicalBinding.common_pressure_reference,
      SelectedSignedPhysicalBinding.reference_phase]
    rfl
  apply Eq.trans ?_ he
  dsimp only [singletonPressureMode, mode]
  erw [DependentSignedPhysicalFamily.Family.singleton_referenceRequest,
    SelectedSignedExterior.family_referenceRequest_nativeLabel]
  dsimp only [DependentSignedPhysicalFamily.Family.singleton]
  dsimp only [SelectedSignedExterior.family, DependentSignedPhysicalFamily.Family.singletonLabel]
  erw [SelectedSignedExterior.signedLabel_nativeLabel]
  rfl

end MeasuredModes

/-- The periodized potential of a signed label in the canonical family. -/
noncomputable def canonicalPotential
    (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)
    (l : Label B N0) (w : SpaceTime) : ComplexVector := fun i ↦
  ((SelectedSignedExterior.family s).potentialCopies slots outgoing.data.h_pos.le i).periodized
    SelectedPolarCoverage.inner h slots.radius (physicalIndex l) w

/-- The periodized pressure of a signed label in the canonical family. -/
noncomputable def canonicalPressure
    (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)
    (l : Label B N0) (w : SpaceTime) : ℂ :=
  ((SelectedSignedExterior.family s).pressureCopies slots outgoing.data.h_pos.le).periodized
    SelectedPolarCoverage.inner h slots.radius (physicalIndex l) w

section NativeRepresentation

variable (l : Label B N0) (u : CorrectionState.State Point)
  (H : MeanStateRegularity.PrimitiveData standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b (commonContext B) u)
  (hp : GaugeMomentBalances.MovingField standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b u.pressure)

/-- In a polar chart of the annulus, the canonical potential is the native cylindrical potential. -/
private theorem canonicalPotential_native (w : SpaceTime) (j : PolarCharts.Index)
    (hw : PhysicalGraphBounds.scaledRadial (SelectedSignedPhysicalBinding.reference l) w ∈
      PhysicalGraphBounds.annulus SelectedPolarCoverage.inner SelectedPolarCoverage.outer)
    (hj : PhysicalGraphBounds.scaledRadial (SelectedSignedPhysicalBinding.reference l) w ∈
      PolarCharts.chartDomain SelectedPolarCoverage.inner j) :
    canonicalPotential (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l w =
      SelectedSignedPhysicalData.rotateCoefficient
        (PhysicalGraphBounds.scaledRadial (SelectedSignedPhysicalBinding.reference l) w)
        (SelectedSignedPotentialCoherence.cylindricalPotential l u
          (SelectedSignedPhysicalBinding.reference l)
          (PhysicalCurlCovariance.polarCoordinates
            (SelectedSignedPhysicalGeometry.chartRadius SelectedPolarCoverage.inner
              (SelectedSignedPhysicalBinding.reference l)) j w)) := by
  let s := measuredStates (N0 := N0) SelectedInitialization.patch u H hp
  let f := SelectedSignedExterior.family s
  let L := f.singletonLabel (SelectedSignedExterior.nativeLabel l)
  let G := SelectedSignedReferenceGeometry.singletonGeometry SelectedInitialization.patch u H hp
    (SelectedSignedExterior.nativeLabel l)
  have hr := (SelectedSignedPhysicalData.polarCoordinates_valid
    (SelectedSignedPhysicalGeometry.chartRadius_pos SelectedPolarCoverage.inner_pos
      (SelectedSignedPhysicalBinding.reference l)) j
        (SelectedSignedPhysicalGeometry.physical_chart_mem _ j hj)).1
  ext i
  change (f.potentialCopies slots outgoing.data.h_pos.le i).periodized _ _ _
    (SelectedSignedPhysicalData.positiveIndex (SelectedSignedExterior.nativeLabel l)) w = _
  erw [DependentSignedPhysicalFamily.Family.potential_periodized_active]
  change (SelectedSignedPhysicalData.potentialFamily slots outgoing.data.h_pos.le
    (f.singleton (SelectedSignedExterior.nativeLabel l)) i).periodized
      SelectedPolarCoverage.inner h slots.radius (SelectedSignedPhysicalData.positiveIndex L) w = _
  rw [SelectedSignedPhysicalData.potential_periodized_of_chart slots outgoing.data.h_pos.le
    (f.singleton (SelectedSignedExterior.nativeLabel l)) G L i SelectedPolarCoverage.inner_pos
    w hw j hj]
  rw [← SelectedSignedPhysicalData.rotateCoefficient_vectorMode,
    PhysicalGraphBounds.liftXY_physicalLift]
  change (ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ^ (-h) : ℝ) •
    SelectedSignedPhysicalData.rotateCoefficient
      (PhysicalGraphBounds.scaledRadial (SelectedSignedPhysicalBinding.reference l) w)
      (singletonVectorMode (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l
        (SelectedSignedPhysicalData.cylinderAt SelectedPolarCoverage.inner j
          (PhysicalGraphBounds.physicalLift h (SelectedSignedPhysicalBinding.reference l) w))) i = _
  rw [singletonVectorMode_eq l u H hp,
    SelectedSignedPhysicalGeometry.cylinderAt_physical_chart h _ SelectedPolarCoverage.inner_pos
      j hj,
    toCommon_nativeGraph l _ hr]
  change _ = SelectedSignedPhysicalData.rotateCoefficient _
    ((ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ^ (-h) : ℝ) • _) i
  rw [SelectedSignedPhysicalData.rotateCoefficient_real_smul]
  rfl

/-- In a polar chart of the annulus, the canonical pressure is the native cylindrical pressure. -/
private theorem canonicalPressure_native (w : SpaceTime) (j : PolarCharts.Index)
    (hw : PhysicalGraphBounds.scaledRadial (SelectedSignedPhysicalBinding.reference l) w ∈
      PhysicalGraphBounds.annulus SelectedPolarCoverage.inner SelectedPolarCoverage.outer)
    (hj : PhysicalGraphBounds.scaledRadial (SelectedSignedPhysicalBinding.reference l) w ∈
      PolarCharts.chartDomain SelectedPolarCoverage.inner j) :
    canonicalPressure (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l w =
      SelectedSignedPotentialCoherence.cylindricalPressureMode l u
        (SelectedSignedPhysicalBinding.reference l)
        (PhysicalCurlCovariance.polarCoordinates
          (SelectedSignedPhysicalGeometry.chartRadius SelectedPolarCoverage.inner
            (SelectedSignedPhysicalBinding.reference l)) j w) := by
  let s := measuredStates (N0 := N0) SelectedInitialization.patch u H hp
  let f := SelectedSignedExterior.family s
  let L := f.singletonLabel (SelectedSignedExterior.nativeLabel l)
  let G := SelectedSignedReferenceGeometry.singletonGeometry SelectedInitialization.patch u H hp
    (SelectedSignedExterior.nativeLabel l)
  have hr := (SelectedSignedPhysicalData.polarCoordinates_valid
    (SelectedSignedPhysicalGeometry.chartRadius_pos SelectedPolarCoverage.inner_pos
      (SelectedSignedPhysicalBinding.reference l)) j
        (SelectedSignedPhysicalGeometry.physical_chart_mem _ j hj)).1
  change (f.pressureCopies slots outgoing.data.h_pos.le).periodized _ _ _
    (SelectedSignedPhysicalData.positiveIndex (SelectedSignedExterior.nativeLabel l)) w = _
  erw [DependentSignedPhysicalFamily.Family.pressure_periodized_active]
  change (SelectedSignedPhysicalData.pressureFamily slots outgoing.data.h_pos.le
    (f.singleton (SelectedSignedExterior.nativeLabel l))).periodized
      SelectedPolarCoverage.inner h slots.radius (SelectedSignedPhysicalData.positiveIndex L) w = _
  rw [SelectedSignedPhysicalData.pressure_periodized_of_chart slots outgoing.data.h_pos.le
    (f.singleton (SelectedSignedExterior.nativeLabel l)) G L SelectedPolarCoverage.inner_pos
    w hw j hj]
  change (ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ^
      (-(2 * CoordinateAlgebra.A h)) : ℝ) •
    singletonPressureMode (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l
      (SelectedSignedPhysicalData.cylinderAt SelectedPolarCoverage.inner j
        (PhysicalGraphBounds.physicalLift h (SelectedSignedPhysicalBinding.reference l) w)) = _
  rw [singletonPressureMode_eq l u H hp,
    SelectedSignedPhysicalGeometry.cylinderAt_physical_chart h _ SelectedPolarCoverage.inner_pos
      j hj,
    toCommon_nativeGraph l _ hr]
  rfl

end NativeRepresentation

/-! ## The two zero cases, including both native dyadic faces -/

/-- Outside the active region or off the dyadic window, the canonical and current cylindrical fields
all vanish. -/
private theorem canonical_current_zero
    (s : ∀ l : Label B N0, (SelectedSignedPhysicalBinding.nativeViews l).StateData)
    (l : Label B N0) (u : CorrectionState.State Point) (n : ℕ)
    (w z : SpaceTime) (hr : 0 < z.2 0)
    (he : (z.1, CylindricalResidual.chart z.2) = w) (hw : w ∈ preterminal)
    (hbad : w ∉ SelectedSignedExterior.active ∨
      physicalQ h w / ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ∉
        Ioo (1 / 2 : ℝ) 2) :
    canonicalPotential s l w = 0 ∧ canonicalPressure s l w = 0 ∧
      SelectedSignedPotentialCoherence.cylindricalPotential l u n z = 0 ∧
      SelectedSignedPotentialCoherence.cylindricalPressureMode l u n z = 0 := by
  have hwz : (z.1, CylindricalResidual.chart z.2) ∈ preterminal := by rwa [he]
  rcases hbad with hout | hq
  · have houtz : (z.1, CylindricalResidual.chart z.2) ∉ SelectedSignedExterior.active := by rwa [he]
    refine ⟨?_, ?_, SelectedSignedPhysicalZeros.cylindrical_zero_of_exterior l u n z hr hwz houtz⟩
    · ext i
      exact SelectedSignedExterior.periodized_zero_of_amplitude _ _ _ _
        (SelectedSignedExterior.potential_gap s i _)
        fun k ↦ SelectedSignedExterior.potential_amplitude_zero s i _ k hw hout
    · exact SelectedSignedExterior.periodized_zero_of_amplitude _ _ _ _
        (SelectedSignedExterior.pressure_gap s _)
        fun k ↦ SelectedSignedExterior.pressure_amplitude_zero s _ k hw hout
  · have hqz : physicalQ h (z.1, CylindricalResidual.chart z.2) /
        ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ∉ Ioo (1 / 2 : ℝ) 2 := by rwa [he]
    refine ⟨?_, ?_, SelectedSignedPhysicalZeros.cylindrical_zero_of_nativeQ l u n z hr hwz hqz⟩
    · ext i
      exact SelectedSignedPhysicalZeros.canonical_potential_periodized_zero_of_nativeQ
        s l i SelectedPolarCoverage.inner slots.radius hw hq
    · exact SelectedSignedPhysicalZeros.canonical_pressure_periodized_zero_of_nativeQ
        s l SelectedPolarCoverage.inner slots.radius hw hq

/-- On a current Cartesian chart domain the dyadic ratio at band `n` lies in `(1/2, 2)`. -/
private theorem current_chart_ratio (n : ℕ) {qbig a : ℝ} (ha : 0 < a) (i : PolarCharts.Index)
    {w : SpaceTime} (hw : w ∈ SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) :
    physicalQ h w / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 := by
  let z := PhysicalCurlCovariance.polarCoordinates a i w
  have he : (z.1, CylindricalResidual.chart z.2) = w :=
    SelectedMeanPotentialRealization.polarCoordinates_back ha i hw.2.1
  have ht : (z.1, CylindricalResidual.chart z.2) ∈ preterminal := by rw [he]; exact hw.1.1
  have hn := SelectedSignedCurrentSupport.physicalDomain_of_source n hw.2.2
  have hq : SimilarityCoordinates.coordinateQ (2 * h)
      (SelectedSignedPotentialCoherence.nativePoint n z).1.2.1 ∈ Ioo (1 / 2 : ℝ) 2 := hn.2.2
  rw [SelectedSignedPhysicalGeometry.nativePoint_slow n 0,
    PhysicalMeanJetBounds.graph_q_eq outgoing.data.h_pos outgoing.data.h_lt_half n 0 ht, he] at hq
  exact hq

section CurrentRepresentation

variable (u : CorrectionState.State Point)
  (H : MeanStateRegularity.PrimitiveData standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b (commonContext B) u)
  (hp : GaugeMomentBalances.MovingField standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b u.pressure)
  (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
    (commonContext B) u).pressure = u.pressure)
  (HS : ∀ n m k, CommonWindow.index h n + k = CommonWindow.index h m →
    PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (GaugeStateCoherence.bandChartEquiv h n m k) (GaugeStateCoherence.bandVelocityScale h n m)
      u u n m)

include hfixed HS

/-- On a current chart domain the canonical potential and pressure have the current-band values. The
last conclusion is complex-valued, so the complex sum can be truncated before taking real parts. -/
private theorem canonical_current_values (l : Label B N0) (n : ℕ) {qbig a : ℝ}
    (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) :
    PhysicalCurlCovariance.realVector
        (canonicalPotential (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l w) =
      CurrentSignedCurl.currentPotential l u n a i w ∧
    (canonicalPressure (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l w).re =
      CurrentSignedCurl.currentPressure l u n a i w ∧
    (l ∉ activeLabels standardRegion B N0 n →
      canonicalPotential (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l w = 0 ∧
        canonicalPressure (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l w =
          0) := by
  by_cases hc : w ∈ SelectedSignedExterior.active ∧
      physicalQ h w / ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ∈ Ioo (1 / 2 : ℝ) 2
  · let m := SelectedSignedPhysicalBinding.reference l
    obtain ⟨j, hj⟩ := SelectedSignedPhysicalGeometry.chart_exists_of_ratio m hw.1.1 hc.1 hc.2
    let b := SelectedSignedPhysicalGeometry.chartRadius SelectedPolarCoverage.inner m
    let z := PhysicalCurlCovariance.polarCoordinates b j w
    have hb : 0 < b :=
      SelectedSignedPhysicalGeometry.chartRadius_pos SelectedPolarCoverage.inner_pos m
    have hwb : w ∈ SelectedMeanPotentialRealization.cartesianDomain b j :=
      SelectedSignedPhysicalGeometry.physical_chart_mem m j hj
    have hm : z ∈ SelectedSignedPotentialCoherence.physicalDomain m :=
      SelectedSignedPhysicalGeometry.scaledChart_mem_physicalDomain m
        SelectedPolarCoverage.inner_pos j hj hw.1.1 hc.2
    have hn : z ∈ SelectedSignedPotentialCoherence.physicalDomain n :=
      SelectedSignedPhysicalGeometry.polarCoordinates_mem_physicalDomain n hb j hwb hw.1.1
        (current_chart_ratio n ha i hw)
    have he := SelectedSignedPotentialCoherence.cylindrical_values_eq l u H hfixed HS n m z hn hm
    have hann := SelectedSignedPhysicalGeometry.annulus_of_ratio m hw.1.1 hc.1 hc.2
    have hv := canonicalPotential_native l u H hp w j hann hj
    have hpr := canonicalPressure_native l u H hp w j hann hj
    change canonicalPotential (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l w =
      SelectedSignedPhysicalData.rotateCoefficient (PhysicalGraphBounds.scaledRadial m w)
        (SelectedSignedPotentialCoherence.cylindricalPotential l u m z) at hv
    change canonicalPressure (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l w =
      SelectedSignedPotentialCoherence.cylindricalPressureMode l u m z at hpr
    rw [← he.1] at hv
    rw [← he.2] at hpr
    have hangle : (PolarCharts.chart SelectedPolarCoverage.inner j
        (PhysicalGraphBounds.scaledRadial m w)).2 =
          (PhysicalCurlCovariance.polarInput b j w).2 := by
      have hh := congrArg Prod.snd (SelectedSignedPhysicalGeometry.physical_chart_scale m
        SelectedPolarCoverage.inner_pos j hj)
      exact hh
    have hvr : PhysicalCurlCovariance.realVector
        (canonicalPotential (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l w) =
        CurrentSignedCurl.currentPotential l u n b j w := by
      ext r
      rw [PhysicalCurlCovariance.realVector_apply, hv,
        SelectedSignedPhysicalData.rotateCoefficient_chart_re SelectedPolarCoverage.inner_pos j hj,
        hangle]
      rfl
    have hprr :
        (canonicalPressure (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l
          w).re = CurrentSignedCurl.currentPressure l u n b j w :=
      congrArg Complex.re hpr
    refine ⟨hvr.trans (CurrentSignedCurl.currentPotential_overlap l u n hb ha j i hwb hw.2.1),
      hprr.trans (CurrentSignedCurl.currentPressure_overlap l u n hb ha j i hwb hw.2.1), ?_⟩
    intro hnot
    obtain ⟨hzv, hzp⟩ := SelectedSignedCurrentSupport.cylindrical_zero l u n hn hnot
    rw [hzv, SelectedSignedPhysicalData.rotateCoefficient_zero] at hv
    rw [hzp] at hpr
    exact ⟨hv, hpr⟩
  · have hbad : w ∉ SelectedSignedExterior.active ∨
        physicalQ h w / ChartScales.Q (SelectedSignedPhysicalBinding.reference l) ∉
          Ioo (1 / 2 : ℝ) 2 :=
      not_and_or.mp hc
    let z := PhysicalCurlCovariance.polarCoordinates a i w
    have hr : 0 < z.2 0 := (SelectedMeanPotentialRealization.polarCoordinates_valid ha i hw.2.1).1
    have hback : (z.1, CylindricalResidual.chart z.2) = w :=
      SelectedMeanPotentialRealization.polarCoordinates_back ha i hw.2.1
    obtain ⟨hv, hpr, hcv, hcp⟩ := canonical_current_zero
      (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) l u n w z hr hback hw.1.1 hbad
    dsimp only [z] at hcv hcp
    have hzero : PhysicalCurlCovariance.realVector (0 : ComplexVector) = 0 := by ext r; simp
    refine ⟨?_, ?_, fun _ ↦ ⟨hv, hpr⟩⟩
    · simp only [hv, CurrentSignedCurl.currentPotential, PhysicalCurlCovariance.cartesianPotential,
        hcv, hzero, map_zero]
    · simp only [hpr, CurrentSignedCurl.currentPressure, hcp, Complex.zero_re]

/-- On a current chart domain the measured potential is the finite signed velocity sum. -/
private theorem measuredPotential_eq_sum (v : CorrectionStep.CycleCoefficients (Label B N0))
    (hlabels : v.labels = activeLabels standardRegion B N0) (n : ℕ) {qbig a : ℝ}
    (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) :
    SelectedSignedExterior.potential
        (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) w =
      ∑ l ∈ v.labels n, CurrentSignedCurl.currentPotential l u n a i w := by
  unfold SelectedSignedExterior.potential PhysicalCopyBounds.vectorSum
  simp_rw [potential_sum_labels]
  apply SignedPhysicalSumCalculus.realCoordinate_finsum_eq_sum (v.labels n)
    (fun l ↦ canonicalPotential (measuredStates (N0 := N0) SelectedInitialization.patch u H hp)
      l w)
  · intro l hn
    have hn' : l ∉ activeLabels standardRegion B N0 n := by simpa only [hlabels] using hn
    exact ((canonical_current_values u H hp hfixed HS l n ha i hw).2.2 hn').1
  · intro l
    exact (canonical_current_values u H hp hfixed HS l n ha i hw).1

/-- On a current chart domain the measured pressure is the finite signed pressure sum. -/
private theorem measuredPressure_eq_sum (v : CorrectionStep.CycleCoefficients (Label B N0))
    (hlabels : v.labels = activeLabels standardRegion B N0) (n : ℕ) {qbig a : ℝ}
    (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) :
    SelectedSignedExterior.pressure
        (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) w =
      ∑ l ∈ v.labels n, CurrentSignedCurl.currentPressure l u n a i w := by
  unfold SelectedSignedExterior.pressure
  rw [pressure_sum_labels]
  apply SignedPhysicalSumCalculus.real_finsum_eq_sum (v.labels n)
    (fun l ↦ canonicalPressure (measuredStates (N0 := N0) SelectedInitialization.patch u H hp)
      l w)
  · intro l hn
    have hn' : l ∉ activeLabels standardRegion B N0 n := by simpa only [hlabels] using hn
    exact ((canonical_current_values u H hp hfixed HS l n ha i hw).2.2 hn').2
  · intro l
    exact (canonical_current_values u H hp hfixed HS l n ha i hw).2.1

/-- The measured potential equals the finite signed velocity sum near each point of a chart
domain. -/
private theorem measuredPotential_germ (v : CorrectionStep.CycleCoefficients (Label B N0))
    (hlabels : v.labels = activeLabels standardRegion B N0) (n : ℕ) {qbig a : ℝ}
    (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) :
    SelectedSignedExterior.potential
        (measuredStates (N0 := N0) SelectedInitialization.patch u H hp) =ᶠ[𝓝 w]
      fun z ↦ ∑ l ∈ v.labels n, CurrentSignedCurl.currentPotential l u n a i z := by
  filter_upwards [(SelectedPhysicalPrefixFields.cartesianChartDomain_open qbig n ha i).mem_nhds hw]
    with z hz
  exact measuredPotential_eq_sum u H hp hfixed HS v hlabels n ha i hz

/-- The curl of the measured potential is the signed velocity on each chart domain. -/
private theorem measuredPotential_curl (v : CorrectionStep.CycleCoefficients (Label B N0))
    (hlabels : v.labels = activeLabels standardRegion B N0) (n : ℕ) {α : ℝ}
    (hamp : ∀ l ∈ v.labels n, CurrentSignedCurl.AmplitudeBound l u α)
    {qbig a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (SpatialCurl.spatialCurl (SelectedSignedExterior.potential
        (measuredStates (N0 := N0) SelectedInitialization.patch u H hp)))
      (CyclePhysicalPrefixes.polarVelocityMap a i
        (CyclePhysicalPrefixes.velocityMap (SelectedCandidateConstruction.graph n)
          (∑ l ∈ v.labels n, ((SelectedSignedStageControls.parameters l).exactBlock
            SelectedInitialization.geometry.strip
              (SelectedSignedCoherence.request B u)).oscillation n)))
      (SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) := by
  intro w hw
  exact (SpatialCurl.spatialCurl_eq_of_eventuallyEq
    (measuredPotential_germ u H hp hfixed HS v hlabels n ha i hw)).trans
      (CurrentSignedCurl.currentPotential_sum_curl_map (v.labels n) u hamp n ha i hw)

/-- The measured pressure is the signed pressure on each chart domain. -/
private theorem measuredPressure_eq (v : CorrectionStep.CycleCoefficients (Label B N0))
    (hlabels : v.labels = activeLabels standardRegion B N0) (n : ℕ)
    {qbig a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (SelectedSignedExterior.pressure
      (measuredStates (N0 := N0) SelectedInitialization.patch u H hp))
      (CyclePhysicalPrefixes.polarPressureMap a i
        (CyclePhysicalPrefixes.pressureMap (SelectedCandidateConstruction.graph n)
          (∑ l ∈ v.labels n, ((SelectedSignedStageControls.parameters l).exactBlock
            SelectedInitialization.geometry.strip
              (SelectedSignedCoherence.request B u)).oscillatoryPressure n)))
      (SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) := by
  intro w hw
  rw [measuredPressure_eq_sum u H hp hfixed HS v hlabels n ha i hw]
  simp only [CurrentSignedCurl.currentPressure_eq, map_sum, Finset.sum_apply]

end CurrentRepresentation

/-! ## The physical fields of the correction cycle -/

/-- The state of the correction cycle after the particular step. -/
noncomputable def cycleInput (x : CorrectionStep.CycleState (Label B N0)) :
    CorrectionState.State Point :=
  (SelectedCycleParameters.fixedParameters B N0).afterParticular
    x.coefficients (commonContext B) x.state

section Cycle

variable (x : CorrectionStep.CycleState (Label B N0))
  (Hu : MeanStateRegularity.PrimitiveData standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b (commonContext B) (cycleInput x))
  (hp : GaugeMomentBalances.MovingField standardRegion SelectedInitialization.patch.a
    SelectedInitialization.patch.b (cycleInput x).pressure)
  (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
    (commonContext B) (cycleInput x)).pressure = (cycleInput x).pressure)
  (HS : ∀ n m k, CommonWindow.index h n + k = CommonWindow.index h m →
    PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (GaugeStateCoherence.bandChartEquiv h n m k) (GaugeStateCoherence.bandVelocityScale h n m)
      (cycleInput x) (cycleInput x) n m)
  (hlabels : x.coefficients.labels = activeLabels standardRegion B N0)

include hfixed HS hlabels

/-- The curl of the cycle potential is the signed velocity of the cycle on each chart domain. The
curl is taken only after the potentials agree on an open set, and the only analytic bound is on the
current common amplitude. -/
theorem cyclePotential_curl (n : ℕ) {α : ℝ}
    (hamp : ∀ l ∈ x.coefficients.labels n, CurrentSignedCurl.AmplitudeBound l (cycleInput x) α)
    {qbig a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (SpatialCurl.spatialCurl (SelectedSignedExterior.cyclePotential x Hu hp))
      (CyclePhysicalPrefixes.polarVelocityMap a i
        (CyclePhysicalPrefixes.velocityMap (SelectedCandidateConstruction.graph n)
          ((SelectedCycleParameters.fixedParameters B N0).signedVelocity
            x.coefficients (commonContext B) x.state n)))
      (SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) := by
  have hv : (∑ l ∈ x.coefficients.labels n,
      ((SelectedSignedStageControls.parameters l).exactBlock SelectedInitialization.geometry.strip
        (SelectedSignedCoherence.request B (cycleInput x))).oscillation n) =
      (SelectedCycleParameters.fixedParameters B N0).signedVelocity
        x.coefficients (commonContext B) x.state n := by
    funext z j
    simp only [Finset.sum_apply, CorrectionStep.CycleParameters.signedVelocity,
      LabelSumBounds.fieldSum]
    rfl
  have hh := measuredPotential_curl (cycleInput x) Hu hp hfixed HS x.coefficients hlabels n hamp
    (qbig := qbig) ha i
  rw [hv] at hh
  exact hh

/-- The cycle pressure is the finite signed pressure sum of the correction state on each chart
domain. -/
theorem cyclePressure_eq (n : ℕ) {qbig a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (SelectedSignedExterior.cyclePressure x Hu hp)
      (CyclePhysicalPrefixes.polarPressureMap a i
        (CyclePhysicalPrefixes.pressureMap (SelectedCandidateConstruction.graph n)
          ((SelectedCycleParameters.fixedParameters B N0).signedPressure
            x.coefficients (commonContext B) x.state n)))
      (SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) := by
  have hv : (∑ l ∈ x.coefficients.labels n,
      ((SelectedSignedStageControls.parameters l).exactBlock SelectedInitialization.geometry.strip
        (SelectedSignedCoherence.request B (cycleInput x))).oscillatoryPressure n) =
      (SelectedCycleParameters.fixedParameters B N0).signedPressure
        x.coefficients (commonContext B) x.state n := by
    funext z
    simp only [Finset.sum_apply, CorrectionStep.CycleParameters.signedPressure]
    rfl
  have hh := measuredPressure_eq (cycleInput x) Hu hp hfixed HS x.coefficients hlabels n
    (qbig := qbig) ha i
  rw [hv] at hh
  exact hh

end Cycle

end NavierStokes.SelectedSignedPhysicalCoherence
