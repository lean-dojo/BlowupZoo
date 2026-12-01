/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Physical.Exterior
import NavierStokes.Actual.Signed.Physical.OutputBounds
import NavierStokes.Actual.Signed.Native.Unmasked.Bounds
import NavierStokes.Actual.Stage.InitialData
import CAS.CEGA

/-!
# Joint native bounds for the signed physical sources

The sources here are the masked sources of the canonical dependent signed family, joined over
all active band labels. The pullback from the native cylinder to the common full strip is a
contraction on the free coordinates, so uniform classes on the full strip pull back to the
native strip with the same constants. The masked native coefficients at the reference band are
identified with the local potential and pressure of the stage copies. Joint selection puts zeros
at every omitted label, harmonic and band, and the resulting sources satisfy one uniform bound
before any outer label, harmonic, band or lattice copy is chosen. No physical derivative
estimate is assumed. These are the source bounds behind the signed amplitudes of
Proposition 7.6.

## Main definitions

* `potentialSource`, `pressureSource`: the joint masked sources over all active band labels.
* `nativeToCommon`: the pullback from the native cylinder of a label to the common full point.
* `selection`: joint selection of a family indexed by label and copy, zero elsewhere.

## Main results

* `uniform_nativeToCommon`: uniform classes on the full strip pull back to the native strip.
* `potentialSource_eq_selection`, `pressureSource_eq_selection`: the sources are selections.
* `source_uniform`: one set of constants controls every label, harmonic, band and copy.
* `source_bounds`: the physical source bounds of order `β + 1` for both joint sources.
-/

open NavierStokes.SelectedSignedPhysicalBinding (Label)
open NavierStokes.CartesianCopySource (Native)

noncomputable section

namespace NavierStokes.SelectedSignedNativeBounds

open Set Function Filter WeightedClasses LabelSumBounds CorrectionState
open CorrectionInitialization
open CorrectionInitialization.SelectedPrimary hiding Label
open scoped Topology ContDiff BigOperators

/-- Points of the common full strip. -/
abbrev Full := SelectedSignedStageControls.FullPoint
/-- Lattice copies, indexed by torus frequencies. -/
abbrev Copy := TorusInverse.Frequency
/-- Joint source indices: a band label together with a source index of that label. -/
abbrev SourceIndex := Σ (_ : PhysicalWaveSum.BandLabel), SelectedSignedPhysicalData.SourceIndex

variable {B N0 : ℕ}

section Sources

variable (P : SignedStressPrimitive.Patch) (u : State LocalSignedRequest.Point)
  (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
  (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure)

/-- The canonical dependent signed family of the primitive `H` and the moving pressure `hp`. -/
noncomputable def family : DependentSignedPhysicalFamily.Family :=
  SelectedSignedExterior.family
    (fun l : Label B N0 ↦ SelectedSignedPhysicalBinding.nativeStateData l P u H hp)

/-- The joint potential source of the canonical family. -/
noncomputable def potentialSource : SourceIndex → ℕ → Native → HarmonicCalculus.ComplexVector :=
  DependentSignedPhysicalFamily.jointSource
    ((family (N0 := N0) P u H hp).potentialSource slots outgoing.data.h_pos.le)

/-- The joint pressure source of the canonical family. -/
noncomputable def pressureSource : SourceIndex → ℕ → Native → ℂ :=
  DependentSignedPhysicalFamily.jointSource
    ((family (N0 := N0) P u H hp).pressureSource slots outgoing.data.h_pos.le)

end Sources

/-- The source weight: the square root of the native strip cutoff. -/
noncomputable def weight (_ : SourceIndex) (_ : ℕ) (y : Native) : ℝ :=
  Real.sqrt (SelectedPrimaryBounds.strip.zeta y)

/-! ## The reference pullback is a contraction on the free coordinates -/

/-- The inverse cover equivalence contracts the norm by at least a factor `3/7`. -/
theorem norm_coverEquiv_symm_le_mul (y : Plane) :
    ‖CommonCoverSolve.coverEquiv.symm y‖ ≤ (3 / 7) * ‖y‖ := by
  have hnorm : ‖CommonCoverSolve.coverEquiv.symm.toContinuousLinearMap‖ ≤ 3 / 7 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
    rintro ⟨a, b⟩ hab
    let x := CommonCoverSolve.coverEquiv.symm (a, b)
    have he : CommonCoverSolve.coverEquiv x = (a, b) :=
      CommonCoverSolve.coverEquiv.apply_symm_apply _
    rw [CommonCoverSolve.coverEquiv_apply, SlotGeometry.cover_apply] at he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have hx : x.1 = (5 * a - b) / 14 := by dsimp only at h1 h2; linarith
    have hy : x.2 = (3 * b - a) / 14 := by dsimp only at h1 h2; linarith
    have ha : a ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by
      simpa only [Real.norm_eq_abs, hab] using norm_fst_le (a, b))
    have hb : b ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by
      simpa only [Real.norm_eq_abs, hab] using norm_snd_le (a, b))
    change max |x.1| |x.2| ≤ 3 / 7
    rw [hx, hy]
    apply max_le
    · cega [enclose a in [-1, 1], b in [-1, 1]] ((5 * a - b) / 14)
    · cega [enclose a in [-1, 1], b in [-1, 1]] ((3 * b - a) / 14)
  exact (CommonCoverSolve.coverEquiv.symm.toContinuousLinearMap.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg y))

/-- Each inverse cover step gains a factor `3/7` in the norm. -/
theorem norm_coverPower_symm_le_mul (d : ℕ) (y : Plane) :
    ‖(CommonCoverSolve.coverPower d).symm y‖ ≤ (3 / 7) ^ d * ‖y‖ := by
  induction d generalizing y with
  | zero => simp only [pow_zero, one_mul]; exact le_rfl
  | succ d ih =>
      change ‖(CommonCoverSolve.coverPower d).symm (CommonCoverSolve.coverEquiv.symm y)‖ ≤ _
      calc
        _ ≤ (3 / 7) ^ d * ‖CommonCoverSolve.coverEquiv.symm y‖ := ih _
        _ ≤ (3 / 7) ^ d * ((3 / 7) * ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_coverEquiv_symm_le_mul y) (by positivity)
        _ = _ := by rw [pow_succ, mul_assoc]

/-- Every inverse cover power does not increase the norm. -/
private theorem norm_coverPower_symm_le (d : ℕ) (y : Plane) :
    ‖(CommonCoverSolve.coverPower d).symm y‖ ≤ ‖y‖ :=
  (norm_coverPower_symm_le_mul d y).trans (mul_le_of_le_one_left (norm_nonneg y)
    (pow_le_one₀ (by norm_num) (by norm_num)))

/-- The continuous linear map from the native cylinder of label `l` to the common full point. -/
noncomputable def nativeToCommon (l : Label B N0) : Native →L[ℝ] Full :=
  (SelectedSignedPhysicalBinding.toCommonCylinder l).toContinuousLinearMap.comp
    (PhysicalResidualTZ.swapCylinder.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (SignedWaveUpdate.zeroSection (D := Native)))

/-- `nativeToCommon` is the common-cylinder map of the native cylinder point. -/
private theorem nativeToCommon_eq (l : Label B N0) (y : Native) :
    nativeToCommon l y = SelectedSignedPhysicalBinding.toCommonCylinder l
      (SelectedSignedPhysicalData.nativeCylinder y) := rfl

/-- Coordinate form of `nativeToCommon`: the cover coordinate is pulled back by the inverse cover
power between the native and the common window index. -/
private theorem nativeToCommon_apply (l : Label B N0) (y : Native) :
    nativeToCommon l y = ((y.1, (y.2.1,
      (CommonCoverSolve.coverPower
        (ChartScales.nativeIndex h (SelectedSignedPhysicalBinding.reference l) -
          CommonWindow.index h (SelectedSignedPhysicalBinding.reference l))).symm y.2.2)), 0) := rfl

/-- `nativeToCommon` has operator norm at most one. -/
private theorem norm_nativeToCommon_le (l : Label B N0) : ‖nativeToCommon l‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [nativeToCommon_apply, one_mul]
  apply max_le
  · apply max_le (norm_fst_le y)
    exact max_le ((norm_fst_le y.2).trans (norm_snd_le y))
      ((norm_coverPower_symm_le _ y.2.2).trans ((norm_snd_le y.2).trans (norm_snd_le y)))
  · simpa only [norm_zero] using norm_nonneg y

/-- `nativeToCommon` maps the native strip domain into the full strip domain. -/
private theorem nativeToCommon_mem (l : Label B N0) {y : Native}
    (hy : y ∈ SelectedPrimaryBounds.strip.domain) :
    nativeToCommon l y ∈ SelectedSignedStageControls.fullStrip.domain := by
  rw [nativeToCommon_apply]
  exact hy

/-- The full-strip majorant at `nativeToCommon l y` equals the native majorant at `y`. -/
private theorem nativeToCommon_majorant (l : Label B N0) (α C : ℝ) (p n : ℕ) (y : Native) :
    majorant SelectedSignedStageControls.fullStrip
        (fun _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α C p n
        (nativeToCommon l y) =
    majorant SelectedPrimaryBounds.strip
      (fun _ x ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta x)) α C p n y := by
  rw [nativeToCommon_apply]
  rfl

/-- A uniform class on the full strip pulls back along `nativeToCommon` to a uniform class on the
native strip. -/
private theorem uniform_nativeToCommon {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {f : (Label B N0 × Copy) → ℕ → Full → E}
    (hf : UniformClass SelectedSignedStageControls.fullStrip
      (fun _ _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α f) :
    UniformClass SelectedPrimaryBounds.strip
      (fun _ _ y ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta y)) α
      (fun i n y ↦ f i n (nativeToCommon i.1 y)) := by
  refine ⟨fun _ _ _ _ ↦ Real.sqrt_nonneg _, ?_, ?_⟩
  · intro i n
    exact (hf.smooth i n).comp (nativeToCommon i.1).contDiff.contDiffOn
      (fun _ hy ↦ nativeToCommon_mem i.1 hy)
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.bounds m
    refine ⟨C, hC, p, ?_⟩
    intro i n y hy j hj
    have hc := JetBounds.norm_jet_comp_linear
      SelectedSignedStageControls.fullStrip.isOpen_domain (hf.smooth i n) (nativeToCommon i.1)
      (nativeToCommon_mem i.1 hy) j
    have hp : ‖nativeToCommon i.1‖ ^ j ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_nativeToCommon_le i.1)
    exact (hc.trans (mul_le_of_le_one_right (norm_nonneg _) hp)).trans
      ((hb i n _ (nativeToCommon_mem i.1 hy) j hj).trans_eq
        (nativeToCommon_majorant i.1 α C p n y))

/-! ## The masked native coefficients on their complete own-band strip -/

/-- The own-band local potential of the stage copies, indexed by label and copy. -/
noncomputable def ownPotential (request : ℕ → Full → Vec2) :
    (Label B N0 × Copy) → ℕ → Full → HarmonicCalculus.ComplexVector :=
  SelectedSignedUnmaskedBounds.ownField
    (fun l k n ↦ SelectedSignedOutputBounds.localPotential request l n k)

/-- The own-band local pressure of the stage copies, indexed by label and copy. -/
noncomputable def ownPressure (request : ℕ → Full → Vec2) :
    (Label B N0 × Copy) → ℕ → Full → ℂ :=
  SelectedSignedUnmaskedBounds.ownField
    (fun l k n ↦ ((SelectedSignedStageControls.copies request l).localized k).pressure n)

/-- The local potential vanishes near a point where the localized amplitude vanishes. -/
private theorem localPotential_zero_germ (request : ℕ → Full → Vec2)
    (l : Label B N0) (n : ℕ) (k : Copy) {x : Full}
    (ha : ((SelectedSignedStageControls.copies request l).localized k).amplitude n =ᶠ[𝓝 x]
      fun _ ↦ 0) :
    SelectedSignedOutputBounds.localPotential request l n k =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [ha] with y hy
  simp only [SelectedSignedOutputBounds.localPotential, hy, CurlClassBounds.normalCoefficient,
    CurlClassBounds.normalCross, map_zero, smul_zero]

/-- Uniform local jets of the request give uniform classes of order `β + 1` for the own potential
and the own pressure. -/
private theorem own_potential_pressure_uniform {β : ℝ} {request : ℕ → Full → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets SelectedSignedStageControls.fullStrip
      (fun _ _ x ↦ SelectedSignedStageControls.fullStrip.zeta x) β
      (SelectedSignedStageControls.phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    UniformClass SelectedSignedStageControls.fullStrip
      (fun _ _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) (β + 1)
      (ownPotential (B := B) (N0 := N0) request) ∧
    UniformClass SelectedSignedStageControls.fullStrip
      (fun _ _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) (β + 1)
      (ownPressure (B := B) (N0 := N0) request) := by
  have hw (l : Label B N0) n x (_ : x ∈ SelectedSignedStageControls.fullStrip.domain) :=
    mul_nonneg (Real.sqrt_nonneg (SelectedSignedStageControls.fullStrip.zeta x))
      (SelectedSignedOutputBounds.envelope_nonneg l n x)
  have hp := SelectedSignedUnmaskedBounds.ownField_uniform hw
    (SelectedSignedOutputBounds.localPotential_jets hR) (fun l k x hx ↦ by
      rcases SelectedSignedOutputBounds.phaseCell_or_localized_zero request l
        (SelectedSignedUnmaskedBounds.reference l) k hx with hc | hz
      · exact Or.inl hc
      · exact Or.inr (localPotential_zero_germ request l _ k hz.1))
  have hq := SelectedSignedUnmaskedBounds.ownField_uniform hw
    (SelectedSignedOutputBounds.localized_pressure_jets hR) (fun l k x hx ↦ by
      rcases SelectedSignedOutputBounds.phaseCell_or_localized_zero request l
        (SelectedSignedUnmaskedBounds.reference l) k hx with hc | hz
      · exact Or.inl hc
      · exact Or.inr hz.2)
  have hweight (i : Label B N0 × Copy) n x (_ : x ∈ SelectedSignedStageControls.fullStrip.domain) :
      Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) *
        SelectedSignedStageControls.envelope i.1 n x ≤
        Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x) :=
    mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (SelectedPrimaryBounds.fullEnvelope_le_one (i.1.2, i.1.1) n x)
  exact ⟨hp.mono_weight (fun _ _ _ _ ↦ Real.sqrt_nonneg _) hweight,
    hq.mono_weight (fun _ _ _ _ ↦ Real.sqrt_nonneg _) hweight⟩

/-- The full request of the primitive at pressure exponent `2h`. -/
noncomputable def request (P : SignedStressPrimitive.Patch) (u : State LocalSignedRequest.Point) :
    ℕ → Full → Vec2 :=
  LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P (2 * h) (commonContext B) u

section NativeCoefficients

variable (l : Label B N0) (P : SignedStressPrimitive.Patch) (u : State LocalSignedRequest.Point)

/-- The masked native potential coefficient of label `l` at the reference band. -/
noncomputable def nativePotentialCoefficient (k : Copy)
    (z : PhysicalResidualBridge.Cylinder) : HarmonicCalculus.ComplexVector :=
  SelectedSignedPhysicalData.potentialMap
    ((SelectedSignedPhysicalBinding.primary l).base.frequency
      (SelectedSignedPhysicalBinding.reference l))
    ((SelectedSignedPhysicalBinding.primary l).base.normal
      (SelectedSignedPhysicalBinding.primary l).strip
      (SelectedSignedPhysicalBinding.primary l).directions
      (SelectedSignedPhysicalBinding.reference l) z)
    (((SelectedSignedPhysicalBinding.nativeCopies l P u).localized k).amplitude
      (SelectedSignedPhysicalBinding.reference l) z)

/-- The masked native pressure coefficient of label `l` at the reference band. -/
noncomputable def nativePressureCoefficient (k : Copy)
    (z : PhysicalResidualBridge.Cylinder) : ℂ :=
  ((SelectedSignedPhysicalBinding.nativeCopies l P u).localized k).pressure
    (SelectedSignedPhysicalBinding.reference l) z

/-- The native cutoff at a copy is the wave mask of the spatial label at the copy coordinates. -/
private theorem native_cutoff (n : ℕ) (k : Copy) (z : PhysicalResidualBridge.Cylinder) :
    (SelectedSignedPhysicalBinding.nativeCopies l P u).cutoff n k z =
      SelectedSignedPhysicalData.waveMask slots (SelectedSignedPhysicalBinding.spatialLabel l)
        ((SelectedSignedPhysicalBinding.geometry l).coordinates k z.1.2.2) := by
  change PartitionedCovariance.cutoff slots.radius
      ((SelectedSignedPhysicalBinding.geometry l).coordinates k
        ((SelectedSignedPhysicalBinding.nativeViews l).map n z).1.2.2).1 *
    (SelectedSignedPhysicalBinding.layout l).nativeGaussian
      (SelectedSignedPhysicalBinding.reference l) k
      ((SelectedSignedPhysicalBinding.nativeViews l).map n z).1.2.2 = _
  rw [SelectedSignedPhysicalBinding.nativeViews_map]
  rfl

/-- The raw native amplitude at the reference band is the reference scalar times the complexified
native unit. -/
private theorem native_raw_amplitude (k : Copy) (z : PhysicalResidualBridge.Cylinder) :
    (SelectedSignedPhysicalBinding.nativeCopies l P u).amplitude
      (SelectedSignedPhysicalBinding.reference l) k z =
      SelectedPeriodizedSignedRealization.referenceScalar (SelectedSignedPhysicalBinding.primary l)
        (SelectedSignedPhysicalBinding.nativeRequest l P u) l.2
        (SelectedSignedPhysicalBinding.reference l) z •
      CurlClassBounds.complexify (SelectedPeriodizedSignedRealization.referenceNativeUnit
        (SelectedSignedPhysicalBinding.primary l) (SelectedSignedPhysicalBinding.layout l) l.2
          (SelectedSignedPhysicalBinding.reference l) k z) := by
  change (SelectedSignedPhysicalData.dynamicCoefficients slots outgoing.data.h_pos.le
    (SelectedSignedPhysicalBinding.spatialLabel l)
        (SelectedSignedPhysicalBinding.four_le_spatialLabel l) 0
    (SelectedSignedPhysicalBinding.primary l) (SelectedSignedPhysicalBinding.nativeViews l)
    (SelectedSignedPhysicalBinding.nativeRequest l P u) l.2 k).amplitude
      (SelectedSignedPhysicalBinding.reference l) z = _
  rw [SelectedSignedPhysicalBinding.dynamicCoefficients_eq]
  rw [SelectedSignedPhysicalBinding.nativeCoefficients,
    SelectedPeriodizedSignedRealization.coefficients_amplitude_at]
  simp only [SelectedPeriodizedSignedRealization.nativeUnit,
    SelectedSignedPhysicalBinding.nativeViews_map,
      SelectedPeriodizedSignedRealization.referenceNativeUnit]
  rfl

/-- The raw native pressure at the reference band is the reference scalar times the homogeneous
pressure. -/
private theorem native_raw_pressure (k : Copy) (z : PhysicalResidualBridge.Cylinder) :
    (SelectedSignedPhysicalBinding.nativeCopies l P u).pressure
      (SelectedSignedPhysicalBinding.reference l) k z =
      SelectedPeriodizedSignedRealization.referenceScalar (SelectedSignedPhysicalBinding.primary l)
        (SelectedSignedPhysicalBinding.nativeRequest l P u) l.2
        (SelectedSignedPhysicalBinding.reference l) z •
      SelectedPeriodizedSignedRealization.homogeneousPressure
        ((SelectedSignedPhysicalBinding.primary l).base.frequency
          (SelectedSignedPhysicalBinding.reference l))
        ((SelectedSignedPhysicalBinding.primary l).base.normal
          (SelectedSignedPhysicalBinding.primary l).strip
          (SelectedSignedPhysicalBinding.primary l).directions
          (SelectedSignedPhysicalBinding.reference l) z)
        ((SelectedSignedPhysicalBinding.primary l).normalMotion
          (SelectedSignedPhysicalBinding.reference l) z)
        ((SelectedSignedPhysicalBinding.primary l).action
          (SelectedSignedPhysicalBinding.reference l) z)
        (SelectedPeriodizedSignedRealization.referenceNativeUnit
          (SelectedSignedPhysicalBinding.primary l)
          (SelectedSignedPhysicalBinding.layout l) l.2
          (SelectedSignedPhysicalBinding.reference l) k z) := by
  change (SelectedSignedPhysicalData.dynamicCoefficients slots outgoing.data.h_pos.le
    (SelectedSignedPhysicalBinding.spatialLabel l)
        (SelectedSignedPhysicalBinding.four_le_spatialLabel l) 0
    (SelectedSignedPhysicalBinding.primary l) (SelectedSignedPhysicalBinding.nativeViews l)
    (SelectedSignedPhysicalBinding.nativeRequest l P u) l.2 k).pressure
      (SelectedSignedPhysicalBinding.reference l) z = _
  rw [SelectedSignedPhysicalBinding.dynamicCoefficients_eq]
  rw [SelectedSignedPhysicalBinding.nativeCoefficients,
    SelectedPeriodizedSignedRealization.coefficients_pressure_at]
  simp only [SelectedPeriodizedSignedRealization.nativeUnit,
    SelectedSignedPhysicalBinding.nativeViews_map,
      SelectedPeriodizedSignedRealization.referenceNativeUnit]
  rfl

variable (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
  (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure)

include H hp in
/-- The local potential at the reference band is the masked native potential coefficient. -/
private theorem localPotential_reference (k : Copy) (z : PhysicalResidualBridge.Cylinder) :
    SelectedSignedOutputBounds.localPotential (request (B := B) P u) l
      (SelectedSignedPhysicalBinding.reference l) k
      (SelectedSignedPhysicalBinding.toCommonCylinder l z) = nativePotentialCoefficient l P u k z :=
  congrArg₂
    (fun N v ↦ CurlClassBounds.inverseCarrier
      ((SelectedSignedPhysicalBinding.primary l).base.frequency
        (SelectedSignedPhysicalBinding.reference l)) •
        CurlClassBounds.normalCoefficient N v)
    (SelectedSignedPhysicalBinding.primary_normal_reference l
      (SelectedSignedPhysicalBinding.reference l) z).symm
    (SelectedSignedPhysicalBinding.localized_amplitude_reference l P u H hp k z)

include H hp in
/-- The local pressure at the reference band is the masked native pressure coefficient. -/
private theorem localPressure_reference (k : Copy) (z : PhysicalResidualBridge.Cylinder) :
    ((SelectedSignedStageControls.copies (request (B := B) P u) l).localized k).pressure
      (SelectedSignedPhysicalBinding.reference l)
        (SelectedSignedPhysicalBinding.toCommonCylinder l z) =
        nativePressureCoefficient l P u k z :=
  SelectedSignedPhysicalBinding.localized_pressure_reference l P u H hp k z

end NativeCoefficients

section SingletonSources

variable (P : SignedStressPrimitive.Patch) (u : State LocalSignedRequest.Point)
  (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
  (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure)

/-- The singleton family of a label carries the native request of that label. -/
private theorem singleton_referenceRequest (l : Label B N0) :
    (((family P u H hp).singleton (SelectedSignedExterior.nativeLabel l)).state
      ((family P u H hp).singletonLabel (SelectedSignedExterior.nativeLabel l))).referenceRequest =
        SelectedSignedPhysicalBinding.nativeRequest l P u := by
  erw [DependentSignedPhysicalFamily.Family.singleton_referenceRequest]
  exact (SelectedSignedExterior.family_referenceRequest_nativeLabel
    (fun l : Label B N0 ↦ SelectedSignedPhysicalBinding.nativeStateData l P u H hp) l).trans
      (SelectedSignedPhysicalBinding.nativeStateData_request_eq l P u H hp)

/-- The raw potential of a singleton family is the potential map of the native amplitude. -/
private theorem singleton_rawPotential (l : Label B N0) (k : Copy)
    (z : PhysicalResidualBridge.Cylinder) :
    SelectedSignedPhysicalData.rawPotential slots outgoing.data.h_pos.le
      ((family P u H hp).singleton (SelectedSignedExterior.nativeLabel l))
      ((family P u H hp).singletonLabel (SelectedSignedExterior.nativeLabel l)) k z =
    SelectedSignedPhysicalData.potentialMap
      ((SelectedSignedPhysicalBinding.primary l).base.frequency
        (SelectedSignedPhysicalBinding.reference l))
      ((SelectedSignedPhysicalBinding.primary l).base.normal
        (SelectedSignedPhysicalBinding.primary l).strip
        (SelectedSignedPhysicalBinding.primary l).directions
        (SelectedSignedPhysicalBinding.reference l) z)
      ((SelectedSignedPhysicalBinding.nativeCopies l P u).amplitude
        (SelectedSignedPhysicalBinding.reference l) k z) := by
  rw [native_raw_amplitude]
  simp only [SelectedSignedPhysicalData.rawPotential,
    SelectedSignedPhysicalData.rawSignedAmplitude, singleton_referenceRequest]
  dsimp only [DependentSignedPhysicalFamily.Family.singleton]
  simp only [family, SelectedSignedExterior.family, SelectedSignedExterior.signedLabel_nativeLabel]
  dsimp only [DependentSignedPhysicalFamily.Family.singletonLabel]
  erw [SelectedSignedExterior.signedLabel_nativeLabel]
  rfl

/-- The raw pressure of a singleton family is the native pressure. -/
private theorem singleton_rawPressure (l : Label B N0) (k : Copy)
    (z : PhysicalResidualBridge.Cylinder) :
    SelectedSignedPhysicalData.rawPressure slots outgoing.data.h_pos.le
      ((family P u H hp).singleton (SelectedSignedExterior.nativeLabel l))
      ((family P u H hp).singletonLabel (SelectedSignedExterior.nativeLabel l)) k z =
      (SelectedSignedPhysicalBinding.nativeCopies l P u).pressure
        (SelectedSignedPhysicalBinding.reference l) k z := by
  rw [native_raw_pressure]
  simp only [SelectedSignedPhysicalData.rawPressure, singleton_referenceRequest]
  dsimp only [DependentSignedPhysicalFamily.Family.singleton]
  simp only [family, SelectedSignedExterior.family, SelectedSignedExterior.signedLabel_nativeLabel]
  dsimp only [DependentSignedPhysicalFamily.Family.singletonLabel]
  erw [SelectedSignedExterior.signedLabel_nativeLabel]
  rfl

/-- The masked native potential coefficient is the wave mask times the singleton raw potential. -/
private theorem nativePotentialCoefficient_eq (l : Label B N0) (k : Copy)
    (z : PhysicalResidualBridge.Cylinder) :
    nativePotentialCoefficient l P u k z =
      SelectedSignedPhysicalData.waveMask slots (SelectedSignedPhysicalBinding.spatialLabel l)
        ((SelectedSignedPhysicalBinding.geometry l).coordinates k z.1.2.2) •
      SelectedSignedPhysicalData.rawPotential slots outgoing.data.h_pos.le
        ((family P u H hp).singleton (SelectedSignedExterior.nativeLabel l))
        ((family P u H hp).singletonLabel (SelectedSignedExterior.nativeLabel l)) k z := by
  unfold nativePotentialCoefficient
  change SelectedSignedPhysicalData.potentialMap _ _
    ((SelectedSignedPhysicalBinding.nativeCopies l P u).cutoff
      (SelectedSignedPhysicalBinding.reference l) k z •
      (SelectedSignedPhysicalBinding.nativeCopies l P u).amplitude
        (SelectedSignedPhysicalBinding.reference l) k z) = _
  rw [map_smul, native_cutoff, singleton_rawPotential]

/-- The masked native pressure coefficient is the wave mask times the singleton raw pressure. -/
private theorem nativePressureCoefficient_eq (l : Label B N0) (k : Copy)
    (z : PhysicalResidualBridge.Cylinder) :
    nativePressureCoefficient l P u k z =
      SelectedSignedPhysicalData.waveMask slots (SelectedSignedPhysicalBinding.spatialLabel l)
        ((SelectedSignedPhysicalBinding.geometry l).coordinates k z.1.2.2) •
      SelectedSignedPhysicalData.rawPressure slots outgoing.data.h_pos.le
        ((family P u H hp).singleton (SelectedSignedExterior.nativeLabel l))
        ((family P u H hp).singletonLabel (SelectedSignedExterior.nativeLabel l)) k z := by
  change (SelectedSignedPhysicalBinding.nativeCopies l P u).cutoff
    (SelectedSignedPhysicalBinding.reference l) k z •
    (SelectedSignedPhysicalBinding.nativeCopies l P u).pressure
      (SelectedSignedPhysicalBinding.reference l) k z = _
  rw [native_cutoff, singleton_rawPressure]

/-- On the band of label `l` the potential source is the own potential at harmonic `1` and zero at
the other harmonics. -/
private theorem potentialSource_on_label (l : Label B N0) (j : PhysicalWaveSum.Harmonic 1)
    (k : Copy) (n : ℕ) (y : Native) :
    potentialSource (N0 := N0) P u H hp
      ⟨SelectedSignedExterior.bandLabel l, ((SelectedSignedExterior.bandLabel l, j), k)⟩ n y =
      if j.val = 1 ∧ n = SelectedSignedPhysicalBinding.reference l then
        nativePotentialCoefficient l P u k (SelectedSignedPhysicalData.nativeCylinder y)
      else 0 := by
  classical
  change ((family P u H hp).potentialSource slots outgoing.data.h_pos.le
    (SelectedSignedExterior.nativeLabel l)) ((SelectedSignedExterior.bandLabel l, j), k) n y = _
  erw [DependentSignedPhysicalFamily.Family.potentialSource_active]
  have hm : SelectedSignedExterior.bandLabel l ∈
      ((family P u H hp).singleton (SelectedSignedExterior.nativeLabel l)).active :=
    Set.mem_singleton _
  have hband : (SelectedSignedExterior.bandLabel l).val.1 =
      SelectedSignedPhysicalBinding.reference l := rfl
  erw [SelectedSignedPhysicalData.nativePotentialSource, dite_eq_left hm]
  simp only [hband]
  split_ifs with hj
  · exact (nativePotentialCoefficient_eq P u H hp l k
      (SelectedSignedPhysicalData.nativeCylinder y)).symm
  · rfl

/-- On the band of label `l` the pressure source is the own pressure at harmonic `1` and zero at the
other harmonics. -/
private theorem pressureSource_on_label (l : Label B N0) (j : PhysicalWaveSum.Harmonic 1)
    (k : Copy) (n : ℕ) (y : Native) :
    pressureSource (N0 := N0) P u H hp
      ⟨SelectedSignedExterior.bandLabel l, ((SelectedSignedExterior.bandLabel l, j), k)⟩ n y =
      if j.val = 1 ∧ n = SelectedSignedPhysicalBinding.reference l then
        nativePressureCoefficient l P u k (SelectedSignedPhysicalData.nativeCylinder y) else 0 := by
  classical
  change ((family P u H hp).pressureSource slots outgoing.data.h_pos.le
    (SelectedSignedExterior.nativeLabel l)) ((SelectedSignedExterior.bandLabel l, j), k) n y = _
  erw [DependentSignedPhysicalFamily.Family.pressureSource_active]
  have hm : SelectedSignedExterior.bandLabel l ∈
      ((family P u H hp).singleton (SelectedSignedExterior.nativeLabel l)).active :=
    Set.mem_singleton _
  have hband : (SelectedSignedExterior.bandLabel l).val.1 =
      SelectedSignedPhysicalBinding.reference l := rfl
  erw [SelectedSignedPhysicalData.nativePressureSource, dite_eq_left hm]
  simp only [hband]
  split_ifs with hj
  · exact (nativePressureCoefficient_eq P u H hp l k
      (SelectedSignedPhysicalData.nativeCylinder y)).symm
  · rfl

end SingletonSources

/-! ## Joint selection, with zeros at every omitted index -/

/-- Joint selection of a family indexed by label and copy. It is `g` at an active band with its own
reference label and harmonic `1`, and zero otherwise. -/
noncomputable def selection {E : Type*} [Zero E]
    (g : (Label B N0 × Copy) → ℕ → Native → E) (I : SourceIndex) (n : ℕ) (y : Native) : E := by
  classical
  exact if hL : I.1 ∈ SelectedSignedExterior.labels B N0 then
    if I.2.1.1 = I.1 ∧ I.2.1.2.val = 1 then
      g (SelectedSignedExterior.signedLabel ⟨I.1.val, I.1.property, hL⟩, I.2.2) n y
    else 0
  else 0

/-- Selection on the band of label `l`. -/
private theorem selection_on_label {E : Type*} [Zero E]
    (g : (Label B N0 × Copy) → ℕ → Native → E) (l : Label B N0)
    (j : PhysicalWaveSum.Harmonic 1) (k : Copy) (n : ℕ) (y : Native) :
    selection g ⟨SelectedSignedExterior.bandLabel l, ((SelectedSignedExterior.bandLabel l, j), k)⟩
        n y =
      if j.val = 1 then g (l, k) n y else 0 := by
  classical
  have hL : SelectedSignedExterior.bandLabel l ∈ SelectedSignedExterior.labels B N0 := ⟨l, rfl⟩
  simp only [selection, dite_eq_left hL, true_and]
  change (if j.val = 1 then
    g (SelectedSignedExterior.signedLabel (SelectedSignedExterior.nativeLabel l), k) n y
    else 0) = _
  erw [SelectedSignedExterior.signedLabel_nativeLabel]

/-- Selection vanishes at an inactive band. -/
private theorem selection_inactive {E : Type*} [Zero E]
    (g : (Label B N0 × Copy) → ℕ → Native → E) (L : PhysicalWaveSum.BandLabel)
    (I : SelectedSignedPhysicalData.SourceIndex) (n : ℕ) (y : Native)
    (hL : L ∉ SelectedSignedExterior.labels B N0) : selection g ⟨L, I⟩ n y = 0 := by
  classical
  simp only [selection, dite_eq_right hL]

/-- Selection vanishes when the source label differs from the band. -/
private theorem selection_other_label {E : Type*} [Zero E]
    (g : (Label B N0 × Copy) → ℕ → Native → E) (L : PhysicalWaveSum.BandLabel)
    (I : SelectedSignedPhysicalData.SourceIndex) (n : ℕ) (y : Native) (hI : I.1.1 ≠ L) :
    selection g ⟨L, I⟩ n y = 0 := by
  classical
  by_cases hL : L ∈ SelectedSignedExterior.labels B N0 <;> simp [selection, hL, hI]

/-- At an active band with its own label and harmonic `1`, selection is `g` at that label. -/
private theorem selection_active_function {E : Type*} [Zero E]
    (g : (Label B N0 × Copy) → ℕ → Native → E) (I : SourceIndex) (n : ℕ)
    (hL : I.1 ∈ SelectedSignedExterior.labels B N0)
    (hI : I.2.1.1 = I.1 ∧ I.2.1.2.val = 1) :
    selection g I n =
      g (SelectedSignedExterior.signedLabel ⟨I.1.val, I.1.property, hL⟩, I.2.2) n := by
  classical
  funext y
  simp only [selection, dite_eq_left hL, ite_eq_left hI]

/-- Selection is zero off active bands with their own label and harmonic `1`. -/
private theorem selection_zero_function {E : Type*} [Zero E]
    (g : (Label B N0 × Copy) → ℕ → Native → E) (I : SourceIndex) (n : ℕ)
    (hz : I.1 ∉ SelectedSignedExterior.labels B N0 ∨ ¬(I.2.1.1 = I.1 ∧ I.2.1.2.val = 1)) :
    selection g I n = fun _ ↦ 0 := by
  classical
  funext y
  rcases hz with hL | hI
  · simp only [selection, dite_eq_right hL]
  · by_cases hL : I.1 ∈ SelectedSignedExterior.labels B N0 <;> simp [selection, hL, hI]

/-- A source family that is `g` on the own band at harmonic `1` and zero at every other index is
the selection of `g`. -/
private theorem eq_selection_of {E : Type*} [Zero E] (S : SourceIndex → ℕ → Native → E)
    (g : (Label B N0 × Copy) → ℕ → Native → E)
    (hon : ∀ l j k n y, j.val = 1 →
      S ⟨SelectedSignedExterior.bandLabel l, ((SelectedSignedExterior.bandLabel l, j), k)⟩ n y =
        g (l, k) n y)
    (hoff : ∀ (l : Label B N0) j k n y, j.val ≠ 1 →
      S ⟨SelectedSignedExterior.bandLabel l, ((SelectedSignedExterior.bandLabel l, j), k)⟩ n y = 0)
    (hother : ∀ L I n y, I.1.1 ≠ L → S ⟨L, I⟩ n y = 0)
    (hinactive : ∀ L I n y, L ∉ SelectedSignedExterior.labels B N0 → S ⟨L, I⟩ n y = 0) :
    S = selection g := by
  funext I n y
  rcases I with ⟨L, ⟨⟨M, j⟩, k⟩⟩
  by_cases hL : L ∈ SelectedSignedExterior.labels B N0
  · rcases hL with ⟨l, rfl⟩
    by_cases hM : M = SelectedSignedExterior.bandLabel l
    · subst M
      rw [selection_on_label]
      split_ifs with hj
      · exact hon l j k n y hj
      · exact hoff l j k n y hj
    · rw [hother _ _ _ _ hM, selection_other_label _ _ _ _ _ hM]
  · rw [hinactive _ _ _ _ hL, selection_inactive _ _ _ _ _ hL]

/-- Selection of a uniform class is a uniform class for `weight` with the same constants. -/
private theorem selection_uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {g : (Label B N0 × Copy) → ℕ → Native → E}
    (hg : UniformClass SelectedPrimaryBounds.strip
      (fun _ _ y ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta y)) α g) :
    UniformClass SelectedPrimaryBounds.strip weight α (selection g) := by
  classical
  refine ⟨fun _ _ _ _ ↦ Real.sqrt_nonneg _, ?_, ?_⟩
  · intro I n
    by_cases hL : I.1 ∈ SelectedSignedExterior.labels B N0
    · by_cases hI : I.2.1.1 = I.1 ∧ I.2.1.2.val = 1
      · rw [selection_active_function g I n hL hI]
        exact hg.smooth _ n
      · rw [selection_zero_function g I n (Or.inr hI)]
        exact contDiffOn_const
    · rw [selection_zero_function g I n (Or.inl hL)]
      exact contDiffOn_const
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hg.bounds m
    refine ⟨C, hC, p, ?_⟩
    intro I n y hy j hj
    have hz :=
      majorant_nonneg SelectedPrimaryBounds.strip (weight I) α hC p n y (Real.sqrt_nonneg _)
    by_cases hL : I.1 ∈ SelectedSignedExterior.labels B N0
    · by_cases hI : I.2.1.1 = I.1 ∧ I.2.1.2.val = 1
      · rw [selection_active_function g I n hL hI]
        exact hb _ n y hy j hj
      · rw [selection_zero_function g I n (Or.inr hI)]
        simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using hz
    · rw [selection_zero_function g I n (Or.inl hL)]
      simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using hz

section SourceSelection

variable (P : SignedStressPrimitive.Patch) (u : State LocalSignedRequest.Point)
  (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
  (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure)

/-- The potential source vanishes at an inactive band. -/
private theorem potentialSource_inactive (L : PhysicalWaveSum.BandLabel)
    (I : SelectedSignedPhysicalData.SourceIndex) (n : ℕ) (y : Native)
    (hL : L ∉ SelectedSignedExterior.labels B N0) :
    potentialSource (N0 := N0) P u H hp ⟨L, I⟩ n y = 0 := by
  change ((family (N0 := N0) P u H hp).valueAt
    (fun K ↦ SelectedSignedPhysicalData.nativePotentialSource slots outgoing.data.h_pos.le
      ((family P u H hp).singleton K)) L) I n y = 0
  rw [DependentSignedPhysicalFamily.Family.valueAt_inactive _ _ hL]
  rfl

/-- The pressure source vanishes at an inactive band. -/
private theorem pressureSource_inactive (L : PhysicalWaveSum.BandLabel)
    (I : SelectedSignedPhysicalData.SourceIndex) (n : ℕ) (y : Native)
    (hL : L ∉ SelectedSignedExterior.labels B N0) :
    pressureSource (N0 := N0) P u H hp ⟨L, I⟩ n y = 0 := by
  change ((family (N0 := N0) P u H hp).valueAt
    (fun K ↦ SelectedSignedPhysicalData.nativePressureSource slots outgoing.data.h_pos.le
      ((family P u H hp).singleton K)) L) I n y = 0
  rw [DependentSignedPhysicalFamily.Family.valueAt_inactive _ _ hL]
  rfl

/-- The potential source vanishes when the source label differs from the band. -/
private theorem potentialSource_other_label (L : PhysicalWaveSum.BandLabel)
    (I : SelectedSignedPhysicalData.SourceIndex) (n : ℕ) (y : Native) (hI : I.1.1 ≠ L) :
    potentialSource (N0 := N0) P u H hp ⟨L, I⟩ n y = 0 := by
  classical
  change ((family (N0 := N0) P u H hp).valueAt
    (fun K ↦ SelectedSignedPhysicalData.nativePotentialSource slots outgoing.data.h_pos.le
      ((family P u H hp).singleton K)) L) I n y = 0
  by_cases hL : L ∈ (family (N0 := N0) P u H hp).active
  · simp only [DependentSignedPhysicalFamily.Family.valueAt, dite_eq_left hL]
    have hm : I.1.1 ∉ ((family P u H hp).singleton ⟨L.val, L.property, hL⟩).active := by
      simpa only [DependentSignedPhysicalFamily.Family.singleton_active, Set.mem_singleton_iff]
        using hI
    erw [SelectedSignedPhysicalData.nativePotentialSource, dite_eq_right hm]
  · rw [DependentSignedPhysicalFamily.Family.valueAt_inactive _ _ hL]
    rfl

/-- The pressure source vanishes when the source label differs from the band. -/
private theorem pressureSource_other_label (L : PhysicalWaveSum.BandLabel)
    (I : SelectedSignedPhysicalData.SourceIndex) (n : ℕ) (y : Native) (hI : I.1.1 ≠ L) :
    pressureSource (N0 := N0) P u H hp ⟨L, I⟩ n y = 0 := by
  classical
  change ((family (N0 := N0) P u H hp).valueAt
    (fun K ↦ SelectedSignedPhysicalData.nativePressureSource slots outgoing.data.h_pos.le
      ((family P u H hp).singleton K)) L) I n y = 0
  by_cases hL : L ∈ (family (N0 := N0) P u H hp).active
  · simp only [DependentSignedPhysicalFamily.Family.valueAt, dite_eq_left hL]
    have hm : I.1.1 ∉ ((family P u H hp).singleton ⟨L.val, L.property, hL⟩).active := by
      simpa only [DependentSignedPhysicalFamily.Family.singleton_active, Set.mem_singleton_iff]
        using hI
    erw [SelectedSignedPhysicalData.nativePressureSource, dite_eq_right hm]
  · rw [DependentSignedPhysicalFamily.Family.valueAt_inactive _ _ hL]
    rfl

/-- The potential source is the selection of the pulled-back own potential. -/
private theorem potentialSource_eq_selection :
    potentialSource (N0 := N0) P u H hp = selection
      (fun (i : Label B N0 × Copy) n y ↦
        ownPotential (request (B := B) P u) i n (nativeToCommon i.1 y)) := by
  refine eq_selection_of _ _ (fun l j k n y hj ↦ ?_) (fun l j k n y hj ↦ ?_)
    (potentialSource_other_label P u H hp) (potentialSource_inactive P u H hp)
  · rw [potentialSource_on_label]
    dsimp only
    by_cases hn : n = SelectedSignedPhysicalBinding.reference l
    · subst n
      rw [ite_eq_left ⟨hj, rfl⟩]
      change _ = SelectedSignedUnmaskedBounds.ownField _ (l, k)
        (SelectedSignedUnmaskedBounds.reference l) (nativeToCommon l y)
      rw [SelectedSignedUnmaskedBounds.ownField_reference
        (fun l k n ↦ SelectedSignedOutputBounds.localPotential (request (B := B) P u) l n k)
        (l, k),
        nativeToCommon_eq]
      exact (localPotential_reference l P u H hp k
        (SelectedSignedPhysicalData.nativeCylinder y)).symm
    · rw [ite_eq_right fun h ↦ hn h.2]
      change _ = SelectedSignedUnmaskedBounds.ownField _ (l, k) n (nativeToCommon l y)
      rw [SelectedSignedUnmaskedBounds.ownField_other _ _ hn]
  · rw [potentialSource_on_label, ite_eq_right fun h ↦ hj h.1]

/-- The pressure source is the selection of the pulled-back own pressure. -/
private theorem pressureSource_eq_selection :
    pressureSource (N0 := N0) P u H hp = selection
      (fun (i : Label B N0 × Copy) n y ↦
        ownPressure (request (B := B) P u) i n (nativeToCommon i.1 y)) := by
  refine eq_selection_of _ _ (fun l j k n y hj ↦ ?_) (fun l j k n y hj ↦ ?_)
    (pressureSource_other_label P u H hp) (pressureSource_inactive P u H hp)
  · rw [pressureSource_on_label]
    dsimp only
    by_cases hn : n = SelectedSignedPhysicalBinding.reference l
    · subst n
      rw [ite_eq_left ⟨hj, rfl⟩]
      change _ = SelectedSignedUnmaskedBounds.ownField _ (l, k)
        (SelectedSignedUnmaskedBounds.reference l) (nativeToCommon l y)
      rw [SelectedSignedUnmaskedBounds.ownField_reference
        (fun l k n ↦
          ((SelectedSignedStageControls.copies (request (B := B) P u) l).localized k).pressure n)
        (l, k),
        nativeToCommon_eq]
      exact (localPressure_reference l P u H hp k
        (SelectedSignedPhysicalData.nativeCylinder y)).symm
    · rw [ite_eq_right fun h ↦ hn h.2]
      change _ = SelectedSignedUnmaskedBounds.ownField _ (l, k) n (nativeToCommon l y)
      rw [SelectedSignedUnmaskedBounds.ownField_other _ _ hn]
  · rw [pressureSource_on_label, ite_eq_right fun h ↦ hj h.1]

end SourceSelection

/-! ## Joint bounds for the sources -/

section Bounds

variable (P : SignedStressPrimitive.Patch) (u : State LocalSignedRequest.Point)
  (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
  (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure)

/-- One set of constants controls every outer label, inner label, harmonic, reference band and
lattice copy of the native sources. -/
private theorem source_uniform {β : ℝ}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets SelectedSignedStageControls.fullStrip
      (fun _ _ x ↦ SelectedSignedStageControls.fullStrip.zeta x) β
      (SelectedSignedStageControls.phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request (B := B) P u n x q)) :
    UniformClass SelectedPrimaryBounds.strip weight (β + 1)
      (potentialSource (N0 := N0) P u H hp) ∧
    UniformClass SelectedPrimaryBounds.strip weight (β + 1)
      (pressureSource (N0 := N0) P u H hp) := by
  obtain ⟨hA, hpA⟩ := own_potential_pressure_uniform hR
  rw [potentialSource_eq_selection, pressureSource_eq_selection]
  exact ⟨selection_uniform (uniform_nativeToCommon hA),
    selection_uniform (uniform_nativeToCommon hpA)⟩

/-- The fixed native strip supplies the geometric components of the physical source interface at
every exponent `α`. -/
private theorem native_source_bounds {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {f : I → ℕ → Native → E}
    (hf : UniformClass SelectedPrimaryBounds.strip
      (fun _ _ x ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta x)) α f) :
    LocalPhysicalCopyBounds.LocalSourceBounds SelectedPrimaryBounds.strip h α
      (fun _ _ x ↦ Real.sqrt (SelectedPrimaryBounds.strip.zeta x)) f := by
  refine ⟨hf, InitialPhysicalData.strip_flat_geometry, ⟨1 / 2, by norm_num, ?_⟩,
    fun _ ↦ rfl, ⟨1, le_rfl, 1, ?_⟩⟩
  · intro _ _ x _
    exact (Real.sqrt_eq_rpow _).le
  · intro n hn
    have hS := PhysicalGraphBounds.S_ge_one (show 1 ≤ n by omega)
    change max 1 (ChartScales.S n) ≤ 1 * ChartScales.S n ^ 1
    simp only [max_eq_right hS, pow_one, one_mul, le_refl]

/-- Uniform local jets of the request give the physical source bounds of order `β + 1` for both
joint sources. -/
theorem source_bounds {β : ℝ}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets SelectedSignedStageControls.fullStrip
      (fun _ _ x ↦ SelectedSignedStageControls.fullStrip.zeta x) β
      (SelectedSignedStageControls.phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request (B := B) P u n x q)) :
    LocalPhysicalCopyBounds.LocalSourceBounds SelectedPrimaryBounds.strip h (β + 1) weight
      (potentialSource (N0 := N0) P u H hp) ∧
    LocalPhysicalCopyBounds.LocalSourceBounds SelectedPrimaryBounds.strip h (β + 1) weight
      (pressureSource (N0 := N0) P u H hp) := by
  obtain ⟨hA, hpA⟩ := source_uniform P u H hp hR
  exact ⟨native_source_bounds hA, native_source_bounds hpA⟩

end Bounds

end NavierStokes.SelectedSignedNativeBounds
