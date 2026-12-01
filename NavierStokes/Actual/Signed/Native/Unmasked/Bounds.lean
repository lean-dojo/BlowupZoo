/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Physical.Binding
import NavierStokes.Actual.Signed.Physical.OutputBounds

/-!
# Signed coefficients with the dyadic factor removed

The spatial mask of each signed copy factors as a dyadic profile times the native grid mask. The
signed amplitude equation is solved with the grid mask alone, keeping the matrix, target, request,
normalized pulse and pressure operator of `SelectedSignedStageControls`. The raw and localized
amplitude, pressure and potential of each copy are then the dyadic factor times these unmasked
coefficients. All jet estimates are on the native control cells, with constants fixed before labels
and copies, and no output bound is an input. The last section freezes the band at each label's own
reference band and shows that the resulting fields lie in a uniform label class. These are the
signed amplitudes of Proposition 7.6 before the cutoff of Lemma 7.7.

## Main definitions

* `gridMask`, `dyadicFactor`: the two factors of the spatial mask.
* `amplitude`, `pressure`, `potential`: the unmasked coefficients.
* `ownField`: a field frozen at the label's own reference band.

## Main results

* `pressure_factor`, `potential_factor`: the localized pressure and potential are the dyadic
  factor times the unmasked ones.
* `ownField_uniform`: frozen fields lie in a uniform label class.
* `own_potential_pressure_class`: the own-band unmasked potential and pressure are in a uniform
  label class.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.6: the harmonic coefficients of `LΣ` with the bounds of `W_{α−1/2}` on the slow
  neighborhood.
-/

noncomputable section
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace NavierStokes.SelectedSignedUnmaskedBounds

open WeightedClasses PhaseJetBounds PrimaryCopyBounds
open CorrectionInitialization CorrectionInitialization.SelectedPrimary
open SelectedSignedStageControls

/-- Signed labels: a primary label together with a sign in `Fin 2`. -/
abbrev Label (B N0 : ℕ) := SelectedSignedStageControls.SignedLabel B N0
/-- A space-time point of the request domain together with the angle. -/
abbrev Full := SelectedSignedStageControls.FullPoint
/-- Torus frequencies `k ∈ ℤ²` indexing the lattice copies. -/
abbrev Copy := TorusInverse.Frequency
/-- Complex vectors in `ℂ³`. -/
abbrev CV := HarmonicCalculus.ComplexVector

variable {B N0 : ℕ}

/-- The native grid mask of a signed copy at band `n`. -/
noncomputable def gridMask (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) : ℝ :=
  PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand l.1)
    (PrimaryGeometryAssembly.label nominal l.1).2 (nativePoint l n k x).1

/-- The dyadic profile of a signed copy, in the coordinate `coordinateQ (2h)` of its native
point. -/
noncomputable def dyadicFactor (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) : ℝ :=
  SquaredPartition.dyadicProfile (SimilarityCoordinates.coordinateQ (2 * h)
    ((nativePoint l n k x).1.2.2, (nativePoint l n k x).1.2.1))

/-- The spatial mask of a signed copy is the dyadic factor times the grid mask. -/
private theorem mask_factor (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) :
    SelectedSignedStageControls.mask l k n x = dyadicFactor l k n x * gridMask l k n x :=
  spatialMask_eq l.1 (nativePoint l n k x).1

/-- The signed wave coefficients of `SelectedSignedStageControls` with the grid mask in place of the
full slow mask. -/
noncomputable def coefficients (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) : LinearWaveBounds.WaveCoefficients Full :=
  SignedWaveUpdate.coefficients (chartCoefficients l.2 l.1) fullStrip (directions B)
    (matrix l k) (target l k) request (gridMask l k) (fundamental l k)
    (normalMotion l k) (action l k) l.2

/-- The unmasked amplitude: the cutoff times the amplitude of `coefficients`. -/
noncomputable def amplitude (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) : CV :=
  cutoff l k n x • (coefficients request l k).amplitude n x

/-- The unmasked pressure: the cutoff times the pressure of `coefficients`. -/
noncomputable def pressure (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) : ℂ :=
  cutoff l k n x • (coefficients request l k).pressure n x

/-- The unmasked potential: the inverse carrier times the normal coefficient of the unmasked
amplitude. -/
noncomputable def potential (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) : CV :=
  CurlClassBounds.inverseCarrier ((chartCoefficients l.2 l.1).frequency n) •
    CurlClassBounds.normalCoefficient
      ((chartCoefficients l.2 l.1).normal fullStrip (directions B) n x)
      (amplitude request l k n x)

/-- The signed scalar with the full mask is the dyadic factor times the signed scalar with the grid
mask. -/
private theorem scalar_factor (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) :
    SignedWaveUpdate.signedScalar fullStrip (matrix l k) (target l k) request
      (SelectedSignedStageControls.mask l k) l.2 n x =
      dyadicFactor l k n x * SignedWaveUpdate.signedScalar fullStrip (matrix l k)
        (target l k) request (gridMask l k) l.2 n x := by
  simp only [SignedWaveUpdate.signedScalar, mask_factor]
  ring

/-- The raw copy amplitude is the dyadic factor times the unmasked coefficient amplitude. -/
private theorem raw_amplitude_factor (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) :
    (((parameters l).copyData SelectedPrimaryBounds.strip request).raw k).amplitude n x =
      dyadicFactor l k n x • (coefficients request l k).amplitude n x := by
  rw [parameters_raw]
  change (SignedWaveUpdate.coefficients _ fullStrip _ _ _ _ _ _ _ _ _).amplitude n x = _
  rw [SelectedPeriodizedSignedRealization.coefficients_amplitude_at]
  unfold coefficients
  rw [SelectedPeriodizedSignedRealization.coefficients_amplitude_at, scalar_factor, mul_smul]

/-- The raw copy pressure is the dyadic factor times the unmasked coefficient pressure. -/
private theorem raw_pressure_factor (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) :
    (((parameters l).copyData SelectedPrimaryBounds.strip request).raw k).pressure n x =
      dyadicFactor l k n x • (coefficients request l k).pressure n x := by
  rw [parameters_raw]
  change (SignedWaveUpdate.coefficients _ fullStrip _ _ _ _ _ _ _ _ _).pressure n x = _
  rw [SelectedPeriodizedSignedRealization.coefficients_pressure_at]
  unfold coefficients
  rw [SelectedPeriodizedSignedRealization.coefficients_pressure_at, scalar_factor, mul_smul]

/-- The localized copy amplitude is the dyadic factor times the unmasked amplitude. It keeps exactly
one Gaussian. -/
private theorem amplitude_factor (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) :
    (((parameters l).copyData SelectedPrimaryBounds.strip request).localized k).amplitude n x =
      dyadicFactor l k n x • amplitude request l k n x := by
  change cutoff l k n x •
    (((parameters l).copyData SelectedPrimaryBounds.strip request).raw k).amplitude n x = _
  rw [raw_amplitude_factor, smul_comm]
  rfl

/-- The localized copy pressure is the dyadic factor times the unmasked pressure. -/
theorem pressure_factor (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) :
    (((parameters l).copyData SelectedPrimaryBounds.strip request).localized k).pressure n x =
      dyadicFactor l k n x • pressure request l k n x := by
  change cutoff l k n x •
    (((parameters l).copyData SelectedPrimaryBounds.strip request).raw k).pressure n x = _
  rw [raw_pressure_factor, smul_comm]
  rfl

/-- The potential of the localized amplitude is the dyadic factor times the unmasked potential. -/
theorem potential_factor (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) (n : ℕ) (x : Full) :
    CurlClassBounds.inverseCarrier ((chartCoefficients l.2 l.1).frequency n) •
      CurlClassBounds.normalCoefficient
        ((chartCoefficients l.2 l.1).normal fullStrip (directions B) n x)
        ((((parameters l).copyData SelectedPrimaryBounds.strip request).localized k).amplitude
          n x) =
      dyadicFactor l k n x • potential request l k n x := by
  rw [amplitude_factor]
  simp only [potential, CurlClassBounds.normalCoefficient, CurlClassBounds.normalCross_real_smul,
    smul_comm (dyadicFactor l k n x)]

/-- The grid masks have uniform local jets of order zero. The bound does not involve the dyadic
profile or its derivatives, and its constants come before labels and copies. -/
private theorem gridMask_local_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0)) (fun l n k ↦ gridMask l k n) := by
  have hm := (PrimaryCopyBounds.nativeMask_jets
    (slowJetDomain (B := B) (N0 := N0) SelectedPhaseDefect.paddedRegion).toDomain
    (fun l ↦ BaseChartJets.cellBand l.2) (fun l ↦ (PrimaryGeometryAssembly.label nominal l.2).2)
    (fun l ↦ l.2.val.property.1) (fun _ ↦ rfl)).lift_slot
    (fun i ↦ (phases B N0 i.1).V i.2) (fun i ↦ (phases B N0 i.1).openV i.2)
  have hp :=
    uniform_of_primary (w := fun _ _ _ ↦ 1) (SelectedPrimaryBounds.polynomial_on_control hm)
  refine SelectedSignedControl.uniform_local_congr hp fun l n k x _ hc ↦ .of_forall fun y ↦ ?_
  change PrimaryRepresentatives.nativeMask (BaseChartJets.cellBand l.1)
    (PrimaryGeometryAssembly.label nominal l.1).2
    (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k y).1 = _
  rw [← nativePoint_eq_fullCopy l n k hc.1.1]
  rfl

/-- Cramer's quotient and the normalized homogeneous pulse, cut off on the phase cells, give
uniform local jets for the unmasked amplitude and pressure. No output bound is an input. -/
private theorem localized_jets {β : ℝ} {request : ℕ → Full → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) β (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun (l : Label B N0) n x ↦ Real.sqrt (fullStrip.zeta x) * envelope l n x) (β + 1 / 2)
      phaseCell
      (fun l n k ↦ amplitude request l k n) ∧
    PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun (l : Label B N0) n x ↦ Real.sqrt (fullStrip.zeta x) * envelope l n x) (β + 1) phaseCell
      (fun l n k ↦ pressure request l k n) := by
  have hw : ∀ l n x, x ∈ fullStrip.domain → 0 ≤ envelope (B := B) (N0 := N0) l n x :=
    fun l n x _ ↦ SelectedPrimaryBounds.fullEnvelope_nonneg (l.2, l.1) n x
  have hh (j : Fin 2) := SignedCopyBounds.uniform_coefficients_jets
    (a := fun (l : Label B N0) (_ : Copy) ↦ chartCoefficients l.2 l.1)
    (d := fun (_ : Label B N0) (_ : Copy) ↦ directions B)
    (R := fun (_ : Label B N0) (_ : Copy) ↦ request)
    (H := matrix) (T := target) (mask := gridMask) (v := fundamental)
    (Ndot := normalMotion) (A := action) (W := envelope)
    (nativeCovariance B N0) hR gridMask_local_jets fundamental_local_jets hw
    normal_local_jets normalMotion_local_jets action_local_jets
    (SelectedPrimaryBounds.normalFloor_pos B N0)
    (fun l n k x hx hc ↦ (normal_range (l := l) (n := n) (k := k) (x := x) hx hc).1)
    (fun l n k x hx hc ↦ (normal_range (l := l) (n := n) (k := k) (x := x) hx hc).2)
    inverse_frequency_uniform j
  have hweight l n x hx := mul_nonneg (Real.sqrt_nonneg (fullStrip.zeta x)) (hw l n x hx)
  exact ⟨SignedCopyBounds.uniform_smul cutoff_local_jets
      (uniform_select_two (fun j ↦ (hh j).1) hweight),
    SignedCopyBounds.uniform_smul cutoff_local_jets (uniform_select_two (fun j ↦ (hh j).2) hweight)⟩

/-- The unmasked potential has uniform local jets. -/
private theorem potential_jets {β : ℝ} {request : ℕ → Full → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) β (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun (l : Label B N0) n x ↦ Real.sqrt (fullStrip.zeta x) * envelope l n x) (β + 1) phaseCell
      (fun l n k ↦ potential request l k n) := by
  have ha := LocalizedWaveBounds.LocalClass.of_uniformLocalJets
    (fun (l : Label B N0) n x (_ : x ∈ fullStrip.domain) ↦
      mul_nonneg (Real.sqrt_nonneg (fullStrip.zeta x))
        (SelectedPrimaryBounds.fullEnvelope_nonneg (l.2, l.1) n x)) (localized_jets hR).1
  have hn := (SelectedSignedOutputBounds.background_inputs (B := B) (N0 := N0) request).normal
  have hcross := (hn.map CurlClassBounds.complexify).bilinear ha CurlClassBounds.complexCrossLinear
  have hinv :=
    (SelectedSignedOutputBounds.background_inputs (B := B) (N0 := N0) request).normalInverse_class
      (SelectedPrimaryBounds.normalFloor_pos B N0)
      (fun n i x hx hi ↦ (SelectedSignedOutputBounds.normal_range request i.1 n i.2 hx hi).1)
      (fun n i x hx hi ↦ (SelectedSignedOutputBounds.normal_range request i.1 n i.2 hx hi).2)
  have hc := LocalizedWaveBounds.unweighted_smul hinv hcross
  have hh := (LocalizedWaveBounds.unweighted_smul
    (SelectedSignedOutputBounds.inverse_frequency request) hc).map
      (Complex.I • ContinuousLinearMap.id ℝ CV)
  have hp : LocalizedWaveBounds.LocalWave fullStrip
      (SelectedSignedOutputBounds.jointCell (B := B) (N0 := N0))
      (fun n i x ↦ envelope i.1 n x) (β + 1)
      (fun n i ↦ potential request i.1 i.2 n) := by
    simp only [one_mul, zero_add, show (1 / 2 : ℝ) + (β + 1 / 2) = β + 1 by ring] at hh
    refine hh.congr fun n i x ↦ ?_
    ext j
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul, potential, CurlClassBounds.normalCoefficient,
      CurlClassBounds.normalCross, CurlClassBounds.inverseCarrier]
    change Complex.I * (((1 / ((chartCoefficients i.1.2 i.1.1).frequency n) : ℝ) : ℂ) * _) =
      (Complex.I / (((chartCoefficients i.1.2 i.1.1).frequency n : ℝ) : ℂ)) * _
    push_cast
    ring_nf
    rfl
  exact hp.to_uniformLocalJets

/-! ## Own-band zero germs survive removal of the cutoff -/

/-- The own reference band of a signed label. -/
noncomputable def reference (l : Label B N0) : ℕ := BaseChartJets.cellBand l.1

/-- At the reference band the dyadic factor is the dyadic profile of the common coordinate. -/
theorem dyadicFactor_reference (l : Label B N0) (k : Copy) (x : Full) :
    dyadicFactor l k (reference l) x =
      SquaredPartition.dyadicProfile (SimilarityCoordinates.coordinateQ (2 * h) x.1.2.1) := by
  unfold dyadicFactor
  change SquaredPartition.dyadicProfile (SimilarityCoordinates.coordinateQ (2 * h)
    ((nativeSlow l.1 (toAbsolute (BaseChartJets.cellBand l.1) x.1)).2.2,
      (nativeSlow l.1 (toAbsolute (BaseChartJets.cellBand l.1) x.1)).2.1)) = _
  rw [nativeSlow_toAbsolute]
  rfl

/-- At the reference band the dyadic factor is nonzero on the full domain. -/
private theorem dyadic_reference_nonzero (l : Label B N0) (k : Copy) {x : Full}
    (hx : x ∈ SelectedWaveRegularity.fullDomain standardRegion) :
    dyadicFactor l k (reference l) x ≠ 0 := by
  rw [dyadicFactor_reference]
  change SimilarityCoordinates.coordinateQ (2 * h) x.1.2.1 ∈ support SquaredPartition.dyadicProfile
  rw [SquaredPartition.dyadicProfile_support]
  exact hx.1.2

/-- At the reference band, each point of the strip lies in the own phase cell, or the unmasked
amplitude, pressure and potential vanish near it. -/
private theorem own_phaseCell_or_zero (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) {x : Full} (hx : x ∈ fullStrip.domain) :
    x ∈ phaseCell l (reference l) k ∨
      ((amplitude request l k (reference l) =ᶠ[𝓝 x] fun _ ↦ 0) ∧
       (pressure request l k (reference l) =ᶠ[𝓝 x] fun _ ↦ 0) ∧
       (potential request l k (reference l) =ᶠ[𝓝 x] fun _ ↦ 0)) := by
  rcases SelectedSignedOutputBounds.phaseCell_or_localized_zero request l (reference l) k hx with
    hc | ⟨ha, hp⟩
  · exact Or.inl hc
  · right
    have hne : ∀ᶠ y in 𝓝 x, dyadicFactor l k (reference l) y ≠ 0 := by
      filter_upwards [fullStrip.isOpen_domain.mem_nhds hx] with y hy
      exact dyadic_reference_nonzero l k (SelectedWaveRegularityData.strip_subset_fullDomain hy)
    have hza : amplitude request l k (reference l) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [ha, hne] with y hy hn
      exact (smul_eq_zero.mp ((amplitude_factor request l k _ y).symm.trans hy)).resolve_left hn
    refine ⟨hza, ?_, ?_⟩
    · filter_upwards [hp, hne] with y hy hn
      exact (smul_eq_zero.mp ((pressure_factor request l k _ y).symm.trans hy)).resolve_left hn
    · filter_upwards [hza] with y hy
      simp only [potential, hy, CurlClassBounds.normalCoefficient, CurlClassBounds.normalCross,
        map_zero, smul_zero]

/-- The field `f` at the label's own reference band, and zero at every other band. The band is
frozen only discretely, at that reference. -/
noncomputable def ownField {E : Type} [Zero E]
    (f : Label B N0 → Copy → ℕ → Full → E)
    (i : Label B N0 × Copy) (n : ℕ) (x : Full) : E :=
  if n = reference i.1 then f i.1 i.2 n x else 0

/-- `ownField` at the reference band. -/
theorem ownField_reference {E : Type} [Zero E]
    (f : Label B N0 → Copy → ℕ → Full → E) (i : Label B N0 × Copy) :
    ownField f i (reference i.1) = f i.1 i.2 (reference i.1) := by
  funext x
  exact ite_eq_left rfl

/-- `ownField` vanishes away from the reference band. -/
theorem ownField_other {E : Type} [Zero E]
    (f : Label B N0 → Copy → ℕ → Full → E) (i : Label B N0 × Copy)
    {n : ℕ} (hn : n ≠ reference i.1) : ownField f i n = fun _ ↦ 0 := by
  funext x
  exact ite_eq_right hn

/-- Uniform local jets on the phase cells, together with the own-cell alternative, put `ownField f`
in a uniform label class. -/
theorem ownField_uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Label B N0 → Copy → ℕ → Full → E} {α : ℝ}
    {w : Label B N0 → ℕ → Full → ℝ}
    (hw : ∀ l n x, x ∈ fullStrip.domain → 0 ≤ w l n x)
    (hf : PeriodizedWaveBounds.UniformLocalJets fullStrip w α phaseCell (fun l n k ↦ f l k n))
    (hc : ∀ l k x, x ∈ fullStrip.domain →
      x ∈ phaseCell l (reference l) k ∨ f l k (reference l) =ᶠ[𝓝 x] fun _ ↦ 0) :
    LabelSumBounds.UniformClass fullStrip (fun i ↦ w i.1) α (ownField f) := by
  classical
  refine ⟨fun i ↦ hw i.1, ?_, ?_⟩
  · intro i n x hx
    by_cases hn : n = reference i.1
    · subst n
      rw [ownField_reference]
      rcases hc i.1 i.2 x hx with hcell | hz
      · exact (hf.smooth i.1 _ i.2 x hx hcell).contDiffWithinAt
      · exact (contDiffAt_const.congr_of_eventuallyEq hz).contDiffWithinAt
    · rw [ownField_other f i hn]
      exact contDiffWithinAt_const
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.bounds m
    refine ⟨C, hC, p, fun i n x hx j hj ↦ ?_⟩
    by_cases hn : n = reference i.1
    · subst n
      rw [ownField_reference]
      rcases hc i.1 i.2 x hx with hcell | hz
      · exact hb i.1 _ i.2 x hx hcell j hj
      · rw [(hz.iteratedFDeriv ℝ j).self_of_nhds]
        simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using
          majorant_nonneg fullStrip (w i.1) α hC p (reference i.1) x (hw i.1 _ x hx)
    · rw [ownField_other f i hn]
      simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact majorant_nonneg fullStrip (w i.1) α hC p n x (hw i.1 n x hx)

/-- The own-band unmasked potential and pressure are in a uniform label class. -/
theorem own_potential_pressure_class {β : ℝ} {request : ℕ → Full → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) β (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    LabelSumBounds.UniformClass fullStrip
      (fun (i : Label B N0 × Copy) n x ↦ Real.sqrt (fullStrip.zeta x) * envelope i.1 n x) (β + 1)
      (ownField (potential request)) ∧
    LabelSumBounds.UniformClass fullStrip
      (fun (i : Label B N0 × Copy) n x ↦ Real.sqrt (fullStrip.zeta x) * envelope i.1 n x) (β + 1)
      (ownField (pressure request)) := by
  have hw (l : Label B N0) n x (_ : x ∈ fullStrip.domain) :=
    mul_nonneg (Real.sqrt_nonneg (fullStrip.zeta x))
      (SelectedPrimaryBounds.fullEnvelope_nonneg (l.2, l.1) n x)
  exact ⟨ownField_uniform hw (potential_jets hR) fun l k x hx ↦
      (own_phaseCell_or_zero request l k hx).imp id fun hh ↦ hh.2.2,
    ownField_uniform hw (localized_jets hR).2 fun l k x hx ↦
      (own_phaseCell_or_zero request l k hx).imp id fun hh ↦ hh.2.1⟩

/-- Outside the primary radial interval the own-band unmasked amplitude, pressure and potential
vanish. -/
theorem own_zero_outside (request : ℕ → Full → Vec2)
    (l : Label B N0) (k : Copy) {x : Full}
    (hx : x ∈ SelectedWaveRegularity.fullDomain standardRegion)
    (hout : SelectedWaveRegularityData.radius x ∉ Ioo
      (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)) :
    amplitude request l k (reference l) x = 0 ∧ pressure request l k (reference l) x = 0 ∧
      potential request l k (reference l) x = 0 := by
  have hz :=
    SelectedWaveRegularityData.signed_raw_zero_outside l SelectedPrimaryBounds.strip request
      (reference l) k hx hout
  have hne := dyadic_reference_nonzero l k hx
  have hza :=
    (smul_eq_zero.mp ((raw_amplitude_factor request l k _ x).symm.trans hz.1)).resolve_left hne
  have hzp :=
    (smul_eq_zero.mp ((raw_pressure_factor request l k _ x).symm.trans hz.2)).resolve_left hne
  simp only [amplitude, pressure, potential, hza, hzp, CurlClassBounds.normalCoefficient,
    CurlClassBounds.normalCross, map_zero, smul_zero, and_self]

end NavierStokes.SelectedSignedUnmaskedBounds
