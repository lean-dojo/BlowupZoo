/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Particular.Data.Background
import NavierStokes.Original.Actual.Carrier.Geometry

/-!
# Particular background on the full retained carrier

The particular solve of Proposition 7.2 in the paper is driven by the retained source of
the fixed primary wave. The retained source mask gives the padded native scale interval
`(1/4, 4)`, which is wider than the dyadic band `[1/2, 2]` of §6.1. The padded cells use its
phase carrier and closed clock core without adding the narrower dyadic mask of the original
primary coefficient support. On these larger cells the phase normal stays in a fixed range, the
material defect of (7.9) has local bounds, and the inverse frequency gains the half power, which
together give the input bounds of the background family.

## Main definitions

* `cells`: the padded cells `SelectedPrimaryBounds.paddedCell` pulled back to native points.

## Main results

* `padded_normal_local`: the local bounds on the chart normal.
* `padded_defect_local`: the local bounds on the material defect.
* `full_background_inputs`, `patch_background_inputs`: the background input bounds.
* `background_inverse_frequency`: the half-power gain of the inverse frequency.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.1: the phase normal and the transport defect (7.9) on the padded cells.
-/

noncomputable section

namespace NavierStokes.ParticularPaddedBackground

open Set Function Filter WeightedClasses PhaseJetBounds
open LinearWaveBounds LocalizedWaveBounds CorrectionState CorrectionStep
open CorrectionInitialization SelectedPrimaryBounds
open scoped Topology ContDiff

variable {B N0 : ℕ}

/-- The padded cells pulled back to native points. -/
noncomputable def cells (n : ℕ) (i : CopyIndex B N0) : Set SelectedParticularBackground.Native :=
  SelectedParticularBackground.nativeToFull ⁻¹' paddedCell n i

/-- On a padded cell the chart coordinate `q` lies in `(1/4, 4)`. -/
private theorem padded_q (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {n : ℕ} {i : CopyIndex B N0} {x : SelectedPrimary.FullPoint}
    (hc : x ∈ paddedCell n i) :
    SimilarityHomogeneity.chartQ SelectedPrimary.h (fullCopy i.1 n i.2 x).1 ∈
      Ioo (1 / 4 : ℝ) 4 :=
  (SelectedCarrierGeometry.positive_chart_bounds_of_mem_carrier hN i.1.2 hc.2.1).2.2.2.2.1

/-- A padded cell point maps into the padded region of the reduced jet domain. -/
private theorem padded_maps (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {n : ℕ} {i : CopyIndex B N0} {x : SelectedPrimary.FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ paddedCell n i) :
    ((fullCopy i.1 n i.2 x).1, (fullCopy i.1 n i.2 x).2.2) ∈
      (SelectedPhaseDefect.reducedJetDomain SelectedPhaseDefect.paddedRegion).carrier i.1 := by
  have hr := copyPoint_radial i.1 n i.2 (x := SelectedSignedGeometry.meanEquiv.symm x.1) hx
  apply SelectedPhaseDefect.native_reduced_domain_mem SelectedPhaseDefect.paddedRegion i.1.1 i.1.2
      hc.2.1
  · apply (BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
      SelectedPhaseDefect.paddedRegion
      (BaseContextAssembly.insertSlow (fullCopy i.1 n i.2 x).1)).mpr
    exact ⟨⟨hr.1, padded_q hN hc⟩, hr.2⟩
  · simp only [SelectedPrimary.length_sign i.1.1 i.1.2]
    exact hc.2.2.2

/-! ## The normal and material defect on the larger cells -/

/-- The normal scale has local unweighted bounds on the padded cells. -/
private theorem padded_normalScale_local :
    LocalUnweighted fullStrip (paddedCell (B := B) (N0 := N0)) 0
    (fun n i (_ : SelectedPrimary.FullPoint) ↦ normalScale i.1 n) := by
  apply localUnweighted_const normalUpper_pos.le
  intro n i x _ hx
  have h := normalScale_bounds hx.1
  rw [abs_of_pos (normalLower_pos.trans_le h.1)]
  exact h.2

/-- The chart normal has local unweighted bounds on the padded cells. -/
private theorem padded_normal_local (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    LocalUnweighted fullStrip (paddedCell (B := B) (N0 := N0)) 0
      (fun n i ↦ chartNormal i.1 n) := by
  have hn := LocalizedWaveBounds.unweighted_smul
    (padded_normalScale_local (B := B) (N0 := N0))
    (polynomial_on_cells (fun _ _ ↦ subset_rfl) (padded_maps hN)
      (jointPhase_jets SelectedPhaseDefect.paddedRegion).1)
  have hn' : LocalUnweighted fullStrip (paddedCell (B := B) (N0 := N0)) 0
      (fun n i x ↦ normalScale i.1 n • (jointPhase (B := B) (N0 := N0)).normal i.1
        ((fullCopy i.1 n i.2 x).1, (fullCopy i.1 n i.2 x).2.2)) := by grind
  exact hn'.congr_germ (fun _ _ _ hx hc ↦ (chart_normal_germ hx hc).symm)

/-- The material defect has local bounds of exponent one on the padded cells. -/
private theorem padded_defect_local
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) : LocalizedWaveBounds.LocalUnweighted
    fullStrip (paddedCell (B := B) (N0 := N0)) 1
    (fun n i ↦ SelectedPhaseDefect.defect i.1.1 i.1.2 n) := by
  have hweight : LocalizedWaveBounds.LocalUnweighted fullStrip (paddedCell (B := B) (N0 := N0)) 0
      (fun n i (_ : SelectedPrimary.FullPoint) ↦ SelectedPhaseDefect.materialWeight i.1.2 n) := by
    apply localUnweighted_const (show 0 ≤ SelectedPhaseDefect.materialWeightBound by
      have h0 := SelectedSignedGeometry.powerBound_one (SelectedPrimary.h / 2 + 1 / 2)
      have h1 :=
        SelectedSignedGeometry.powerBound_one
          (CoordinateAlgebra.A SelectedPrimary.h - SelectedPrimary.h)
      unfold SelectedPhaseDefect.materialWeightBound
      positivity)
    intro n i x _ hc
    obtain ⟨hp, hu⟩ := SelectedPhaseDefect.active_materialWeight_bound i.1.2 n hc.1.2
    simpa only [abs_of_pos hp] using hu
  have hr := polynomial_on_cells (fun _ _ ↦ subset_rfl) (padded_maps hN)
    (SelectedPhaseDefect.native_reduced_polynomial (B := B) (N0 := N0)
      SelectedPhaseDefect.paddedRegion)
  have hm :=
    (LocalizedWaveBounds.unweighted_mul hweight hr).band_smul
      (LinearWaveBounds.band_epsilon fullStrip)
  have hm' : LocalizedWaveBounds.LocalUnweighted fullStrip (paddedCell (B := B) (N0 := N0)) 1
      (fun n i x ↦ ChartScales.epsilon SelectedPrimary.h n *
          SelectedPhaseDefect.materialWeight i.1.2 n *
        SelectedPhaseDefect.reducedExpression i.1.1 i.1.2 n i.2 x) := by
    simp only [zero_add, smul_eq_mul, mul_assoc,
        SelectedPhaseDefect.reducedExpression_eq_native] at hm ⊢
    exact hm
  apply hm'.congr_germ
  intro n i x hx hc
  apply Filter.EventuallyEq.symm
  apply SelectedPhaseDefect.active_copy_defect_germ i.1.1 i.1.2 n hc.1.2 i.2 hx hc.2.1
  rw [← clock_eq i.1]
  exact hc.2.2


/-! ## Zero input slots and the unchanged native carrier -/

/-- The background family satisfies the input bounds on the padded cells. -/
private theorem full_background_inputs (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (j : ℤ) (W : ℕ → CopyIndex B N0 → SelectedPrimary.FullPoint → ℝ)
    (hW : ∀ n i x, x ∈ fullStrip.domain → 0 ≤ W n i x) :
    InputBounds fullStrip paddedCell W 0 ChartScales.kappa (directions B)
      (SelectedParticularBackground.zeroRescale (j : ℝ) (cutFamily (B := B) (N0 := N0))) := by
  have ho :=
    CommonBaseContext.context_operator_bounds SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper B region (CommonWindow.index_le_native SelectedPrimary.h)
  refine {
    loss_nonneg := by norm_num [ChartScales.kappa]
    radial_profile := LocalClass.of_global (HarmonicWaveInteraction.class_lift ho.radialProfile)
    radial_scale := ho.radialFrequency
    fast_scale := ho.fastCoefficient
    frequency_scale :=
      LocalizedWaveBounds.constant_real_mul (LocalClass.band_const carrier_band) (j : ℝ)
    radius := LocalClass.of_global radius_unweighted
    inverse_radius := LocalClass.of_global (HarmonicWaveInteraction.class_lift ho.invRadius)
    radial_base := LocalClass.of_global (HarmonicWaveInteraction.class_lift
      (BaseContextAssembly.radialBase_unweighted SelectedPrimary.certificate
          SelectedPrimary.modulation SelectedPrimary.upper B region))
    frequency_base := LocalClass.of_global (HarmonicWaveInteraction.class_lift
      (BaseContextAssembly.frequencyBase_unweighted SelectedPrimary.certificate
          SelectedPrimary.modulation SelectedPrimary.upper B region))
    axial_base := LocalClass.of_global (HarmonicWaveInteraction.class_lift
      (BaseContextAssembly.axialBase_unweighted SelectedPrimary.certificate
          SelectedPrimary.modulation SelectedPrimary.upper B region))
    radial_base_aux := ?_
    frequency_base_aux := ?_
    axial_base_aux := ?_
    normal := ?_
    defect := ?_
    amplitude :=
      fun _ ↦ LocalClass.zero (fun n i x hx ↦ mul_nonneg (Real.sqrt_nonneg _) (hW n i x hx))
    pressure := LocalClass.zero (fun n i x hx ↦ mul_nonneg (Real.sqrt_nonneg _) (hW n i x hx)) }
  · intro n i x _ _
    exact Filter.Eventually.of_forall (fderiv_comp_slowCoordinates_auxiliary B
      (BaseContextAssembly.radialSlow SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B n))
  · intro n i x _ _
    exact Filter.Eventually.of_forall (fderiv_comp_slowCoordinates_auxiliary B
      (PrimaryGeometryAssembly.frequency SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B n))
  · intro n i x _ _
    exact Filter.Eventually.of_forall (fderiv_comp_slowCoordinates_auxiliary B
      (PrimaryGeometryAssembly.axial SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B n))
  · rw [SelectedParticularBackground.zeroRescale_normal, cutFamily_normal_eq]
    exact padded_normal_local hN
  · rw [SelectedParticularBackground.zeroRescale_defect, cutFamily_defect_eq]
    exact padded_defect_local hN

/-- Background inputs for `residualCarrier`, controlled on every retained padded
cell. No dyadic mask or additional support hypothesis is imposed. -/
theorem patch_background_inputs (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (b : SignedLabel B N0 → HarmonicBlock CyclePoint)
    (hb : ∀ l, LabelSumBounds.SameCarrier (b l) (SelectedParticularBackground.primaryBlock l))
    (j : ℤ) (W : ℕ → CopyIndex B N0 → SelectedParticularBackground.Native → ℝ)
    (hW : ∀ n i x, x ∈ SelectedParticularBackground.nativeStrip.domain → 0 ≤ W n i x) :
    InputBounds SelectedParticularBackground.nativeStrip cells W 0 ChartScales.kappa
      (SelectedParticularBackground.directions B)
        (SelectedParticularBackground.backgroundFamily b j) := by
  rw [SelectedParticularBackground.backgroundFamily_eq b hb j]
  let Wfull : ℕ → CopyIndex B N0 → SelectedPrimary.FullPoint → ℝ :=
    fun n i x ↦ W n i (SelectedParticularBackground.nativeToFull.symm x)
  have hWfull : ∀ n i x, x ∈ fullStrip.domain → 0 ≤ Wfull n i x := by
    intro n i x hx
    apply hW
    change SelectedParticularBackground.nativeToFull
        (SelectedParticularBackground.nativeToFull.symm x) ∈
      fullStrip.domain
    simpa only [SelectedParticularBackground.nativeToFull.apply_symm_apply] using hx
  have hh :=
    SelectedParticularBackground.inputBounds_reindex SelectedParticularBackground.nativeToFull
    (full_background_inputs hN j Wfull hWfull)
  simp only [Wfull, SelectedParticularBackground.nativeToFull.symm_apply_apply] at hh
  exact hh

/-- The background normal lies between the normal floor and ceiling on the native
cells. -/
theorem background_normal_range
    (b : SignedLabel B N0 → HarmonicBlock CyclePoint)
    (hb : ∀ l, LabelSumBounds.SameCarrier (b l) (SelectedParticularBackground.primaryBlock l))
      (j : ℤ)
    {n : ℕ} {i : CopyIndex B N0} {x : SelectedParticularBackground.Native}
    (hx : x ∈ SelectedParticularBackground.nativeStrip.domain) (hi : x ∈ cells n i) :
    normalFloor B N0 ≤ ‖(SelectedParticularBackground.backgroundFamily b j).normal
      SelectedParticularBackground.nativeStrip (SelectedParticularBackground.directions B) n i x‖ ∧
    ‖(SelectedParticularBackground.backgroundFamily b j).normal
      SelectedParticularBackground.nativeStrip
      (SelectedParticularBackground.directions B) n i x‖ ≤ normalCeiling B N0 := by
  rw [SelectedParticularBackground.background_normal b hb j]
  exact chart_normal_range hx hi

/-- The inverse frequency of the background family has exponent `1/2` on the native
cells. -/
theorem background_inverse_frequency
    (b : SignedLabel B N0 → HarmonicBlock CyclePoint)
    (hb : ∀ l, LabelSumBounds.SameCarrier (b l) (SelectedParticularBackground.primaryBlock l))
      (j : ℤ) :
    LocalUnweighted SelectedParticularBackground.nativeStrip (cells (B := B) (N0 := N0)) (1 / 2 : ℝ)
      (fun n i (_ : SelectedParticularBackground.Native) ↦
        1 / (SelectedParticularBackground.backgroundFamily b j).frequency n i) := by
  have hh : LocalUnweighted SelectedParticularBackground.nativeStrip (cells (B := B) (N0 := N0))
      (1 / 2 : ℝ)
      (fun n _ (_ : SelectedParticularBackground.Native) ↦
        1 / (ChartScales.carrier SelectedPrimary.h n : ℝ)) :=
    LocalClass.band_const inverse_carrier_band
  apply (LocalizedWaveBounds.constant_real_mul hh ((j : ℝ)⁻¹)).congr
  intro n i _
  change (j : ℝ)⁻¹ * (1 / (ChartScales.carrier SelectedPrimary.h n : ℝ)) =
    1 / (SelectedParticularBackground.carrier b j i.1).frequency n
  rw [SelectedParticularBackground.carrier_frequency b hb j]
  simp only [one_div, mul_inv_rev]
  ring

end NavierStokes.ParticularPaddedBackground
