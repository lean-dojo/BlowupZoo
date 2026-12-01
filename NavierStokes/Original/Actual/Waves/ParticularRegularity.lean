/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Waves.RegularityData

/-!
# Regularity of the particular waves

The edge continuation of `NavierStokes.Actual.Waves.RegularityData` in the coordinates of the
particular solver. The chart to those coordinates is an isometry, so class bounds again give
smoothness with zero edge jets (`particular_full_regular_of_class`), and the particular copies,
their normal fields, phases and modes are smooth, supported in the radial window and periodic
under the deck translations. Closed support and continuity then give zero values on the radial
faces, and on ordered bands the signed coefficients are invariant under the deck shifts.

## Main definitions

* `particularCopies`: the particular copy family of a label and a mode.
* `particularNormal`: the normalized vector-potential coefficient of the particular common
  amplitude.

## Main results

* `particular_full_regular_of_class`: class bounds give smoothness with zero edge jets in the
  particular coordinates.
* `particular_mode_periodic`: the particular modes are periodic under the deck translations.
* `zero_on_radial_faces`: a continuous function supported in the closed radial window vanishes
  on its faces.
* `signed_coefficient_translations`: on ordered bands the signed coefficients are invariant
  under the deck shifts.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.SelectedWaveRegularityData

open Set Function Filter WeightedClasses HarmonicCalculus
open CorrectionInitialization CommonCoverSolve TorusInverse
open scoped Topology ContDiff BigOperators

variable {B N0 : ℕ}

/-- The full strip in the coordinates of the particular solver. -/
noncomputable def particularFullStrip : StripData SelectedWaveRegularity.ParticularSpace :=
  ParticularWaveBounds.reindexStrip SelectedWaveRegularity.particularChart.symm
    SelectedSignedStageControls.fullStrip

/-- `full_regular_of_class` in the particular coordinates: the chart is an isometry, so
derivative norms and the flat weight are unchanged. -/
theorem particular_full_regular_of_class {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → SelectedWaveRegularity.ParticularSpace → E} {α : ℝ}
    (hf : MemClass particularFullStrip (fun _ x ↦ Real.sqrt (particularFullStrip.zeta x)) α f)
    (hz : ∀ n z, z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion →
      radius (SelectedWaveRegularity.particularChart.symm z) ∉
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f n z = 0)
    (n : ℕ) :
    ContDiffOn ℝ ∞ (f n)
      (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion) ∧
      ∀ m z, z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
          SelectedPrimary.standardRegion →
        (radius (SelectedWaveRegularity.particularChart.symm z) =
          PrimaryTargetBounds.leftRadius SelectedPrimary.nominal ∨
         radius (SelectedWaveRegularity.particularChart.symm z) =
           PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) →
        iteratedFDeriv ℝ m (f n) z = 0 := by
  -- Pulled back through the chart, `f` is a class member of the full strip with the same exponent.
  have hpull : MemClass SelectedSignedStageControls.fullStrip
      (fun _ x ↦ Real.sqrt (SelectedSignedStageControls.fullStrip.zeta x)) α
      (fun n x ↦ f n (SelectedWaveRegularity.particularChart x)) := by
    have hmem (x) (hx : x ∈ SelectedSignedStageControls.fullStrip.domain) :
        SelectedWaveRegularity.particularChart x ∈ particularFullStrip.domain := by
      change SelectedWaveRegularity.particularChart.symm
          (SelectedWaveRegularity.particularChart x) ∈
        SelectedSignedStageControls.fullStrip.domain
      simpa only [LinearIsometryEquiv.symm_apply_apply] using hx
    refine ⟨fun _ _ _ ↦ Real.sqrt_nonneg _, fun n ↦ (hf.smooth n).comp
      SelectedWaveRegularity.particularChart.contDiff.contDiffOn hmem, fun m ↦ ?_⟩
    obtain ⟨C, hC, p, hbound⟩ := hf.bounds m
    refine ⟨C, hC, p, fun n x hx j hj ↦ ?_⟩
    rw [StateReindex.norm_iteratedFDeriv_pull]
    have hh := hbound n (SelectedWaveRegularity.particularChart x) (hmem x hx) j hj
    simpa only [majorant, particularFullStrip, ParticularWaveBounds.reindexStrip,
      StripData.growth, LinearIsometryEquiv.symm_apply_apply] using hh
  have hs := full_regular_of_class hpull
    (fun m x hx ho ↦ hz m (SelectedWaveRegularity.particularChart x)
      (by simpa only [SelectedWaveRegularity.nativeDomain, mem_preimage,
        LinearIsometryEquiv.symm_apply_apply] using hx)
      (by simpa only [LinearIsometryEquiv.symm_apply_apply] using ho)) n
  constructor
  · have hh := hs.1.comp (s := SelectedWaveRegularity.nativeDomain
        SelectedWaveRegularity.particularChart SelectedPrimary.standardRegion)
      SelectedWaveRegularity.particularChart.symm.contDiff.contDiffOn (fun _ hz ↦ hz)
    simp only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] at hh ⊢
    exact hh
  · intro m z hz he
    have hj := hs.2 m (SelectedWaveRegularity.particularChart.symm z) hz he
    have hn := StateReindex.norm_iteratedFDeriv_pull SelectedWaveRegularity.particularChart
      (f n) m (SelectedWaveRegularity.particularChart.symm z)
    rw [LinearIsometryEquiv.apply_symm_apply, hj, norm_zero] at hn
    exact norm_eq_zero.mp hn.symm

/-! The particular phase below is the carrier phase of its incoming block. Its equality
with the selected primary phase (`hphase`) is a carrier invariant. -/

/-- The particular copy family of label `l` and mode `j` for the given context, state, block and
coefficients. -/
noncomputable def particularCopies (l : SelectedParticularStageControls.Label B N0)
    (c : CorrectionState.Context (CorrectionStep.CycleSlow × Plane))
    (u : CorrectionState.State (CorrectionStep.CycleSlow × Plane))
    (b : CorrectionState.HarmonicBlock (CorrectionStep.CycleSlow × Plane))
    (G A : HarmonicResidual.BlockCoefficients (CorrectionStep.CycleSlow × Plane)) (j : ℤ) :=
  (SelectedParticularStageControls.canonicalParameters l).copyData c u b G A j

/-- The positive domain in particular coordinates. -/
noncomputable def particularPositive : Set SelectedWaveRegularity.ParticularSpace :=
  SelectedWaveRegularity.particularChart.symm ⁻¹' positiveDomain

/-- The particular chart map to the full coordinates is the inverse of `particularChart`. -/
theorem nativeToFull_eq : SelectedParticularStageControls.nativeToFull =
    SelectedWaveRegularity.particularChart.symm := rfl

/-- The positive domain in particular coordinates is open. -/
theorem particularPositive_open : IsOpen particularPositive :=
  positiveDomain_open.preimage SelectedWaveRegularity.particularChart.symm.continuous

/-- On the positive domain the phase normal of the particular background is the signed phase normal
read through the chart. -/
theorem particular_native_normal (l : SelectedParticularStageControls.Label B N0) (n : ℕ)
    {z : SelectedWaveRegularity.ParticularSpace} (hz : z ∈ particularPositive) :
    (SelectedParticularStageControls.background l).normal particularFullStrip
      (SelectedParticularStageControls.directions (B := B)) n z =
      (SelectedPrimary.chartCoefficients l.1 l.2).normal SelectedSignedStageControls.fullStrip
        (SelectedSignedStageControls.parameters (l.2,l.1)).directions n
        (SelectedWaveRegularity.particularChart.symm z) := by
  have hp := ((positive_phase (l.2,l.1) n).contDiffAt
    (positiveDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have he := ParticularWaveBounds.phaseNormal_reindex SelectedParticularStageControls.nativeToFull
    ((SelectedPrimary.chartCoefficients l.1 l.2).radius n)
    ((SelectedSignedStageControls.parameters (l.2,l.1)).directions.radialField n)
    (fun _ ↦ (SelectedSignedStageControls.parameters (l.2,l.1)).directions.angular)
    ((SelectedSignedStageControls.parameters (l.2,l.1)).directions.axialField
      SelectedSignedStageControls.fullStrip n) hp
  simp only [SelectedParticularStageControls.background, SelectedParticularStageControls.directions,
    SelectedSignedStageControls.parameters, LinearWaveBounds.WaveCoefficients.normal,
    ParticularWaveBounds.reindexCoefficients, ParticularWaveBounds.reindex_radialField,
      nativeToFull_eq] at he ⊢
  exact he

/-- A family vanishing outside the open radial window has zero germs outside the closed window, in
particular coordinates. -/
theorem particular_zero_germ {E : Type} [NormedAddCommGroup E]
    (f : ℕ → SelectedWaveRegularity.ParticularSpace → E)
    (hz : ∀ n z, z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion →
      radius (SelectedWaveRegularity.particularChart.symm z) ∉
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f n z = 0)
    (n : ℕ) {z : SelectedWaveRegularity.ParticularSpace}
    (hm : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    (ho : radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    f n =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hΩ :=
    SelectedWaveRegularity.nativeDomain_open SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion
  have hc := ((radius_smooth.comp SelectedWaveRegularity.particularChart.symm.contDiff.contDiffOn
    (fun _ hx ↦ hx)).contDiffAt (hΩ.mem_nhds hm)).continuousAt
  filter_upwards [hΩ.mem_nhds hm, hc (isClosed_Icc.isOpen_compl.mem_nhds ho)] with y hy hout
  exact hz n y hy (fun hi ↦ hout ⟨hi.1.le, hi.2.le⟩)

/-- `smooth_of_positive_or_zero` in particular coordinates. -/
theorem particular_smooth_of_positive_or_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SelectedWaveRegularity.ParticularSpace → E}
    (hp : ContDiffOn ℝ ∞ f particularPositive)
    (hz : ∀ z, z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion → z.1.1.1 ≤ 0 → f =ᶠ[𝓝 z] fun _ ↦ 0) :
    ContDiffOn ℝ ∞ f (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion) := by
  have hs : ContDiffOn ℝ ∞ (fun x ↦ f (SelectedWaveRegularity.particularChart x))
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) := by
    apply smooth_of_positive_or_zero
    · exact hp.comp SelectedWaveRegularity.particularChart.contDiff.contDiffOn
        (fun x hx ↦ by simpa only [particularPositive, mem_preimage,
          LinearIsometryEquiv.symm_apply_apply] using hx)
    · intro x hx hr
      exact (hz (SelectedWaveRegularity.particularChart x)
        (by simpa only [SelectedWaveRegularity.nativeDomain, mem_preimage,
          LinearIsometryEquiv.symm_apply_apply] using hx) hr).comp_tendsto
        SelectedWaveRegularity.particularChart.continuous.continuousAt
  have hh := hs.comp (s := SelectedWaveRegularity.nativeDomain
      SelectedWaveRegularity.particularChart SelectedPrimary.standardRegion)
    SelectedWaveRegularity.particularChart.symm.contDiff.contDiffOn (fun _ hx ↦ hx)
  simp only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] at hh ⊢
  exact hh

section CoefficientDeck

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [NormedSpace ℝ D] in
/-- The common pressure `∑' i, ψᵢ pᵢ` is invariant when the shift permutes the copy cutoffs and
pressures. -/
private theorem common_pressure_translation (a : PeriodizedWaveBounds.CopyData D I)
    {Ω : Set D} {v : D} (n : ℕ) (e : I ≃ I)
    (hcut : ∀ i x, x ∈ Ω → a.cutoff n (e i) (x + v) = a.cutoff n i x)
    (hp : ∀ i x, x ∈ Ω → a.pressure n (e i) (x + v) = a.pressure n i x) :
    SelectedWaveRegularity.TranslationOn Ω v (a.common.pressure n) := by
  intro x hx
  change (∑' i, (a.cutoff n i (x+v) : ℂ) * a.pressure n i (x+v)) =
    ∑' i, (a.cutoff n i x : ℂ) * a.pressure n i x
  rw [← e.tsum_eq]
  exact tsum_congr (fun i ↦ by rw [hcut i x hx, hp i x hx])

/-- The global Gaussian of a copy family is invariant when the shift permutes the copy
cutoffs and amplitudes and the source is invariant. -/
private theorem common_gaussian_translation (a : PeriodizedWaveBounds.CopyData D I)
    (d : LinearWaveBounds.GraphDirections D) {Ω : Set D} {v : D} (hΩ : IsOpen Ω)
    (n : ℕ) (e : I ≃ I)
    (hcut : ∀ i x, x ∈ Ω → a.cutoff n (e i) (x + v) = a.cutoff n i x)
    (ha : ∀ i x, x ∈ Ω → a.amplitude n (e i) (x + v) = a.amplitude n i x)
    (hf : SelectedWaveRegularity.TranslationOn Ω v (a.source n)) :
    SelectedWaveRegularity.TranslationOn Ω v (a.globalGaussian d n) := by
  have hd (i : I) (x : D) (hx : x ∈ Ω) :
      fderiv ℝ (a.cutoff n (e i)) (x+v) = fderiv ℝ (a.cutoff n i) x := by
    have he : (fun y ↦ a.cutoff n (e i) (y+v)) =ᶠ[𝓝 x] a.cutoff n i := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hcut i y hy
    simpa only [fderiv_comp_add_right] using he.fderiv_eq (𝕜 := ℝ)
  intro x hx
  have hc : a.cutoffSum n (x+v) = a.cutoffSum n x := by
    change (∑' i, a.cutoff n i (x+v)) = ∑' i, a.cutoff n i x
    rw [← e.tsum_eq]
    exact tsum_congr (fun i ↦ hcut i x hx)
  have ht : a.globalTail d n (x+v) = a.globalTail d n x := by
    change (∑' i, a.localTail d n i (x+v)) = ∑' i, a.localTail d n i x
    rw [← e.tsum_eq]
    apply tsum_congr
    intro i
    simp only [PeriodizedWaveBounds.CopyData.localTail,
        LinearWaveBounds.GraphDirections.fastDerivative,
      HarmonicCalculus.along, LinearWaveBounds.GraphDirections.fastField, hd i x hx, ha i x hx]
  simp only [PeriodizedWaveBounds.CopyData.globalGaussian, ht, hc, hf x hx]

end CoefficientDeck

section ParticularCoefficients

variable (l : SelectedParticularStageControls.Label B N0)
  (c : CorrectionState.Context (CorrectionStep.CycleSlow × Plane))
  (u : CorrectionState.State (CorrectionStep.CycleSlow × Plane))
  (b : CorrectionState.HarmonicBlock (CorrectionStep.CycleSlow × Plane))
  (G A : HarmonicResidual.BlockCoefficients (CorrectionStep.CycleSlow × Plane)) (j : ℤ)

/-- The normalized vector-potential coefficient of the particular common amplitude in band `n`. -/
noncomputable def particularNormal (n : ℕ) :
    SelectedWaveRegularity.ParticularSpace → ComplexVector :=
  CurlClassBounds.coefficient ((particularCopies l c u b G A j).background.radius n)
    ((SelectedParticularStageControls.canonicalParameters l).directions.radialField n)
    (fun _ ↦ (SelectedParticularStageControls.canonicalParameters l).directions.angular)
    ((SelectedParticularStageControls.canonicalParameters l).directions.axialField
      particularFullStrip n)
    ((particularCopies l c u b G A j).background.phase n)
    ((particularCopies l c u b G A j).common.amplitude n)

variable
  (hphase : (particularCopies l c u b G A j).background.phase =
    (SelectedParticularStageControls.background l).phase)
  {α : ℝ}
  (ha : MemClass particularFullStrip (fun _ z ↦ Real.sqrt (particularFullStrip.zeta z)) α
    (particularCopies l c u b G A j).common.amplitude)
  (hz : ∀ n z, z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion →
    radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) →
      (particularCopies l c u b G A j).common.amplitude n z = 0)

include hphase ha hz in
/-- The particular normal coefficient is smooth on the native domain. -/
theorem particular_normal_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ (particularNormal l c u b G A j n)
      (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion) := by
  have he (z) (hm : z ∈ particularPositive) :
      (particularCopies l c u b G A j).background.normal particularFullStrip
        (SelectedParticularStageControls.canonicalParameters l).directions n z =
      (SelectedPrimary.chartCoefficients l.1 l.2).normal SelectedSignedStageControls.fullStrip
        (SelectedSignedStageControls.parameters (l.2,l.1)).directions n
        (SelectedWaveRegularity.particularChart.symm z) := by
    unfold LinearWaveBounds.WaveCoefficients.normal
    rw [hphase]
    exact particular_native_normal l n hm
  apply particular_smooth_of_positive_or_zero
  · have hN := (CurlClassBounds.phaseNormal_contDiffOn (positive_geometry (l.2,l.1) n)
        (positive_phase (l.2,l.1) n)).comp (s := particularPositive)
      SelectedWaveRegularity.particularChart.symm.contDiff.contDiffOn (fun _ hx ↦ hx)
    apply CurlClassBounds.normalCoefficient_contDiffOn
      (hN.congr (fun z hm ↦ he z hm))
      (((particular_full_regular_of_class ha hz n).1).mono (fun _ hx ↦ hx.1))
    intro z hm
    rw [he z hm]
    exact SelectedPrimaryCoherence.piece_normal_ne SelectedPrimary.standardRegion l.1 l.2 n hm.2
  · intro z hm hr
    filter_upwards [particular_zero_germ _ hz n hm (radius_notMem_Icc_of_nonpos hm hr)] with y hy
    simp only [particularNormal, CurlClassBounds.coefficient, hy,
      PeriodizedWaveBounds.normalCoefficient_zero]

include hz in
/-- Outside the closed radial window the corrected particular amplitude has a zero germ. -/
private theorem particular_corrected_zero_germ (n : ℕ) {z : SelectedWaveRegularity.ParticularSpace}
    (hm : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    (ho : radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) :
    ((particularCopies l c u b G A j).commonCorrected particularFullStrip
      (SelectedParticularStageControls.canonicalParameters l).directions).amplitude n =ᶠ[𝓝 z]
        fun _ ↦ 0 := by
  have hh := ParticularWaveAssembly.realizedCoefficient_germ (particular_zero_germ _ hz n hm ho)
    ((particularCopies l c u b G A j).background.frequency n)
    ((particularCopies l c u b G A j).background.radius n)
    ((SelectedParticularStageControls.canonicalParameters l).directions.radialField n)
    (fun _ ↦ (SelectedParticularStageControls.canonicalParameters l).directions.angular)
    ((SelectedParticularStageControls.canonicalParameters l).directions.axialField
      particularFullStrip n)
    ((particularCopies l c u b G A j).background.phase n)
  simp only [PeriodizedWaveBounds.realizedCoefficient_zero] at hh ⊢
  exact hh

include hphase ha hz in
/-- The corrected particular amplitude is smooth on the native domain. -/
theorem particular_corrected_smooth (n : ℕ) :
    ContDiffOn ℝ ∞
      (((particularCopies l c u b G A j).commonCorrected particularFullStrip
        (SelectedParticularStageControls.canonicalParameters l).directions).amplitude n)
      (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion) := by
  apply particular_smooth_of_positive_or_zero
  · -- The signed cylindrical frame, read through the chart, is smooth on the positive domain.
    let e := SelectedParticularStageControls.nativeToFull
    have hmap : MapsTo e particularPositive positiveDomain := fun _ hz ↦ hz
    have hG := positive_geometry (l.2,l.1) n
    have hrad : ContDiffOn ℝ ∞ ((SelectedParticularStageControls.directions (B := B)).radialField n)
        particularPositive := by
      have hs := e.symm.contDiff.comp_contDiffOn (hG.radial_smooth.comp e.contDiff.contDiffOn hmap)
      simp only [SelectedParticularStageControls.directions,
        ParticularWaveBounds.reindex_radialField,
        Function.comp_def, e] at hs ⊢
      exact hs
    have hax : ContDiffOn ℝ ∞
        ((SelectedParticularStageControls.directions (B := B)).axialField particularFullStrip n)
        particularPositive := by
      have hs := e.symm.contDiff.comp_contDiffOn (hG.axial_smooth.comp e.contDiff.contDiffOn hmap)
      simp only [SelectedParticularStageControls.directions, Function.comp_def, e] at hs ⊢
      exact hs
    have hc := CurlClassBounds.cylindricalCurl_contDiffOn particularPositive_open
      ((hG.radius_smooth.comp e.contDiff.contDiffOn hmap).inv fun z hz ↦ hG.radius_ne (e z) hz)
      hrad (contDiffOn_const
        (c := (SelectedParticularStageControls.directions (B := B)).angular)) hax
      ((particular_normal_smooth l c u b G A j hphase ha hz n).mono (fun _ hx ↦ hx.1))
    exact ((particular_full_regular_of_class ha hz n).1.mono (fun _ ↦ And.left)).add
      ((hc.const_smul Complex.I).const_smul
        (1 / (particularCopies l c u b G A j).background.frequency n))
  · intro z hm hr
    exact particular_corrected_zero_germ l c u b G A j hz n hm (radius_notMem_Icc_of_nonpos hm hr)

include hphase in
/-- The particular phase is smooth on the positive domain. -/
theorem particular_phase_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ ((particularCopies l c u b G A j).background.phase n) particularPositive := by
  rw [hphase]
  exact (positive_phase (l.2,l.1) n).comp
    SelectedWaveRegularity.particularChart.symm.contDiff.contDiffOn
    (fun _ hx ↦ hx)

include hphase ha hz in
/-- The mode oscillation of the particular copies is angularly smooth on the slow domain. -/
theorem particular_mode_smooth :
    WaveStateRegularity.AngularSmooth
      (PhysicalMeanDomain.slowDomain SelectedPrimary.standardRegion.carrier)
      (SelectedWaveRegularity.modeOscillation (particularCopies l c u b G A j) particularFullStrip
        (SelectedParticularStageControls.canonicalParameters l).directions
          SelectedWaveRegularity.particularChart) := by
  intro n i
  have hs : ContDiffOn ℝ ∞ (fun z ↦ (vectorMode
      ((particularCopies l c u b G A j).background.frequency n)
      ((particularCopies l c u b G A j).background.phase n)
      (((particularCopies l c u b G A j).commonCorrected particularFullStrip
        (SelectedParticularStageControls.canonicalParameters l).directions).amplitude n) z i).re)
      (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion) := by
    apply particular_smooth_of_positive_or_zero
    · exact Complex.reCLM.contDiff.comp_contDiffOn
        (HarmonicCalculus.contDiffOn_mode _ (particular_phase_smooth l c u b G A j hphase n)
          (((contDiffOn_pi.mp (particular_corrected_smooth l c u b G A j hphase ha hz n)) i).mono
            (fun _ hx ↦ hx.1)))
    · intro z hm hr
      filter_upwards [particular_corrected_zero_germ l c u b G A j hz n hm
        (radius_notMem_Icc_of_nonpos hm hr)] with y hy
      simp only [vectorMode, HarmonicCalculus.mode, hy, Pi.zero_apply, zero_mul]
      rfl
  exact hs.comp SelectedWaveRegularity.particularChart.contDiff.contDiffOn
    (fun x hx ↦ by simp only [SelectedWaveRegularity.nativeDomain, mem_preimage,
      LinearIsometryEquiv.symm_apply_apply]; exact hx)

include hz in
/-- The mode oscillation of the particular copies is supported in the radial band. -/
theorem particular_mode_support :
    WaveStateRegularity.WaveSupport SelectedPrimary.standardRegion
      (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
      (SelectedWaveRegularity.modeOscillation (particularCopies l c u b G A j) particularFullStrip
        (SelectedParticularStageControls.canonicalParameters l).directions
          SelectedWaveRegularity.particularChart) := by
  intro n θ i x hx hn
  by_contra hout
  have hq := VariableGaugeMean.qLength_pos SelectedPrimary.standardRegion.coord_pos
    SelectedPrimary.standardRegion.coord_lt_one (SelectedPrimary.standardRegion.time_pos _ hx)
  have hr : radius (SelectedWaveRegularity.particularChart.symm
      (SelectedWaveRegularity.particularChart (x, θ))) ∉
        Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) := by
    rw [LinearIsometryEquiv.symm_apply_apply]
    intro h
    exact hout ⟨by simpa only [mul_comm] using (le_div_iff₀ hq).mp h.1,
      by simpa only [mul_comm] using (div_le_iff₀ hq).mp h.2⟩
  have hm : SelectedWaveRegularity.particularChart (x,θ) ∈
      SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion := by
    simpa only [SelectedWaveRegularity.nativeDomain, mem_preimage,
      LinearIsometryEquiv.symm_apply_apply] using (show (x,θ) ∈
        SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion from ⟨hx, mem_univ _⟩)
  have he := (particular_corrected_zero_germ l c u b G A j hz n hm hr).eq_of_nhds
  apply hn
  simp only [SelectedWaveRegularity.modeOscillation, vectorMode, HarmonicCalculus.mode,
    he, Pi.zero_apply, zero_mul]
  rfl

include hphase in
/-- The oscillatory pressure of the particular mode is smooth on the native domain, for a common
pressure in the strip class vanishing outside the radial window. -/
theorem particular_mode_pressure_smooth {β : ℝ}
    (hp : MemClass particularFullStrip (fun _ z ↦ Real.sqrt (particularFullStrip.zeta z)) β
      (particularCopies l c u b G A j).common.pressure)
    (hzp : ∀ n z, z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion →
      radius (SelectedWaveRegularity.particularChart.symm z) ∉
        Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) →
        (particularCopies l c u b G A j).common.pressure n z = 0) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun x ↦ (HarmonicCalculus.mode
      ((particularCopies l c u b G A j).background.frequency n)
      ((particularCopies l c u b G A j).background.phase n)
      ((particularCopies l c u b G A j).common.pressure n)
        (SelectedWaveRegularity.particularChart x)).re)
      (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) := by
  have hs : ContDiffOn ℝ ∞ (fun z ↦ (HarmonicCalculus.mode
      ((particularCopies l c u b G A j).background.frequency n)
      ((particularCopies l c u b G A j).background.phase n)
      ((particularCopies l c u b G A j).common.pressure n) z).re)
      (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion) := by
    apply particular_smooth_of_positive_or_zero
    · exact Complex.reCLM.contDiff.comp_contDiffOn
        (HarmonicCalculus.contDiffOn_mode _ (particular_phase_smooth l c u b G A j hphase n)
          ((particular_full_regular_of_class hp hzp n).1.mono (fun _ hx ↦ hx.1)))
    · intro z hm hr
      filter_upwards [particular_zero_germ _ hzp n hm (radius_notMem_Icc_of_nonpos hm hr)] with y hy
      simp only [HarmonicCalculus.mode, hy, zero_mul]
      rfl
  exact hs.comp SelectedWaveRegularity.particularChart.contDiff.contDiffOn
    (fun x hx ↦ by simp only [SelectedWaveRegularity.nativeDomain, mem_preimage,
      LinearIsometryEquiv.symm_apply_apply]; exact hx)

/-- In particular coordinates the deck shift by `m` adds the lattice point `m` to the plane
variable. -/
private theorem particular_deck_point (z : SelectedWaveRegularity.ParticularSpace) (m : Frequency) :
    z + SelectedWaveRegularity.particularChart (SelectedWaveRegularity.deckShift m) =
      (z.1, z.2 + TorusAverages.latticePoint m) := by
  change ((z.1.1 + 0, z.1.2 + 0), z.2 + TorusAverages.latticePoint m) = _
  simp only [add_zero]

include hphase in
/-- On an ordered band the phase, the corrected common amplitude, the common pressure and the
global Gaussian of the particular wave of label `l` are invariant under the deck shift by `m`,
given periodicity of its source on the native domain. -/
theorem particular_coefficient_translations
    (n : ℕ) (hn : Ordered (l.2, l.1) n) (m : Frequency)
    (hsource : ∀ z, z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion → CommonCoverSolve.PeriodicAt
          ((particularCopies l c u b G A j).source n) z.1) :
    let a := particularCopies l c u b G A j
    let Ω :=
      SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion
    let v := SelectedWaveRegularity.particularChart (SelectedWaveRegularity.deckShift m)
    SelectedWaveRegularity.TranslationOn Ω v (a.background.phase n) ∧
    SelectedWaveRegularity.TranslationOn Ω v
      ((a.commonCorrected particularFullStrip
        (SelectedParticularStageControls.canonicalParameters l).directions).amplitude n) ∧
    SelectedWaveRegularity.TranslationOn Ω v (a.common.pressure n) ∧
    SelectedWaveRegularity.TranslationOn Ω v
      (a.globalGaussian (SelectedParticularStageControls.canonicalParameters l).directions n) := by
  dsimp only
  let a := particularCopies l c u b G A j
  let p := SelectedParticularStageControls.canonicalParameters l
  let Ω :=
    SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion
  let v := SelectedWaveRegularity.particularChart (SelectedWaveRegularity.deckShift m)
  let e := Equiv.addRight (coverIndex (p.geometry n).gap m)
  have hcut k z (_hz : z ∈ Ω) : a.cutoff n (e k) (z+v) = a.cutoff n k z := by
    rw [show z+v = (z.1,z.2+TorusAverages.latticePoint m) from particular_deck_point z m]
    change p.cutoff n ((p.geometry n).coordinates (k + coverIndex (p.geometry n).gap m)
      (z.2 + TorusAverages.latticePoint m)) = _
    rw [Geometry.coordinates_deck]
    rfl
  have hamp k z (hz : z ∈ Ω) : a.amplitude n (e k) (z+v) = a.amplitude n k z := by
    rw [show z+v = (z.1,z.2+TorusAverages.latticePoint m) from particular_deck_point z m]
    exact ParticularWaveBounds.complexCopyVelocity_deck (ParticularWaveAssembly.angleTangent
      (p.tangent j n))
      (a.source n) (p.geometry n) (p.length_pos n).le k m z.1 (hsource z hz) z.2
  have hpress k z (hz : z ∈ Ω) : a.pressure n (e k) (z+v) = a.pressure n k z := by
    rw [show z+v = (z.1,z.2+TorusAverages.latticePoint m) from particular_deck_point z m]
    exact ParticularWaveBounds.complexCopyPressure_deck (ParticularWaveAssembly.angleTangent
      (p.tangent j n))
      (a.source n) (p.geometry n) (p.length_pos n).le k m (a.background.frequency n) z.1
        (hsource z hz) z.2
  have hR : SelectedWaveRegularity.TranslationOn Ω v (a.background.radius n) := by
    intro z _
    change z.1.1.1 + 0 = z.1.1.1
    exact add_zero _
  have hrad : SelectedWaveRegularity.TranslationOn Ω v (p.directions.radialField n) := by
    intro z _
    have hh := congrArg SelectedWaveRegularity.particularChart
      (radial_deck (l.2,l.1) n m (SelectedWaveRegularity.particularChart.symm z) (mem_univ _))
    simp only [p, v, SelectedParticularStageControls.canonicalParameters,
      SelectedParticularStageControls.directions,
      ParticularWaveBounds.reindex_radialField, ParticularWaveBounds.reindexVector,
      nativeToFull_eq, map_add, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.symm_apply_apply] at hh ⊢
    exact hh
  have hΦ : SelectedWaveRegularity.TranslationOn Ω v (a.background.phase n) := by
    intro z _
    change (particularCopies l c u b G A j).background.phase n (z+v) = _
    rw [hphase]
    change (SelectedPrimary.chartCoefficients l.1 l.2).phase n
      (SelectedWaveRegularity.particularChart.symm (z+v)) = _
    rw [map_add]
    change (SelectedPrimary.chartCoefficients l.1 l.2).phase n
      (SelectedWaveRegularity.particularChart.symm z + SelectedWaveRegularity.deckShift m) = _
    exact phase_deck (l.2,l.1) n hn m (SelectedWaveRegularity.particularChart.symm z) (mem_univ _)
  have hraw := SelectedWaveRegularity.common_amplitude_translation a n e hcut hamp
  refine ⟨hΦ, SelectedWaveRegularity.commonCorrected_translation a particularFullStrip p.directions
    (SelectedWaveRegularity.nativeDomain_open SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    n hR hrad hΦ hraw, common_pressure_translation a n e hcut hpress, ?_⟩
  apply common_gaussian_translation a p.directions
    (SelectedWaveRegularity.nativeDomain_open SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    n e hcut hamp
  intro z hz
  rw [show z+v = (z.1,z.2+TorusAverages.latticePoint m) from particular_deck_point z m]
  exact hsource z hz z.2 m

include hphase in
/-- The particular mode oscillation is deck periodic, given source periodicity on the native domain
and zero germs of the common amplitude on bands that are not ordered. -/
theorem particular_mode_periodic
    (hsource : ∀ n z, z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion →
      CommonCoverSolve.PeriodicAt ((particularCopies l c u b G A j).source n) z.1)
    (hzero : ∀ n, ¬Ordered (l.2,l.1) n → ∀ z,
      z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion →
      (particularCopies l c u b G A j).common.amplitude n =ᶠ[𝓝 z] fun _ ↦ 0) :
    CorrectionStep.OscillationPeriodic SelectedPrimary.standardRegion.carrier
      (SelectedWaveRegularity.modeOscillation (particularCopies l c u b G A j) particularFullStrip
        (SelectedParticularStageControls.canonicalParameters l).directions
          SelectedWaveRegularity.particularChart) := by
  refine SelectedWaveRegularity.mode_periodic _ _ _ _ fun n ↦ ?_
  by_cases hn : Ordered (l.2,l.1) n
  · exact .inl fun m ↦
      let h := particular_coefficient_translations l c u b G A j hphase n hn m (hsource n)
      ⟨h.1, h.2.1⟩
  · refine .inr fun v hv ↦ ?_
    have h := (ParticularWaveAssembly.realizedCoefficient_germ (hzero n hn v hv)
        ((particularCopies l c u b G A j).background.frequency n)
        ((particularCopies l c u b G A j).background.radius n)
        ((SelectedParticularStageControls.canonicalParameters l).directions.radialField n)
        (fun _ ↦ (SelectedParticularStageControls.canonicalParameters l).directions.angular)
        ((SelectedParticularStageControls.canonicalParameters l).directions.axialField
          particularFullStrip n)
        ((particularCopies l c u b G A j).background.phase n)).eq_of_nhds
    simp only [PeriodizedWaveBounds.realizedCoefficient_zero] at h
    exact h

end ParticularCoefficients

/-! Closed support and continuity determine the values on the radial faces. -/

/-- A continuous function on the full domain that vanishes outside the closed radial window also
vanishes on its two faces. -/
private theorem zero_on_radial_faces {E : Type} [NormedAddCommGroup E] {f : FullPoint → E}
    (hf : ContinuousOn f (SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion))
    (hz : ∀ x, x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion →
      radius x ∉ Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f x = 0)
    {x : FullPoint} (hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion)
    (ho : radius x ∉ Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) : f x = 0 := by
  let ell := VariableGaugeMean.qLength (2 * SelectedPrimary.h) x.1.2.1
  have hell : 0 < ell := VariableGaugeMean.qLength_pos SelectedPrimary.standardRegion.coord_pos
    SelectedPrimary.standardRegion.coord_lt_one (SelectedPrimary.standardRegion.time_pos _ hx.1)
  let line : ℝ → FullPoint := fun r ↦ ((r,x.1.2),x.2)
  have hl : Continuous line := (continuous_id.prodMk continuous_const).prodMk continuous_const
  have hg : Continuous (f ∘ line) := hf.comp_continuous hl (fun _ ↦ hx)
  have hlo : Set.EqOn (f ∘ line) (fun _ ↦ 0)
      (Iio (ell * PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)) := by
    intro r hr
    apply hz (line r) hx
    intro hm
    have hR : ell * PrimaryTargetBounds.leftRadius SelectedPrimary.nominal ≤ r := by
      simpa only [mul_comm, Set.mem_Ici] using (le_div_iff₀ hell).mp hm.1
    exact (not_lt_of_ge hR) hr
  have hhi : Set.EqOn (f ∘ line) (fun _ ↦ 0)
      (Ioi (ell * PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) := by
    intro r hr
    apply hz (line r) hx
    intro hm
    have hR : r ≤ ell * PrimaryTargetBounds.rightRadius SelectedPrimary.nominal := by
      simpa only [mul_comm, Set.mem_Iic] using (div_le_iff₀ hell).mp hm.2
    exact (not_lt_of_ge hR) hr
  change (f ∘ line) x.1.1 = 0
  rcases not_and_or.mp ho with hleft | hright
  · apply hlo.closure hg continuous_const
    rw [closure_Iio]
    simpa only [mul_comm, Set.mem_Iic] using (div_le_iff₀ hell).mp (le_of_not_gt hleft)
  · apply hhi.closure hg continuous_const
    rw [closure_Ioi]
    simpa only [mul_comm, Set.mem_Ici] using (le_div_iff₀ hell).mp (le_of_not_gt hright)

/-- `zero_on_radial_faces` in particular coordinates. -/
theorem particular_zero_on_radial_faces {E : Type} [NormedAddCommGroup E]
    {f : SelectedWaveRegularity.ParticularSpace → E}
    (hf : ContinuousOn f (SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion))
    (hz : ∀ z, z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
        SelectedPrimary.standardRegion →
      radius (SelectedWaveRegularity.particularChart.symm z) ∉
        Icc (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) → f z = 0)
    {z : SelectedWaveRegularity.ParticularSpace}
    (hm : z ∈ SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
      SelectedPrimary.standardRegion)
    (ho : radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)) : f z = 0 := by
  have hh := zero_on_radial_faces
    (hf.comp SelectedWaveRegularity.particularChart.continuous.continuousOn
      (fun x hx ↦ by simpa only [SelectedWaveRegularity.nativeDomain, mem_preimage,
        LinearIsometryEquiv.symm_apply_apply] using hx))
    (fun x hx hout ↦ hz (SelectedWaveRegularity.particularChart x)
      (by simpa only [SelectedWaveRegularity.nativeDomain, mem_preimage,
        LinearIsometryEquiv.symm_apply_apply] using hx)
      (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hout)) hm ho
  simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using hh

/-- On an ordered band the raw common amplitude, its curl correction, the common pressure
and the global Gaussian of the signed wave are all invariant under the deck shift by `m`. -/
theorem signed_coefficient_translations (l : Index B N0) (P : SignedStressPrimitive.Patch)
    (coord : ℝ) (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    (n : ℕ) (hn : Ordered l n) (m : Frequency) :
    let a := signedCopies l (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)
    let Ω := SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion
    SelectedWaveRegularity.TranslationOn Ω (SelectedWaveRegularity.deckShift m)
      (a.common.amplitude n) ∧
    SelectedWaveRegularity.TranslationOn Ω (SelectedWaveRegularity.deckShift m)
      ((a.commonCorrected SelectedSignedStageControls.fullStrip
        (SelectedSignedStageControls.parameters l).directions).amplitude n) ∧
    SelectedWaveRegularity.TranslationOn Ω (SelectedWaveRegularity.deckShift m)
      (a.common.pressure n) ∧
    SelectedWaveRegularity.TranslationOn Ω (SelectedWaveRegularity.deckShift m)
      (a.globalGaussian (SelectedSignedStageControls.parameters l).directions n) := by
  dsimp only
  let a := signedCopies l (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)
  have hcut i x (_hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) :=
    cutoff_deck l n hn i m x
  have hamp i x (_hx : x ∈ SelectedWaveRegularity.fullDomain SelectedPrimary.standardRegion) :=
    signed_request_amplitude_deck l SelectedPrimaryBounds.strip P coord c u n hn i m x
  have hr :=
    SelectedWaveRegularity.common_amplitude_translation a n (deckPermutation l n m) hcut hamp
  refine ⟨hr, SelectedWaveRegularity.commonCorrected_translation a
    SelectedSignedStageControls.fullStrip
    (SelectedSignedStageControls.parameters l).directions
    (SelectedWaveRegularity.fullDomain_open SelectedPrimary.standardRegion) n
    (fun x _ ↦ radius_deck l n m x (mem_univ _))
    (fun x _ ↦ radial_deck l n m x (mem_univ _))
    (fun x _ ↦ phase_deck l n hn m x (mem_univ _)) hr, ?_, ?_⟩
  · exact common_pressure_translation a n (deckPermutation l n m) hcut
      (fun k x _ ↦ by
        change ((SelectedSignedStageControls.parameters l).copyData SelectedPrimaryBounds.strip
            (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).pressure n
            (deckPermutation l n m k) (x + SelectedWaveRegularity.deckShift m) =
          ((SelectedSignedStageControls.parameters l).copyData SelectedPrimaryBounds.strip
            (LocalSignedRequest.fullRequest SelectedPrimaryBounds.strip P coord c u)).pressure n k x
        have hN := SelectedWaveRegularity.phaseNormal_translation isOpen_univ
          (radius_deck l n m) (radial_deck l n m)
          (SelectedWaveRegularity.TranslationOn.const
            (SelectedSignedStageControls.parameters l).directions.angular)
          (SelectedWaveRegularity.TranslationOn.const
            ((HarmonicWaveInteraction.productStrip SelectedPrimaryBounds.strip).epsilon n •
              (SelectedSignedStageControls.parameters l).directions.axial))
          (phase_deck l n hn m) x (mem_univ _)
        change (SelectedSignedStageControls.parameters l).base.normal
            (HarmonicWaveInteraction.productStrip SelectedPrimaryBounds.strip)
            (SelectedSignedStageControls.parameters l).directions n
            (x + SelectedWaveRegularity.deckShift m) =
          (SelectedSignedStageControls.parameters l).base.normal
            (HarmonicWaveInteraction.productStrip SelectedPrimaryBounds.strip)
            (SelectedSignedStageControls.parameters l).directions n x at hN
        simp only [CorrectionStep.PeriodizedSignedParameters.copyData,
          CorrectionStep.PeriodizedSignedParameters.coefficients, SignedWaveUpdate.coefficients,
          SignedWaveUpdate.homogeneousCoefficients, ParticularWaveBounds.projectedPressure]
        rw [hN]
        simp only [SelectedSignedStageControls.parameters, SignedWaveUpdate.signedVector,
          SignedWaveUpdate.signedScalar, SelectedSignedStageControls.matrix,
          SelectedSignedStageControls.target, SelectedSignedStageControls.mask,
            SelectedSignedStageControls.fundamental,
          SelectedSignedStageControls.normalMotion, SelectedSignedStageControls.action,
          nativePoint_deck l n hn, fullRequest_deck SelectedPrimaryBounds.strip P coord c u n m x])
  · exact common_gaussian_translation a (SelectedSignedStageControls.parameters l).directions
      (SelectedWaveRegularity.fullDomain_open SelectedPrimary.standardRegion) n
        (deckPermutation l n m)
      hcut hamp (fun _ _ ↦ rfl)

end NavierStokes.SelectedWaveRegularityData
