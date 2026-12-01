/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Signed.Native.Bounds.StageControls
import NavierStokes.Original.Actual.Waves.RegularityData

/-!
# Signed wave outputs from native support estimates

The signed copy family of each label is estimated from jet bounds on its request. The chosen
primary background supplies the phase, normal and carrier bounds, restricted to the signed phase
cells. The native signed quotient and projected pressure, cut off once, then give the input bounds
of the localization and periodization estimates. From these follow the five output classes of
`OutputBounds` (amplitude, corrected amplitude, pressure, curl correction and good part) and the
bounds on the stored harmonic blocks. When the request comes from the measured residuals of the
current state, the exponent drops by `1/2`, as in Proposition 7.6 and Corollary 7.8.

## Main definitions

* `OutputBounds`: the five output classes of a signed copy family.

## Main results

* `common_bounds`, `common_bounds_of_state`: the output bounds of the signed copy family.
* `block_bounds`, `block_bounds_of_state`: bounds on the stored harmonic blocks.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.6: `ηβ LΣ ∈ W_{α−1/2}` in (7.32); Lemma 7.7: `Cm ∈ W_{α+1/2}` and
  `rm ∈ W_{α+1/2−κs}`.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.SelectedSignedOutputBounds

open Set Function Filter WeightedClasses CorrectionStep SelectedSignedStageControls
open scoped ContDiff Topology BigOperators

variable {B N0 : ℕ}

/-- The phase cell of a signed label and copy, as a cell of the joint index. -/
noncomputable def jointCell (n : ℕ) (i : SignedLabel B N0 × Frequency) : Set FullPoint :=
  phaseCell i.1 n i.2

/-- The primary copy index underlying a signed label and copy. -/
noncomputable def primaryIndex (i : SignedLabel B N0 × Frequency) :
    SelectedPrimaryBounds.CopyIndex B N0 := ((i.1.2, i.1.1), i.2)

/-- Uniform primary estimates restrict to the signed phase cells. The constants are chosen before
the label and the lattice copy. -/
private theorem primary_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℕ → SelectedPrimaryBounds.CopyIndex B N0 → FullPoint → ℝ} {α : ℝ}
    {f : ℕ → SelectedPrimaryBounds.CopyIndex B N0 → FullPoint → E}
    (hf : LocalizedWaveBounds.LocalClass fullStrip SelectedPrimaryBounds.controlCell w α f) :
    LocalizedWaveBounds.LocalClass fullStrip jointCell
      (fun n i ↦ w n (primaryIndex i)) α (fun n i ↦ f n (primaryIndex i)) := by
  refine ⟨fun n i x hx ↦ hf.weight_nonneg n (primaryIndex i) x hx,
    fun n i x hx hi ↦ hf.smooth n (primaryIndex i) x hx hi.1, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun n i x hx hi j hj ↦ hb n (primaryIndex i) x hx hi.1 j hj⟩

/-- The primary envelope is nonnegative. -/
theorem envelope_nonneg (l : SignedLabel B N0) (n : ℕ) (x : FullPoint) :
    0 ≤ envelope l n x := SelectedPrimaryBounds.fullEnvelope_nonneg (l.2, l.1) n x

/-- Input bounds for the background of the signed copies. Its amplitude and pressure are zero, and
every nonzero field is a primary background or phase expression. -/
theorem background_inputs (request : ℕ → FullPoint → Vec2) :
    LocalizedWaveBounds.InputBounds fullStrip jointCell
      (fun n i x ↦ envelope i.1 n x) 0 ChartScales.kappa (directions B)
      (jointRawBackground (copies (B := B) (N0 := N0) request)) := by
  have h := SelectedPrimaryBounds.local_inputs (B := B) (N0 := N0)
  refine {
    loss_nonneg := h.loss_nonneg
    radial_profile := primary_local h.radial_profile
    radial_scale := h.radial_scale
    fast_scale := h.fast_scale
    frequency_scale := primary_local h.frequency_scale
    radius := primary_local h.radius
    inverse_radius := primary_local h.inverse_radius
    radial_base := primary_local h.radial_base
    frequency_base := primary_local h.frequency_base
    axial_base := primary_local h.axial_base
    radial_base_aux := fun n i x hx hi ↦ h.radial_base_aux n (primaryIndex i) x hx hi.1
    frequency_base_aux := fun n i x hx hi ↦ h.frequency_base_aux n (primaryIndex i) x hx hi.1
    axial_base_aux := fun n i x hx hi ↦ h.axial_base_aux n (primaryIndex i) x hx hi.1
    normal := primary_local h.normal
    defect := primary_local h.defect
    amplitude := ?_
    pressure := ?_ }
  · intro _
    exact LocalizedWaveBounds.LocalClass.zero
      (fun n i x _ ↦ mul_nonneg (Real.sqrt_nonneg _) (envelope_nonneg i.1 n x))
  · exact LocalizedWaveBounds.LocalClass.zero
      (fun n i x _ ↦ mul_nonneg (Real.sqrt_nonneg _) (envelope_nonneg i.1 n x))

/-- On a phase cell the background normal lies between the primary floor and ceiling. -/
theorem normal_range (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) (n : ℕ) (k : Frequency) {x : FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ phaseCell l n k) :
    SelectedPrimaryBounds.normalFloor B N0 ≤
        ‖(copies request l).background.normal fullStrip (directions B) n x‖ ∧
      ‖(copies request l).background.normal fullStrip (directions B) n x‖ ≤
        SelectedPrimaryBounds.normalCeiling B N0 :=
  SelectedPrimaryBounds.chart_normal_range (B := B) (N0 := N0)
    (i := ((l.2, l.1), k)) (n := n) (x := x) hx
    (SelectedPrimaryBounds.controlCell_subset_paddedCell _ _ hc.1)

/-- The inverse background frequency has exponent `1/2`, uniformly over labels and copies. -/
theorem inverse_frequency (request : ℕ → FullPoint → Vec2) :
    LocalizedWaveBounds.LocalUnweighted fullStrip jointCell (1 / 2)
      (fun n i (_ : FullPoint) ↦
        1 / (copies (B := B) (N0 := N0) request i.1).background.frequency n) :=
  primary_local (SelectedPrimaryBounds.inverse_carrier_local (B := B) (N0 := N0))

/-- A zero germ of the cutoff gives zero germs of both localized input fields. -/
private theorem localized_zero_of_cutoff (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) {n : ℕ} {k : Frequency} {x : FullPoint}
    (hzero : cutoff l k n =ᶠ[𝓝 x] fun _ ↦ 0) :
    (((copies request l).localized k).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (((copies request l).localized k).pressure n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  constructor
  · filter_upwards [hzero] with y hy
    change cutoff l k n y • (copies request l).amplitude n k y = 0
    rw [hy, zero_smul]
  · filter_upwards [hzero] with y hy
    change (cutoff l k n y : ℂ) * (copies request l).pressure n k y = 0
    rw [hy, Complex.ofReal_zero, zero_mul]

/-- A zero germ of the mask gives zero germs of both localized input fields. -/
theorem localized_zero_of_mask (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) {n : ℕ} {k : Frequency} {x : FullPoint}
    (hzero : mask l k n =ᶠ[𝓝 x] fun _ ↦ 0) :
    (((copies request l).localized k).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (((copies request l).localized k).pressure n =ᶠ[𝓝 x] fun _ ↦ 0) :=
  PeriodizedSignedParameters.localized_zero_of_mask
    (p := parameters l) (s := SelectedPrimaryBounds.strip) request hzero

/-- Every point of the strip either lies in the phase cell or has a neighborhood on which both
localized input fields vanish. -/
theorem phaseCell_or_localized_zero (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) (n : ℕ) (k : Frequency) {x : FullPoint}
    (hx : x ∈ fullStrip.domain) :
    x ∈ phaseCell l n k ∨
      (((copies request l).localized k).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (((copies request l).localized k).pressure n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  rcases SelectedWaveRegularityData.signed_phaseCell_or_zero l n k hx with hc | hcut | hmask
  · exact Or.inl hc
  · exact Or.inr (localized_zero_of_cutoff request l hcut)
  · exact Or.inr (localized_zero_of_mask request l hmask)

/-- The five output classes of one signed copy family at exponent `α`: amplitude, corrected
amplitude, pressure (`α + 1/2`), curl correction (`α + 1/2 - κ`) and good part (`α + 1/2 - 3κ`). -/
structure OutputBounds (request : ℕ → FullPoint → Vec2) (α : ℝ) : Prop where
  /-- The common signed amplitudes have uniform wave bounds of order `α`. -/
  amplitude : LabelSumBounds.UniformWaveClass fullStrip (envelope (B := B) (N0 := N0)) α
    (fun l ↦ (copies request l).common.amplitude)
  /-- The curl-corrected signed amplitudes have uniform wave bounds of order `α`. -/
  corrected : LabelSumBounds.UniformWaveClass fullStrip (envelope (B := B) (N0 := N0)) α
    (fun l ↦ ((copies request l).commonCorrected fullStrip (directions B)).amplitude)
  /-- The common signed pressure has uniform wave bounds of order `α + 1/2`. -/
  pressure : LabelSumBounds.UniformWaveClass fullStrip (envelope (B := B) (N0 := N0)) (α + 1 / 2)
    (fun l ↦ (copies request l).common.pressure)
  /-- The signed curl corrections have uniform bounds of order `α + 1/2 - κ`. -/
  curl : LabelSumBounds.UniformWaveClass fullStrip (envelope (B := B) (N0 := N0))
    (α + 1 / 2 - ChartScales.kappa)
    (fun l ↦ (copies request l).common.curlCorrection fullStrip (directions B))
  /-- The signed good residuals have uniform bounds of order `α + 1/2 - 3κ`. -/
  good : LabelSumBounds.UniformWaveClass fullStrip (envelope (B := B) (N0 := N0))
    (α + 1 / 2 - 3 * ChartScales.kappa)
    (fun l ↦ (copies request l).globalGood fullStrip (directions B))

/-- Native input bounds at exponent `β + 1/2` from request jets at exponent `β`. They come from the
signed quotient and projected pressure, followed by the single cutoff. -/
private theorem native_inputs {β : ℝ} {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) β (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    LocalizedWaveBounds.InputBounds fullStrip jointCell
      (fun n i x ↦ envelope i.1 n x) (β + 1 / 2) ChartScales.kappa (directions B)
      (LocalizedWaveBounds.jointNativeFamily (copies (B := B) (N0 := N0) request)) := by
  obtain ⟨ha, hp⟩ := raw_coefficients_jets hR
  have hp' : PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun l n x ↦ Real.sqrt (fullStrip.zeta x) * envelope l n x)
      ((β + 1 / 2) + 1 / 2) (phaseCell (B := B) (N0 := N0))
      (fun l ↦ (copies request l).pressure) := by
    simp only [show β + 1 / 2 + 1 / 2 = β + 1 by ring]
    exact hp
  have hin := uniform_localInput_of_coefficients (copies (B := B) (N0 := N0) request)
    (background_inputs request)
    (fun l n x _ ↦ envelope_nonneg l n x) ha hp'
  exact hin.with_cutoff (LocalizedWaveBounds.LocalClass.of_uniformLocalJets
    (fun _ _ _ _ ↦ zero_le_one) (cutoff_local_jets (B := B) (N0 := N0)))

/-- The output bounds at exponent `β + 1/2` from request jets at exponent `β`. They follow from the
native input bounds and the copy support. No output bound is a premise. -/
theorem common_bounds {β : ℝ} {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) β (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) : OutputBounds (B := B) (N0 := N0) request (β + 1 / 2) := by
  have hout := LocalizedWaveBounds.uniform_common_bounds_of_supported_native
    (copies (B := B) (N0 := N0) request) cells (fun l n k ↦ cutoff_support l n k) phaseCell
    (fun l n x _ ↦ envelope_nonneg l n x) (native_inputs hR)
    (show ChartScales.kappa ≤ 1 / 2 by norm_num [ChartScales.kappa])
    (SelectedPrimaryBounds.normalFloor_pos B N0)
    (fun l n k x hx hc ↦ (normal_range request l n k hx hc).1)
    (fun l n k x hx hc ↦ (normal_range request l n k hx hc).2)
    (inverse_frequency request)
    (fun l n k x hx _ ↦ phaseCell_or_localized_zero request l n k hx)
  exact ⟨hout.1, hout.2.1, hout.2.2.1, hout.2.2.2.1, hout.2.2.2.2⟩

/-- The output bounds at exponent `α - 1/2` for the request built from the measured residuals of a
state whose residuals lie in the mean class of exponent `α`. -/
theorem common_bounds_of_state (G : SignedMeanGain.Geometry)
    (hs : G.strip = SelectedPrimaryBounds.strip)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) (α : ℝ)
    (H : MeanStateRegularity.PrimitiveData G.region G.patch.a G.patch.b c u)
    (hfixed : VariableGaugeMean.reconstructState G.gauge c u = u)
    (hθ : MeanClass G.strip α (u.thetaResidual c))
    (hz : MeanClass G.strip α (u.axialResidual c)) :
    OutputBounds (B := B) (N0 := N0)
      (LocalSignedRequest.fullRequest G.strip G.patch G.coord c u) (α - 1 / 2) := by
  have hr := fullRequest_jets_from_residuals G c u α H hfixed hθ hz
    (phaseCell (B := B) (N0 := N0))
  have hr' : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) (α - 1) (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ LocalSignedRequest.fullRequest G.strip G.patch G.coord c u n x q) := by
    simp only [hs] at hr ⊢
    exact hr
  simpa only [show α - 1 + 1 / 2 = α - 1 / 2 by ring] using common_bounds hr'

/-- The primary envelope restricted to angle zero. -/
noncomputable def meanEnvelope (l : SignedLabel B N0) (n : ℕ) (x : Point) : ℝ :=
  envelope l n (x, 0)

/-- Bounds on the stored tangent, exact, pressure, curl-difference and good harmonic blocks from
request jets at exponent `β`. -/
theorem block_bounds {β : ℝ} {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) β (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    (∀ i j, LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (meanEnvelope (B := B) (N0 := N0)) (β + 1 / 2)
      (fun l n x ↦ ((parameters l).tangentBlock SelectedPrimaryBounds.strip request).velocity n i j
        x)) ∧
    (∀ i j, LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (meanEnvelope (B := B) (N0 := N0)) (β + 1 / 2)
      (fun l n x ↦ ((parameters l).exactBlock SelectedPrimaryBounds.strip request).velocity n i j
        x)) ∧
    (∀ j, LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (meanEnvelope (B := B) (N0 := N0)) (β + 1)
      (fun l n x ↦ ((parameters l).exactBlock SelectedPrimaryBounds.strip request).pressure n j
        x)) ∧
    (∀ i j, LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (meanEnvelope (B := B) (N0 := N0))
      (β + 1 - ChartScales.kappa)
      (fun l n x ↦ ((parameters l).curlBlock SelectedPrimaryBounds.strip request).velocity n i j
        x)) ∧
    (∀ i j, LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (meanEnvelope (B := B) (N0 := N0))
      (β + 1 - 3 * ChartScales.kappa)
      (fun l n x ↦ ((parameters l).goodBlock SelectedPrimaryBounds.strip request).velocity
        n i j x)) := by
  have h := common_bounds hR
  simpa only [show β + 1 / 2 + 1 / 2 = β + 1 by ring] using
    PeriodizedSignedParameters.uniform_block_bounds (parameters (B := B) (N0 := N0))
      SelectedPrimaryBounds.strip request
      (P := meanEnvelope (B := B) (N0 := N0)) (α := β + 1 / 2) (κ := ChartScales.kappa)
      h.amplitude h.corrected h.pressure h.curl h.good

/-- Bounds on the stored signed blocks for the request built from the measured residuals of the
current state. No signed output estimate is an input. -/
theorem block_bounds_of_state (G : SignedMeanGain.Geometry)
    (hs : G.strip = SelectedPrimaryBounds.strip)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) (α : ℝ)
    (H : MeanStateRegularity.PrimitiveData G.region G.patch.a G.patch.b c u)
    (hfixed : VariableGaugeMean.reconstructState G.gauge c u = u)
    (hθ : MeanClass G.strip α (u.thetaResidual c))
    (hz : MeanClass G.strip α (u.axialResidual c)) :
    let request := LocalSignedRequest.fullRequest G.strip G.patch G.coord c u
    (∀ i j, LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (meanEnvelope (B := B) (N0 := N0)) (α - 1 / 2)
      (fun l n x ↦ ((parameters l).tangentBlock SelectedPrimaryBounds.strip request).velocity n i j
        x)) ∧
    (∀ i j, LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (meanEnvelope (B := B) (N0 := N0)) (α - 1 / 2)
      (fun l n x ↦ ((parameters l).exactBlock SelectedPrimaryBounds.strip request).velocity n i j
        x)) ∧
    (∀ j, LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (meanEnvelope (B := B) (N0 := N0)) α
      (fun l n x ↦ ((parameters l).exactBlock SelectedPrimaryBounds.strip request).pressure n j
        x)) ∧
    (∀ i j, LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (meanEnvelope (B := B) (N0 := N0)) (α - ChartScales.kappa)
      (fun l n x ↦ ((parameters l).curlBlock SelectedPrimaryBounds.strip request).velocity n i j
        x)) ∧
    (∀ i j, LabelSumBounds.UniformWaveClass SelectedPrimaryBounds.strip
      (meanEnvelope (B := B) (N0 := N0)) (α - 3 * ChartScales.kappa)
      (fun l n x ↦ ((parameters l).goodBlock SelectedPrimaryBounds.strip request).velocity
        n i j x)) := by
  dsimp only
  have h := common_bounds_of_state (B := B) (N0 := N0) G hs c u α H hfixed hθ hz
  simpa only [sub_add_cancel] using
    PeriodizedSignedParameters.uniform_block_bounds (parameters (B := B) (N0 := N0))
      SelectedPrimaryBounds.strip (LocalSignedRequest.fullRequest G.strip G.patch G.coord c u)
      (P := meanEnvelope (B := B) (N0 := N0)) (α := α - 1 / 2) (κ := ChartScales.kappa)
      h.amplitude h.corrected h.pressure h.curl h.good

/-- The cut native vector-potential coefficient, before restoring the carrier or applying the
physical prefactor. -/
noncomputable def localPotential (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) (n : ℕ) (k : Frequency) (x : FullPoint) :
    HarmonicCalculus.ComplexVector :=
  CurlClassBounds.inverseCarrier ((copies request l).background.frequency n) •
    CurlClassBounds.normalCoefficient
      ((copies request l).background.normal fullStrip (directions B) n x)
      (((copies request l).localized k).amplitude n x)

/-- The localized vector-potential coefficient has exponent `β + 1`. The inverse carrier supplies
the extra half-power, and the physical scaling factors stay outside. -/
theorem localPotential_jets {β : ℝ} {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) β (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun l n x ↦ Real.sqrt (fullStrip.zeta x) * envelope l n x) (β + 1)
      (phaseCell (B := B) (N0 := N0)) (localPotential request) := by
  have hc := (native_inputs hR).normalCoefficient_class
    (SelectedPrimaryBounds.normalFloor_pos B N0)
    (fun n i x hx hi ↦ (normal_range request i.1 n i.2 hx hi).1)
    (fun n i x hx hi ↦ (normal_range request i.1 n i.2 hx hi).2)
  have hi := (LocalizedWaveBounds.unweighted_smul (inverse_frequency request) hc).map
    (Complex.I • ContinuousLinearMap.id ℝ HarmonicCalculus.ComplexVector)
  rw [show (1 / 2 : ℝ) + (β + 1 / 2) = β + 1 by ring] at hi
  have hp : LocalizedWaveBounds.LocalWave fullStrip (jointCell (B := B) (N0 := N0))
      (fun n i x ↦ envelope i.1 n x) (β + 1)
      (fun n i ↦ localPotential request i.1 n i.2) := by
    apply hi.congr
    intro n i x
    ext j
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul, localPotential,
      CurlClassBounds.inverseCarrier]
    push_cast
    ring_nf
    rfl
  exact hp.to_uniformLocalJets

/-- The localized pressure has exponent `β + 1`. -/
theorem localized_pressure_jets {β : ℝ} {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) β (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun l n x ↦ Real.sqrt (fullStrip.zeta x) * envelope l n x) (β + 1)
      (phaseCell (B := B) (N0 := N0))
      (fun l n k ↦ ((copies request l).localized k).pressure n) := by
  have hp := (native_inputs hR).pressure
  rw [show β + 1 / 2 + 1 / 2 = β + 1 by ring] at hp
  exact hp.to_uniformLocalJets

end NavierStokes.SelectedSignedOutputBounds
