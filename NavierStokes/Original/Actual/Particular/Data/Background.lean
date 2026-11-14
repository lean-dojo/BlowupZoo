/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Primary.Bounds
import NavierStokes.Waves.Particular.Wave.Assembly

/-!
# Background coefficients of the particular harmonics

Step (i) of Proposition 9.6 solves the transport equation of Proposition 7.2 on each harmonic `j` of
the primary carrier. The background of that solve is the primary wave with its frequency multiplied
by `j` and its velocity and pressure slots set to zero; its phase is the primary phase, including
the free angular variable. A linear isometry moves the primary data to native coordinates, and the
normal, the defect and the input bounds of the background are those of the primary family
(Section 7.3). The constants are uniform in the spatial label and the lattice copy.

## Main definitions

* `nativeToFull`: the linear isometry from native coordinates to the full primary chart.
* `primaryBlock`: the tangent block of the primary piece of a signed label.
* `carrier`, `backgroundFamily`: the background coefficients and family of harmonic `j`.

## Main results

* `inputBounds_reindex`: input bounds are preserved by linear isometries.
* `backgroundFamily_eq`: the background family is the rescaled primary family in native
  coordinates.
* `background_normal`: the background normal is the primary chart normal.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.2: the amplitude equation (7.13) for a harmonic `m` of a label, with the phase and
  frame of Lemma 7.1.
-/

open NavierStokes.SelectedPrimaryBounds (CopyIndex)

noncomputable section

namespace NavierStokes.SelectedParticularBackground

open Set Function Filter WeightedClasses LinearWaveBounds LocalizedWaveBounds
open CorrectionState CorrectionStep CorrectionInitialization
open scoped Topology ContDiff

section Isometry

variable {D E V I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Local jet classes pull back along a linear isometry with the same constants. -/
private theorem localClass_reindex (e : D ≃ₗᵢ[ℝ] E) {s : StripData E}
    {K : ℕ → I → Set E} {w : ℕ → I → E → ℝ} {α : ℝ}
    {f : ℕ → I → E → V} (hf : LocalClass s K w α f) :
    LocalClass (ParticularWaveBounds.reindexStrip e s) (fun n i ↦ e ⁻¹' K n i)
      (fun n i x ↦ w n i (e x)) α (fun n i x ↦ f n i (e x)) := by
  refine ⟨fun n i x hx ↦ hf.weight_nonneg n i (e x) hx,
    fun n i x hx hi ↦ (hf.smooth n i (e x) hx hi).comp x e.contDiff.contDiffAt, fun m ↦ ?_⟩
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, fun n i x hx hi j hj ↦ ?_⟩
  rw [StateReindex.norm_iteratedFDeriv_pull]
  exact hb n i (e x) hx hi j hj

/-- The wave family obtained by pulling each coefficient back along a linear isometry. -/
noncomputable def reindexFamily (e : D ≃ₗᵢ[ℝ] E) (a : WaveFamily E I) : WaveFamily D I :=
  WaveFamily.ofCoefficients (fun i ↦ ParticularWaveBounds.reindexCoefficients e (a.coefficients i))

/-- The phase normal of a pulled-back coefficient is the normal at the image point. -/
private theorem normal_reindex (e : D ≃ₗᵢ[ℝ] E) (a : WaveCoefficients E)
    (s : StripData E) (d : GraphDirections E) (n : ℕ) (x : D) :
    (ParticularWaveBounds.reindexCoefficients e a).normal
      (ParticularWaveBounds.reindexStrip e s) (ParticularWaveBounds.reindexDirections e d) n x =
      a.normal s d n (e x) := by
  simp only [WaveCoefficients.normal, HarmonicCalculus.phaseNormal, HarmonicCalculus.along,
    ParticularWaveBounds.reindexCoefficients, ParticularWaveBounds.reindexDirections,
    ParticularWaveBounds.reindexStrip, GraphDirections.radialField, GraphDirections.axialField,
    StateReindex.fderiv_pull, map_add, map_smul, e.apply_symm_apply]

/-- The material phase defect of a pulled-back coefficient is the defect at the image point. -/
private theorem defect_reindex (e : D ≃ₗᵢ[ℝ] E) (a : WaveCoefficients E)
    (s : StripData E) (d : GraphDirections E) (n : ℕ) (x : D) :
    (ParticularWaveBounds.reindexCoefficients e a).defect
      (ParticularWaveBounds.reindexStrip e s) (ParticularWaveBounds.reindexDirections e d) n x =
      a.defect s d n (e x) := by
  simp only [WaveCoefficients.defect, LinearWaveResidual.materialPhaseDefect,
    LinearWaveResidual.timeDirection, HarmonicCalculus.along,
    ParticularWaveBounds.reindexCoefficients, ParticularWaveBounds.reindexDirections,
    ParticularWaveBounds.reindexStrip, GraphDirections.radialField, GraphDirections.axialField,
    GraphDirections.fastField, StateReindex.fderiv_pull, map_add, map_sub, map_smul,
    e.apply_symm_apply]

/-- Eventual equalities of derivatives transport along a linear isometry. -/
private theorem auxiliary_reindex (e : D ≃ₗᵢ[ℝ] E) {f : E → ℝ} (d : E) {x : D}
    (h : (fun y ↦ fderiv ℝ f y d) =ᶠ[𝓝 (e x)] fun _ ↦ 0) :
    (fun y ↦ fderiv ℝ (fun z ↦ f (e z)) y (e.symm d)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [h.comp_tendsto e.continuous.continuousAt] with y hy
  simpa only [StateReindex.fderiv_pull, e.apply_symm_apply, Function.comp_def] using hy

/-- Input bounds of a wave family pull back along a linear isometry. -/
theorem inputBounds_reindex (e : D ≃ₗᵢ[ℝ] E) {s : StripData E}
    {K : ℕ → I → Set E} {P : ℕ → I → E → ℝ} {α κ : ℝ}
    {d : GraphDirections E} {a : WaveFamily E I} (h : InputBounds s K P α κ d a) :
    InputBounds (ParticularWaveBounds.reindexStrip e s) (fun n i ↦ e ⁻¹' K n i)
      (fun n i x ↦ P n i (e x)) α κ (ParticularWaveBounds.reindexDirections e d)
      (reindexFamily e a) := by
  refine {
    loss_nonneg := h.loss_nonneg
    radial_profile := localClass_reindex e h.radial_profile
    radial_scale := h.radial_scale
    fast_scale := h.fast_scale
    frequency_scale := localClass_reindex e h.frequency_scale
    radius := localClass_reindex e h.radius
    inverse_radius := localClass_reindex e h.inverse_radius
    radial_base := localClass_reindex e h.radial_base
    frequency_base := localClass_reindex e h.frequency_base
    axial_base := localClass_reindex e h.axial_base
    radial_base_aux := fun n i x hx hi ↦
      auxiliary_reindex e d.auxiliary (h.radial_base_aux n i (e x) hx hi)
    frequency_base_aux := fun n i x hx hi ↦
      auxiliary_reindex e d.auxiliary (h.frequency_base_aux n i (e x) hx hi)
    axial_base_aux := fun n i x hx hi ↦
      auxiliary_reindex e d.auxiliary (h.axial_base_aux n i (e x) hx hi)
    normal := ?_
    defect := ?_
    amplitude := fun j ↦ localClass_reindex e (h.amplitude j)
    pressure := localClass_reindex e h.pressure }
  · exact (localClass_reindex e h.normal).congr (fun n i x ↦
      (normal_reindex e (a.coefficients i) s d n x).symm)
  · exact (localClass_reindex e h.defect).congr (fun n i x ↦
      (defect_reindex e (a.coefficients i) s d n x).symm)

/-- The wave family with frequency multiplied by `q` and velocity and pressure slots set to zero.
Its normal and defect are unchanged. -/
noncomputable def zeroRescale (q : ℝ) (a : WaveFamily D I) : WaveFamily D I :=
  { a with
    amplitude := fun _ _ _ ↦ 0
    pressure := fun _ _ _ ↦ 0
    frequency := fun n i ↦ q * a.frequency n i }

/-- Rescaling the frequency does not change the normal. -/
theorem zeroRescale_normal (q : ℝ) (a : WaveFamily D I)
    (s : StripData D) (d : GraphDirections D) :
    (zeroRescale q a).normal s d = a.normal s d := rfl

/-- Rescaling the frequency does not change the defect. -/
theorem zeroRescale_defect (q : ℝ) (a : WaveFamily D I)
    (s : StripData D) (d : GraphDirections D) :
    (zeroRescale q a).defect s d = a.defect s d := rfl

end Isometry

/-- Two wave coefficients with the same fields are equal. -/
private theorem coefficients_ext {D : Type} {a b : WaveCoefficients D}
    (hR : a.radius = b.radius) (hr : a.radialBase = b.radialBase)
    (hF : a.frequencyBase = b.frequencyBase) (hG : a.axialBase = b.axialBase)
    (hΦ : a.phase = b.phase) (hA : a.amplitude = b.amplitude)
    (hp : a.pressure = b.pressure) (hk : a.frequency = b.frequency) : a = b := by
  cases a
  cases b
  congr

/-! ## The same primary choice in native/free-angle coordinates -/

/-- Signed primary labels. -/
abbrev Label (B N0 : ℕ) := SelectedPrimaryBounds.SignedLabel B N0
/-- The slow parameters of the cycle. -/
abbrev Parameter := CorrectionStep.CycleSlow
/-- Native coordinates: slow parameters, the free angle and the plane variable. -/
abbrev Native := (Parameter × ℝ) × Plane

/-- The linear isometry from native coordinates to the full primary chart. -/
noncomputable def nativeToFull : Native ≃ₗᵢ[ℝ] SelectedPrimary.FullPoint :=
  ParticularWaveAssembly.angleShuffle.symm.trans (StateReindex.cylinder cycleAssoc.symm)

/-- The full primary strip in native coordinates. -/
noncomputable def nativeStrip : StripData Native :=
  ParticularWaveBounds.reindexStrip nativeToFull SelectedPrimaryBounds.fullStrip

/-- The graph directions of the primary bounds in native coordinates. -/
noncomputable def directions (B : ℕ) : GraphDirections Native :=
  ParticularWaveBounds.reindexDirections nativeToFull (SelectedPrimaryBounds.directions B)

/-- The tangent block of the primary piece of a signed label, with its slice phase and angular
mode. -/
noncomputable def primaryBlock {B N0 : ℕ} (l : Label B N0) : HarmonicBlock CyclePoint :=
  (SelectedPrimary.piece SelectedPrimary.standardRegion l.1 l.2).tangentBlock
    (fun n z ↦ (SelectedPrimary.chartCoefficients l.1 l.2).phase n (z, 0))
    (fun _ ↦ PrimaryGeometryAssembly.angularMode SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared l.1 l.2)

/-- The background coefficient of harmonic `j`: the primary chart coefficient in native coordinates,
carried at `j` times the frequency of the block `b l`. -/
noncomputable def carrier {B N0 : ℕ} (b : Label B N0 → HarmonicBlock CyclePoint)
    (j : ℤ) (l : Label B N0) : WaveCoefficients Native :=
  ParticularWaveAssembly.residualCarrier
    (ParticularWaveBounds.reindexCoefficients nativeToFull
      (SelectedPrimary.chartCoefficients l.1 l.2))
    (StateReindex.block cycleAssoc.symm (b l)) j

/-- The background family of harmonic `j`, with velocity and pressure set to zero. -/
noncomputable def backgroundFamily {B N0 : ℕ}
    (b : Label B N0 → HarmonicBlock CyclePoint) (j : ℤ) : WaveFamily Native (CopyIndex B N0) :=
  WaveFamily.ofCoefficients (fun i ↦ ParticularWaveBounds.zeroAmplitudes (carrier b j i.1))

/-- The primary chart phase is affine in the angle: the block phase plus `k / ω` times the angle. -/
theorem primary_phase_affine {B N0 : ℕ} (l : Label B N0) (n : ℕ)
    (x : CyclePoint) (θ : ℝ) :
    (SelectedPrimary.chartCoefficients l.1 l.2).phase n (x, θ) =
      (primaryBlock l).phase n x +
        ((primaryBlock l).angularFrequency n : ℝ) / (primaryBlock l).frequency n * θ := by
  change (SelectedPrimary.absolutePhase l.1 l.2 (SelectedPrimary.toAbsolute n x, θ)) /
      (ChartScales.carrier SelectedPrimary.h n : ℝ) =
    (SelectedPrimary.absolutePhase l.1 l.2 (SelectedPrimary.toAbsolute n x, 0)) /
      (ChartScales.carrier SelectedPrimary.h n : ℝ) +
    (PrimaryGeometryAssembly.angularMode SelectedPrimary.certificate SelectedPrimary.modulation
      (SelectedPrimary.choice B N0).prepared l.1 l.2 : ℝ) /
      (ChartScales.carrier SelectedPrimary.h n : ℝ) * θ
  simp only [SelectedPrimary.absolutePhase, mul_zero, zero_add]
  ring

/-- For blocks sharing the primary carrier, the background phase is the primary chart phase in
native coordinates. -/
theorem carrier_phase {B N0 : ℕ} (b : Label B N0 → HarmonicBlock CyclePoint)
    (hb : ∀ l, LabelSumBounds.SameCarrier (b l) (primaryBlock l)) (j : ℤ) (l : Label B N0) :
    (carrier b j l).phase =
      fun n z ↦ (SelectedPrimary.chartCoefficients l.1 l.2).phase n (nativeToFull z) := by
  funext n z
  change (b l).phase n (cycleAssoc.symm (z.1.1, z.2)) +
      ((b l).angularFrequency n : ℝ) / (b l).frequency n * z.1.2 = _
  rw [← (hb l).phase, ← (hb l).angular, ← (hb l).frequency]
  exact (primary_phase_affine l n (cycleAssoc.symm (z.1.1, z.2)) z.1.2).symm

/-- The background frequency of harmonic `j` is `j` times the dyadic carrier. -/
theorem carrier_frequency {B N0 : ℕ} (b : Label B N0 → HarmonicBlock CyclePoint)
    (hb : ∀ l, LabelSumBounds.SameCarrier (b l) (primaryBlock l)) (j : ℤ) (l : Label B N0) :
    (carrier b j l).frequency = fun n ↦
      (j : ℝ) * (ChartScales.carrier SelectedPrimary.h n : ℝ) := by
  funext n
  exact congrArg ((j : ℝ) * ·) (congrFun (hb l).frequency.symm n)

/-- For blocks sharing the primary carrier, the background family is the rescaled primary family
pulled back to native coordinates. -/
theorem backgroundFamily_eq {B N0 : ℕ} (b : Label B N0 → HarmonicBlock CyclePoint)
    (hb : ∀ l, LabelSumBounds.SameCarrier (b l) (primaryBlock l)) (j : ℤ) :
    backgroundFamily b j = reindexFamily nativeToFull
      (zeroRescale (j : ℝ) (SelectedPrimaryBounds.cutFamily (B := B) (N0 := N0))) := by
  unfold backgroundFamily reindexFamily
  apply congrArg WaveFamily.ofCoefficients
  funext i
  exact coefficients_ext rfl rfl rfl rfl (carrier_phase b hb j i.1) rfl rfl
    (carrier_frequency b hb j i.1)

/-- The normal of the background family is the primary chart normal. -/
theorem background_normal {B N0 : ℕ} (b : Label B N0 → HarmonicBlock CyclePoint)
    (hb : ∀ l, LabelSumBounds.SameCarrier (b l) (primaryBlock l)) (j : ℤ) (n : ℕ)
    (i : CopyIndex B N0) (x : Native) :
    (backgroundFamily b j).normal nativeStrip (directions B) n i x =
      SelectedPrimaryBounds.chartNormal i.1 n (nativeToFull x) := by
  rw [backgroundFamily_eq b hb j]
  change (ParticularWaveBounds.reindexCoefficients nativeToFull
    ((zeroRescale (j : ℝ) SelectedPrimaryBounds.cutFamily).coefficients i)).normal
    _ _ n x = _
  unfold nativeStrip directions
  rw [normal_reindex]
  change (zeroRescale (j : ℝ) SelectedPrimaryBounds.cutFamily).normal
    _ _ n i (nativeToFull x) = _
  rw [zeroRescale_normal, SelectedPrimaryBounds.cutFamily_normal_eq]

end NavierStokes.SelectedParticularBackground
