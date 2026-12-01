/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Construction
import NavierStokes.Original.Waves.Extension.Edge

/-!
# Qualitative regularity of the finite wave updates

Proving that one cycle's wave updates are smooth, deck periodic and radially supported on the full
open slow domain needs a few general tools. `TranslationOn Ω z f` says that `f (x + z) = f x` on
`Ω`. It passes through derivatives on open sets, so the phase normal, the cylindrical curl and the
corrected common amplitude of a copy family inherit deck invariance from their inputs. The
particular and signed blocks of a cycle are written as sums of modes (`particularBlock_eq_modes`,
`SignedAngles.block_eq_mode`).

## Main definitions

* `TranslationOn`: invariance of a function under a translation on a set.
* `fullDomain`: the full slow domain on the cylinder `Point × ℝ`.
* `modeOscillation`: the real part of one corrected mode.

## Main results

* `commonCorrected_translation`: the corrected common amplitude inherits deck invariance.
* `mode_periodic`: a mode is deck periodic when each band is invariant or vanishes.
* `finset_regular`: finite sums of such modes are smooth, periodic and radially supported.
* `moving_edge_regular`: a windowed coefficient that vanishes outside its window and has
  controlled boundary jets is smooth with zero jets on both edges.
-/

open NavierStokes.HarmonicCalculus (ComplexVector)
open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.SelectedWaveRegularity

open Set Function Filter WeightedClasses HarmonicCalculus LinearWaveBounds
open PeriodizedWaveBounds CorrectionState
open CurlClassBounds
open scoped Topology ContDiff BigOperators

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-! ## Discrete translations on an open domain

The identities are required only on the physical slow domain. Fréchet derivatives
transfer through an open neighborhood of each point.
-/

/-- `f` is invariant under the shift by `z` at every point of `Ω`:
`f (x + z) = f x` for `x ∈ Ω`. -/
noncomputable def TranslationOn {E : Type} (Ω : Set D) (z : D) (f : D → E) : Prop :=
  ∀ x ∈ Ω, f (x + z) = f x

namespace TranslationOn

variable {E F G : Type} {Ω : Set D} {z : D} {f : D → E} {g : D → F}

omit [NormedSpace ℝ D] in
/-- Constants are translation invariant. -/
theorem const (c : E) : TranslationOn Ω z (fun _ : D ↦ c) := fun _ _ ↦ rfl

omit [NormedSpace ℝ D] in
/-- Postcomposition preserves translation invariance. -/
theorem map (hf : TranslationOn Ω z f) (T : E → F) :
    TranslationOn Ω z (fun x ↦ T (f x)) :=
  fun x hx ↦ congrArg T (hf x hx)

omit [NormedSpace ℝ D] in
/-- A pointwise binary operation of two invariant fields is invariant. -/
theorem map₂ (hf : TranslationOn Ω z f) (hg : TranslationOn Ω z g) (T : E → F → G) :
    TranslationOn Ω z (fun x ↦ T (f x) (g x)) :=
  fun x hx ↦ congrArg₂ T (hf x hx) (hg x hx)

omit [NormedSpace ℝ D] in
/-- Each component of an invariant field is invariant. -/
theorem component {ι : Type} {F : ι → Type} {f : D → ∀ i, F i}
    (hf : TranslationOn Ω z f) (i : ι) : TranslationOn Ω z (fun x ↦ f x i) :=
  hf.map (fun v ↦ v i)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an open set, the Fréchet derivative of an invariant field is invariant. -/
theorem fderiv (hf : TranslationOn Ω z f) (hΩ : IsOpen Ω) :
    TranslationOn Ω z (fderiv ℝ f) := by
  intro x hx
  have he : (fun y ↦ f (y + z)) =ᶠ[𝓝 x] f := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hf y hy
  simpa only [fderiv_comp_add_right] using he.fderiv_eq (𝕜 := ℝ)

/-- The directional derivative `along V f` is invariant when `f` and `V` are. -/
theorem along {V : D → D} (hf : TranslationOn Ω z f)
    (hV : TranslationOn Ω z V) (hΩ : IsOpen Ω) :
    TranslationOn Ω z (HarmonicCalculus.along V f) := by
  intro x hx
  simp only [HarmonicCalculus.along, hf.fderiv hΩ x hx, hV x hx]

end TranslationOn

/-- The phase normal built from an invariant radius, frame and phase is invariant. -/
theorem phaseNormal_translation {Ω : Set D} {z : D} (hΩ : IsOpen Ω)
    {R Φ : D → ℝ} {Vr Vθ Vz : D → D}
    (hR : TranslationOn Ω z R) (hr : TranslationOn Ω z Vr)
    (hθ : TranslationOn Ω z Vθ) (hz : TranslationOn Ω z Vz)
    (hΦ : TranslationOn Ω z Φ) :
    TranslationOn Ω z (phaseNormal R Vr Vθ Vz Φ) := by
  intro x hx
  simp only [phaseNormal, hΦ.along hr hΩ x hx, hΦ.along hθ hΩ x hx,
    hΦ.along hz hΩ x hx, hR x hx]

/-- The cylindrical curl of an invariant amplitude, with an invariant radius and frame,
is invariant. -/
private theorem cylindricalCurl_translation {Ω : Set D} {z : D} (hΩ : IsOpen Ω)
    {R : D → ℝ} {Vr Vθ Vz : D → D} {a : D → ComplexVector}
    (hR : TranslationOn Ω z R) (hr : TranslationOn Ω z Vr)
    (hθ : TranslationOn Ω z Vθ) (hz : TranslationOn Ω z Vz)
    (ha : TranslationOn Ω z a) :
    TranslationOn Ω z (cylindricalCurl R Vr Vθ Vz a) := by
  intro x hx
  simp only [cylindricalCurl, hR x hx,
    (ha.component 2).along hθ hΩ x hx, (ha.component 1).along hz hΩ x hx,
    (ha.component 0).along hz hΩ x hx, (ha.component 2).along hr hΩ x hx,
    (ha.component 1).along hr hΩ x hx, (ha.component 0).along hθ hΩ x hx, ha x hx]

omit [NormedSpace ℝ D] in
/-- The common amplitude `∑' i, ψᵢ aᵢ` is invariant when the shift permutes the copies:
`ψ_{e i}(x + z) = ψᵢ(x)` and `a_{e i}(x + z) = aᵢ(x)` for a bijection `e`. -/
theorem common_amplitude_translation (a : CopyData D I) {Ω : Set D} {z : D}
    (n : ℕ) (e : I ≃ I)
    (hψ : ∀ i x, x ∈ Ω → a.cutoff n (e i) (x + z) = a.cutoff n i x)
    (ha : ∀ i x, x ∈ Ω → a.amplitude n (e i) (x + z) = a.amplitude n i x) :
    TranslationOn Ω z (a.common.amplitude n) := by
  intro x hx
  change (∑' i, a.cutoff n i (x + z) • a.amplitude n i (x + z)) =
    ∑' i, a.cutoff n i x • a.amplitude n i x
  rw [← e.tsum_eq]
  apply tsum_congr
  intro i
  rw [hψ i x hx, ha i x hx]

/-- The curl-corrected common amplitude is invariant when the radius, radial field, phase
and uncorrected common amplitude are. -/
theorem commonCorrected_translation (a : CopyData D I) (s : StripData D)
    (d : GraphDirections D) {Ω : Set D} {z : D} (hΩ : IsOpen Ω) (n : ℕ)
    (hR : TranslationOn Ω z (a.background.radius n))
    (hr : TranslationOn Ω z (d.radialField n))
    (hΦ : TranslationOn Ω z (a.background.phase n))
    (ha : TranslationOn Ω z (a.common.amplitude n)) :
    TranslationOn Ω z ((a.commonCorrected s d).amplitude n) := by
  have hn := phaseNormal_translation hΩ hR hr (TranslationOn.const d.angular)
    (TranslationOn.const (s.epsilon n • d.axial)) hΦ
  have hB := hn.map₂ ha normalCoefficient
  have hc := cylindricalCurl_translation hΩ hR hr (TranslationOn.const d.angular)
    (TranslationOn.const (s.epsilon n • d.axial)) hB
  exact ha.map₂ (hc.map (fun v ↦ (1 / a.background.frequency n) • (Complex.I • v)))
    (fun u v ↦ u + v)

/-! ## Domains and single modes -/

/-- The cylinder: a slow point together with an angle. -/
abbrev Cylinder := Point × ℝ

/-- The full slow domain of the region `U`, lifted to all angles. -/
noncomputable def fullDomain {coord : ℝ} (U : LocalSignedRequest.SlowRegion coord) : Set Cylinder :=
  HarmonicResidual.liftDomain (PhysicalMeanDomain.slowDomain U.carrier)

/-- The full slow domain is open. -/
theorem fullDomain_open {coord : ℝ} (U : LocalSignedRequest.SlowRegion coord) :
    IsOpen (fullDomain U) :=
  (PhysicalMeanDomain.slowDomain_open U.isOpen).prod isOpen_univ

/-- The full slow domain transported to the native coordinates of a chart `e`. -/
noncomputable def nativeDomain {coord : ℝ} (e : Cylinder ≃ₗᵢ[ℝ] D)
    (U : LocalSignedRequest.SlowRegion coord) : Set D := e.symm ⁻¹' fullDomain U

/-- The native domain is open. -/
theorem nativeDomain_open {coord : ℝ} (e : Cylinder ≃ₗᵢ[ℝ] D)
    (U : LocalSignedRequest.SlowRegion coord) : IsOpen (nativeDomain e U) :=
  (fullDomain_open U).preimage e.symm.continuous

/-- The deck translation of the cylinder by the lattice vector `k` in the plane
coordinates. -/
noncomputable def deckShift (k : TorusInverse.Frequency) : Cylinder :=
  ((0, (0, ((k.1 : ℝ), (k.2 : ℝ)))), 0)

/-- The oscillation of one mode: the real part of the complex velocity mode of the
corrected common amplitude, read in the chart `e`. -/
noncomputable def modeOscillation (a : CopyData D I) (s : StripData D)
    (d : GraphDirections D) (e : Cylinder ≃ₗᵢ[ℝ] D) : Oscillation Point :=
  fun n x i ↦ (vectorMode (a.background.frequency n) (a.background.phase n)
    ((a.commonCorrected s d).amplitude n) (e x) i).re

/-- The real mode `Re (A e^{i κ Φ})` read in the chart `e` is deck periodic when on each band
either the phase and the amplitude are invariant under every deck shift on the native domain, or
the amplitude vanishes there. -/
theorem mode_periodic {coord : ℝ} {U : LocalSignedRequest.SlowRegion coord}
    (e : Cylinder ≃ₗᵢ[ℝ] D) (κ : ℕ → ℝ) (Φ : ℕ → D → ℝ) (A : ℕ → D → ComplexVector)
    (h : ∀ n, (∀ m, TranslationOn (nativeDomain e U) (e (deckShift m)) (Φ n) ∧
        TranslationOn (nativeDomain e U) (e (deckShift m)) (A n)) ∨
      ∀ x ∈ nativeDomain e U, A n x = 0) :
    CorrectionStep.OscillationPeriodic U.carrier
      fun n x i ↦ (vectorMode (κ n) (Φ n) (A n) (e x) i).re := by
  intro n R t ht θ Y m
  have hmem (Y' : Plane) : e ((R, (t, Y')), θ) ∈ nativeDomain e U := by
    simp only [nativeDomain, mem_preimage, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨ht, mem_univ _⟩
  have he : e ((R, (t, Y + ((m.1 : ℝ), (m.2 : ℝ)))), θ) = e ((R, (t, Y)), θ) + e (deckShift m) := by
    rw [← map_add]
    simp only [deckShift, Prod.mk_add_mk, add_zero]
  funext i
  change (vectorMode _ _ _ (e ((R, (t, Y + ((m.1 : ℝ), (m.2 : ℝ)))), θ)) i).re =
    (vectorMode _ _ _ (e ((R, (t, Y)), θ)) i).re
  rcases h n with h | h
  · simp only [he, vectorMode, mode, carrier, (h m).1 _ (hmem Y), (h m).2 _ (hmem Y)]
  · simp only [vectorMode, mode, h _ (hmem _), Pi.zero_apply, zero_mul]

/-! ## Finite sums retain the whole-domain conclusions -/

/-- A finite label sum of angularly smooth oscillations is angularly smooth. -/
theorem finite_smooth {ι : Type} {Ω : Set Point} (labels : ℕ → Finset ι)
    (u : ι → Oscillation Point) (hs : ∀ l, WaveStateRegularity.AngularSmooth Ω (u l)) :
    WaveStateRegularity.AngularSmooth Ω (LabelSumBounds.fieldSum labels u) := by
  intro n i
  exact ContDiffOn.sum (fun l _ ↦ hs l n i)

/-- A finite label sum of deck periodic oscillations is deck periodic. -/
theorem finite_periodic {ι : Type} {U : Set Plane} (labels : ℕ → Finset ι)
    (u : ι → Oscillation Point) (hp : ∀ l, CorrectionStep.OscillationPeriodic U (u l)) :
    CorrectionStep.OscillationPeriodic U (LabelSumBounds.fieldSum labels u) := by
  intro n R t ht θ Y k
  funext i
  apply Finset.sum_congr rfl
  intro l _
  exact congrFun (hp l n R t ht θ Y k) i

/-- A finite label sum of oscillations supported in the radial band `[r₀, r₁]` is
supported there. -/
theorem finite_support {ι : Type} {coord r₀ r₁ : ℝ}
    {U : LocalSignedRequest.SlowRegion coord} (labels : ℕ → Finset ι)
    (u : ι → Oscillation Point) (hs : ∀ l, WaveStateRegularity.WaveSupport U r₀ r₁ (u l)) :
    WaveStateRegularity.WaveSupport U r₀ r₁ (LabelSumBounds.fieldSum labels u) :=
  WaveStateRegularity.fieldSum_support (fun n l _ θ i ↦ hs l n θ i)

/-- Smoothness, deck periodicity and radial support together pass to the sum over a
fixed finite set of labels. -/
theorem finset_regular {ι : Type} {coord r₀ r₁ : ℝ}
    {U : LocalSignedRequest.SlowRegion coord} (t : Finset ι) (u : ι → Oscillation Point)
    (h : ∀ l ∈ t,
      WaveStateRegularity.AngularSmooth (PhysicalMeanDomain.slowDomain U.carrier) (u l) ∧
      CorrectionStep.OscillationPeriodic U.carrier (u l) ∧
      WaveStateRegularity.WaveSupport U r₀ r₁ (u l)) :
    WaveStateRegularity.AngularSmooth (PhysicalMeanDomain.slowDomain U.carrier)
      (LabelSumBounds.fieldSum (fun _ ↦ t) u) ∧
    CorrectionStep.OscillationPeriodic U.carrier (LabelSumBounds.fieldSum (fun _ ↦ t) u) ∧
    WaveStateRegularity.WaveSupport U r₀ r₁ (LabelSumBounds.fieldSum (fun _ ↦ t) u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i
    exact ContDiffOn.sum (fun l hl ↦ (h l hl).1 n i)
  · intro n R q hq θ Y k
    funext i
    exact Finset.sum_congr rfl (fun l hl ↦ congrFun ((h l hl).2.1 n R q hq θ Y k) i)
  · exact WaveStateRegularity.fieldSum_support (fun n l hl θ i ↦ (h l hl).2.2 n θ i)

/-! ## The particular update of the cycle -/

section ParticularCycle

open CorrectionStep ParticularWaveAssembly ParticularWaveBounds CopyAngularInvariance

/-- The coordinates of the particular Volterra solve: the cycle slow variables and one
real coordinate, followed by the plane. -/
abbrev ParticularSpace := (CycleSlow × ℝ) × Plane

/-- The isometry from the cylinder to the particular coordinates. -/
noncomputable def particularChart : Cylinder ≃ₗᵢ[ℝ] ParticularSpace :=
  (StateReindex.cylinder cycleAssoc).trans angleShuffle

/-- The cycle strip in particular coordinates. -/
noncomputable def particularStrip {ι : Type} (p : CycleParameters ι) : StripData ParticularSpace :=
  UniformBlockBounds.nativeStrip (reindexStrip cycleAssoc.symm p.strip)

/-- The copy family of the particular update for label `l` and residual mode `j`,
built from the context, state and incoming coefficients reindexed to particular
coordinates. -/
noncomputable def particularCopyData {ι : Type} (p : CycleParameters ι)
    (v : CycleCoefficients ι) (c : Context Point) (u : State Point) (l : ι) (j : ℤ) :
    CopyData ParticularSpace TorusInverse.Frequency :=
  (p.particular l).copyData (StateReindex.context cycleAssoc.symm c)
    (StateReindex.state cycleAssoc.symm u) (StateReindex.block cycleAssoc.symm (v.blocks l))
    (StateReindex.blockCoefficients cycleAssoc.symm (v.gaussian l))
    (StateReindex.blockCoefficients cycleAssoc.symm (v.aliasCoefficients l)) j

/-- The particular block of label `l` is the sum over residual modes `j` of the mode
oscillations of its copy families. The hypotheses are angular invariance of the
background radius and radial field and nonvanishing frequencies. -/
theorem particularBlock_eq_modes {ι : Type} (p : CycleParameters ι)
    (v : CycleCoefficients ι) (c : Context Point) (u : State Point) (l : ι)
    (hR : ∀ n, Invariant (((0 : CycleSlow), 1), (0 : Plane))
      ((p.particular l).background.radius n))
    (hr : ∀ n, Invariant (((0 : CycleSlow), 1), (0 : Plane))
      ((p.particular l).directions.radialField n))
    (hf : ∀ n, (v.blocks l).frequency n ≠ 0) :
    (p.particularBlock v c u l).oscillation =
      LabelSumBounds.fieldSum (fun _ ↦ modes v.residualBand)
        (fun j ↦ modeOscillation (particularCopyData p v c u l j)
          (particularStrip p) (p.particular l).directions particularChart) := by
  have ha (j : ℤ) (n : ℕ) :
      Invariant (((0 : CycleSlow), 1), (0 : Plane))
        (((particularCopyData p v c u l j).commonCorrected (particularStrip p)
          (p.particular l).directions).amplitude n) := by
    apply CopyData.commonCorrected_invariant
    · intro m k
      exact nativeCutoff_invariant ((0 : CycleSlow), (1 : ℝ)) _ _ k
    · intro m k
      exact complexCopyVelocity_invariant (angleTangent_invariant _) (angleLift_invariant _)
        _ ((p.particular l).length_pos m).le k
    · exact hR
    · exact hr
    · intro m
      exact Invariant.const _
    · intro m
      exact ⟨_, residualCarrier_affine _ _ j m⟩
  funext n x i
  unfold CycleParameters.particularBlock
  rw [StateReindex.block_oscillation]
  change ((p.particular l).updateBlock _ _ _ _ _ _ _).oscillation n
    (cycleAssoc x.1, x.2) i = _
  rw [ParticularParameters.updateBlock, assembledBlock_value]
  apply Finset.sum_congr rfl
  intro j _hj
  have hi := invariant_angleShuffle (ha j n) (cycleAssoc x.1) x.2
  have hc := residualCarrier_character (p.particular l).background
    (StateReindex.block cycleAssoc.symm (v.blocks l)) j hf n (cycleAssoc x.1, x.2)
  change Complex.re (_ * _) = Complex.re
    ((((particularCopyData p v c u l j).commonCorrected (particularStrip p)
      (p.particular l).directions).amplitude n (angleShuffle (cycleAssoc x.1, x.2)) i) *
      carrier ((residualCarrier (p.particular l).background
        (StateReindex.block cycleAssoc.symm (v.blocks l)) j).frequency n)
        ((residualCarrier (p.particular l).background
          (StateReindex.block cycleAssoc.symm (v.blocks l)) j).phase n)
          (angleShuffle (cycleAssoc x.1, x.2)))
  rw [hc, hi]
  rfl

end ParticularCycle

/-! ## The signed update, using the post-particular request -/

section SignedCycle

open CorrectionStep CopyAngularInvariance

/-- The signed coefficient amplitude is shift covariant from copy `i` to copy `j`
whenever its matrix, target, request, mask and fundamental are. -/
theorem signed_amplitude_deck (p : PeriodizedSignedParameters Point I) (s : StripData Point)
    (request : ℕ → Cylinder → Vec2) (n : ℕ) (i j : I) (x z : Cylinder)
    (hH : p.matrix j n (x + z) = p.matrix i n x)
    (hT : p.target j n (x + z) = p.target i n x)
    (hR : request n (x + z) = request n x)
    (hm : p.mask j n (x + z) = p.mask i n x)
    (hv : p.fundamental j n (x + z) = p.fundamental i n x) :
    (p.copyData s request).amplitude n j (x + z) = (p.copyData s request).amplitude n i x := by
  change complexify (SignedWaveUpdate.signedVector (HarmonicWaveInteraction.productStrip s)
    (p.matrix j) (p.target j) request (p.mask j) (p.fundamental j) p.column n (x + z)) =
    complexify (SignedWaveUpdate.signedVector (HarmonicWaveInteraction.productStrip s)
      (p.matrix i) (p.target i) request (p.mask i) (p.fundamental i) p.column n x)
  simp only [SignedWaveUpdate.signedVector, SignedWaveUpdate.signedScalar, hH, hT, hR, hm, hv]

/-- Angular symmetry of the primitive signed inputs: every input is invariant along the
angle direction `(0, 1)`, and the phase is affine in the angle with a slope matching the
angular frequency. -/
structure SignedAngles (p : PeriodizedSignedParameters Point I) (s : StripData Point)
    (request : ℕ → Cylinder → Vec2) where
  /-- The angular slope of the phase in band `n`. -/
  slope : ℕ → ℝ
  /-- The background radius is angle invariant. -/
  radius : ∀ n, Invariant ((0 : Point), 1) (p.base.radius n)
  /-- The radial field is angle invariant. -/
  radial : ∀ n, Invariant ((0 : Point), 1) (p.directions.radialField n)
  /-- The phase is affine in the angle with slope `slope n`. -/
  phase : ∀ n, AffinePhase ((0 : Point), 1) (slope n) (p.base.phase n)
  /-- Frequency times slope is the integer angular frequency. -/
  frequency_slope : ∀ n, p.base.frequency n * slope n = (p.angularFrequency n : ℝ)
  /-- The covariance matrices are angle invariant. -/
  matrix : ∀ i n, Invariant ((0 : Point), 1) (p.matrix i n)
  /-- The targets are angle invariant. -/
  target : ∀ i n, Invariant ((0 : Point), 1) (p.target i n)
  /-- The request is angle invariant. -/
  request : ∀ n, Invariant ((0 : Point), 1) (request n)
  /-- The masks are angle invariant. -/
  mask : ∀ i n, Invariant ((0 : Point), 1) (p.mask i n)
  /-- The homogeneous fundamentals are angle invariant. -/
  fundamental : ∀ i n, Invariant ((0 : Point), 1) (p.fundamental i n)
  /-- The cutoffs are angle invariant. -/
  cutoff : ∀ i n, Invariant ((0 : Point), 1) (p.cutoff i n)

namespace SignedAngles

variable {p : PeriodizedSignedParameters Point I} {s : StripData Point}
  {request : ℕ → Cylinder → Vec2} (h : SignedAngles p s request)

include h

/-- Each uncorrected signed copy amplitude is angle invariant. -/
theorem raw_invariant (n : ℕ) (i : I) :
    Invariant ((0 : Point), 1) ((p.copyData s request).amplitude n i) := by
  intro x t
  change complexify (SignedWaveUpdate.signedVector (HarmonicWaveInteraction.productStrip s)
    (p.matrix i) (p.target i) request (p.mask i) (p.fundamental i) p.column n
      (x + t • ((0 : Point), 1))) =
    complexify (SignedWaveUpdate.signedVector (HarmonicWaveInteraction.productStrip s)
      (p.matrix i) (p.target i) request (p.mask i) (p.fundamental i) p.column n x)
  simp only [SignedWaveUpdate.signedVector, SignedWaveUpdate.signedScalar,
    h.matrix i n x t, h.target i n x t, h.request n x t, h.mask i n x t,
    h.fundamental i n x t]

/-- The curl-corrected common signed amplitude is angle invariant. -/
theorem corrected_invariant (n : ℕ) :
    Invariant ((0 : Point), 1)
      (((p.copyData s request).commonCorrected (HarmonicWaveInteraction.productStrip s)
        p.directions).amplitude n) :=
  (p.copyData s request).commonCorrected_invariant _ _ _
    (fun n i ↦ h.cutoff i n) h.raw_invariant h.radius h.radial
    (fun _ ↦ Invariant.const _) (fun n ↦ ⟨h.slope n, h.phase n⟩) n

/-- Frequency times phase is its value at angle zero plus the angular frequency times the
angle. -/
theorem phase_split (n : ℕ) (x : Cylinder) :
    p.base.frequency n * p.base.phase n x =
      p.base.frequency n * p.base.phase n (x.1, 0) + (p.angularFrequency n : ℝ) * x.2 := by
  rw [affinePhase_eq_zeroSlice (h.phase n) x.1 x.2, mul_add, ← mul_assoc, h.frequency_slope]

/-- The exact signed block is the single mode oscillation of its copy family, read in
the identity chart. -/
theorem block_eq_mode :
    (p.exactBlock s request).oscillation =
      modeOscillation (p.copyData s request) (HarmonicWaveInteraction.productStrip s)
        p.directions (LinearIsometryEquiv.refl ℝ Cylinder) := by
  funext n x i
  rw [PeriodizedSignedParameters.exactBlock, SignedWaveUpdate.blockOfCoefficients,
    SignedWaveUpdate.coefficientBlock_velocity]
  have hphase := h.phase_split n x
  have hc := HarmonicFields.character_eq_carrier 1 (p.base.frequency n) (p.base.phase n) x
  simp only [Int.cast_one, mul_one] at hc
  change Complex.re (_ * HarmonicFields.character 1
    (p.base.frequency n * p.base.phase n (x.1, 0) + (p.angularFrequency n : ℝ) * x.2)) =
    Complex.re (_ * carrier (p.base.frequency n) (p.base.phase n) x)
  rw [← hphase, hc]
  have hi := invariant_eq_zeroSlice (h.corrected_invariant n) x.1 x.2
  have he := congrArg (fun v : ComplexVector ↦
    (v i * carrier (p.base.frequency n) (p.base.phase n) x).re) hi.symm
  simp only [Prod.mk.eta] at he
  exact he

end SignedAngles

end SignedCycle

/-! ## Moving radial edges of the coefficients

At a flat radial boundary the coefficient need not have a zero germ. Its interior
jet bounds give smoothness across that boundary instead. The conclusions concern the
original coefficient, which agrees with the constructed extension because it vanishes
outside the window.
-/

section RadialEdges

open WaveEdgeExtension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A coefficient smooth inside the window `a < ρ < b`, with boundary jet controls and
zero values outside the window, is smooth on all of `Ω`, and all its iterated
derivatives vanish on the edges `ρ = a` and `ρ = b`. -/
theorem moving_edge_regular {Ω : Set D} (hΩ : IsOpen Ω) {ρ : D → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f)
    (hz : ∀ x ∈ Ω, x ∉ window ρ a b → f x = 0) :
    ContDiffOn ℝ ∞ f Ω ∧
      ∀ n x, x ∈ Ω → (ρ x = a ∨ ρ x = b) → iteratedFDeriv ℝ n f x = 0 := by
  have he : EqOn (extension ρ a b f) f Ω := fun x hx ↦ by
    by_cases hi : x ∈ window ρ a b
    · exact extension_inside ρ a b f hi
    · rw [extension_outside ρ a b f hi, hz x hx hi]
  refine ⟨(extension_contDiffOn hΩ hρ ha hab hcL hcR hf hB).congr (fun x hx ↦ (he hx).symm), ?_⟩
  intro n x hx hedge
  have hg : extension ρ a b f =ᶠ[𝓝 x] f := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact he hy
  rw [← (hg.iteratedFDeriv ℝ n).self_of_nhds]
  exact iteratedFDeriv_extension_edge hΩ hρ ha hab hcL hcR hf hB n hx hedge

end RadialEdges

end NavierStokes.SelectedWaveRegularity
