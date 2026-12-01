/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Periodic.CopyGluing

/-!
# Whole-lift bounds from the native copies

A `CopyData` record holds one background and, for every rectangle copy, an
amplitude, a pressure and a cutoff. The localized copies are summed over the
lattice of the auxiliary torus into common wave coefficients. The class bounds of
Definitions 6.4 and 6.5 pass from the native copies to the whole lift through the
gluing lemmas of `NavierStokes.Waves.Periodic.CopyGluing`. The copy that meets a
point may depend on both the band and the point, and the constants in the native
estimates are chosen before the band, copy and evaluation point.

The Gaussian error is the sum of cutoff-derivative terms plus one uncovered-source
term, so the source is never summed once for every inactive copy.

## Main definitions

* `CopyData`: the background and the per-copy amplitudes, pressures and cutoffs.
* `CopyData.commonCorrected`: the summed coefficients with their curl correction.
* `CopyData.globalGaussian`: the global Gaussian error.

## Main results

* `CopyData.common_cancellation`: the native harmonic cancellation of each copy holds for the
  corrected common coefficients on the whole lift.
* `CopyData.common_divergence_zero`: native divergence-freeness passes to the common
  coefficients.
* `CopyData.globalGaussian_invariant`: the global error is invariant along a translation.
-/

open NavierStokes.HarmonicCalculus (ComplexVector)

noncomputable section

namespace NavierStokes.PeriodizedWaveBounds

open Set Function Filter WeightedClasses
open scoped Topology ContDiff BigOperators

section WaveData

open HarmonicCalculus LinearWaveBounds
open CurlClassBounds
open ParticularWaveAssembly

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Local raw copies share one physical carrier and background.  Their
amplitudes and pressures may differ in every copy and need not be periodic. -/
structure CopyData (D I : Type) where
  /-- The shared background coefficients: radius, frequency, phase and the other slots. -/
  background : WaveCoefficients D
  /-- The amplitude of copy `i` at band `n`. -/
  amplitude : ℕ → I → D → ComplexVector
  /-- The pressure of copy `i` at band `n`. -/
  pressure : ℕ → I → D → ℂ
  /-- The cutoff of copy `i` at band `n`. -/
  cutoff : ℕ → I → D → ℝ
  /-- The Gaussian source at band `n`, shared by all copies. -/
  source : ℕ → D → ComplexVector

namespace CopyData

variable (a : CopyData D I)

/-- The wave coefficients of copy `i`, before localization. -/
noncomputable def raw (i : I) : WaveCoefficients D :=
  { a.background with amplitude := fun n ↦ a.amplitude n i
                      pressure := fun n ↦ a.pressure n i }

/-- The wave coefficients of copy `i`, multiplied by its cutoff. -/
noncomputable def localized (i : I) : WaveCoefficients D :=
  (a.raw i).withCutoff (fun n ↦ a.cutoff n i)

/-- The localized coefficients of copy `i` with their curl correction added. -/
noncomputable def corrected (s : StripData D) (d : GraphDirections D) (i : I) :
    WaveCoefficients D := (a.raw i).corrected s d (fun n ↦ a.cutoff n i)

/-- The good coefficient of copy `i`, from the cutoff-and-curl formula. -/
noncomputable def localGood (s : StripData D) (d : GraphDirections D) (n : ℕ) (i : I) :
    D → ComplexVector := (a.raw i).constructedGood s d (fun n ↦ a.cutoff n i) n

/-- The fast derivative of the cutoff of copy `i` times its amplitude. -/
noncomputable def localTail (d : GraphDirections D) (n : ℕ) (i : I) (x : D) : ComplexVector :=
  d.fastDerivative (fun n ↦ a.cutoff n i) n x • a.amplitude n i x

/-- The Gaussian slot error of copy `i`. -/
noncomputable def localGaussian (d : GraphDirections D) (n : ℕ) (i : I) : D → ComplexVector :=
  excludedSlotError d (fun n ↦ a.cutoff n i) (fun n ↦ a.amplitude n i) a.source n

/-- The common coefficients: the background with the copy sums of the localized amplitudes and
pressures. Each copy is cut off before the sum and before the curl correction. -/
noncomputable def common : WaveCoefficients D :=
  { a.background with
    amplitude := fun n ↦ copySum (fun i ↦ (a.localized i).amplitude n)
    pressure := fun n ↦ copySum (fun i ↦ (a.localized i).pressure n) }

/-- The common coefficients with the curl correction of their sum added. -/
noncomputable def commonCorrected (s : StripData D) (d : GraphDirections D) :
    WaveCoefficients D := a.common.addAmplitude (a.common.curlCorrection s d)

/-- A global good coefficient, assembled from the cutoff-and-curl
formula on each native copy. -/
noncomputable def globalGood (s : StripData D) (d : GraphDirections D) (n : ℕ) :
    D → ComplexVector := copySum (a.localGood s d n)

/-- The sum of all copy cutoffs. -/
noncomputable def cutoffSum (n : ℕ) : D → ℝ := copySum (a.cutoff n)

/-- The sum of the cutoff-derivative tails over all copies. -/
noncomputable def globalTail (d : GraphDirections D) (n : ℕ) : D → ComplexVector :=
  copySum (a.localTail d n)

/-- The shared source occurs once.  This definition also makes sense off
every native patch and preserves the uncovered-source term there. -/
noncomputable def globalGaussian (d : GraphDirections D) (n : ℕ) (x : D) : ComplexVector :=
  a.globalTail d n x + (1 - a.cutoffSum n x) • a.source n x

/-- The Gaussian slot error of a copy is its tail plus the uncovered part of the source. -/
theorem localGaussian_eq (d : GraphDirections D) (n : ℕ) (i : I) (x : D) :
    a.localGaussian d n i x = a.localTail d n i x + (1 - a.cutoff n i x) • a.source n x := rfl

omit [NormedSpace ℝ D] in
/-- The localized amplitude of copy `i` is supported in cell `i`. -/
theorem localized_amplitude_support (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i) (n : ℕ) (i : I) :
    support ((a.localized i).amplitude n) ⊆ K.carrier n i := by
  intro x hx
  apply hs n i
  intro hz
  exact hx (by simp [localized, raw, WaveCoefficients.withCutoff, hz])

omit [NormedSpace ℝ D] in
/-- The localized pressure of copy `i` is supported in cell `i`. -/
theorem localized_pressure_support (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i) (n : ℕ) (i : I) :
    support ((a.localized i).pressure n) ⊆ K.carrier n i := by
  intro x hx
  apply hs n i
  intro hz
  exact hx (by simp [localized, raw, WaveCoefficients.withCutoff, hz])

omit [NormedSpace ℝ D] in
/-- Near a point of cell `i`, the common amplitude is the localized amplitude of copy `i`. -/
theorem common_amplitude_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (n : ℕ) {i : I} {x : D} (hx : x ∈ K.carrier n i) :
    a.common.amplitude n =ᶠ[𝓝 x] (a.localized i).amplitude n :=
  copySum_germ K n _ (a.localized_amplitude_support K hs n) hx

omit [NormedSpace ℝ D] in
/-- Near a point of cell `i`, the common pressure is the localized pressure of copy `i`. -/
theorem common_pressure_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (n : ℕ) {i : I} {x : D} (hx : x ∈ K.carrier n i) :
    a.common.pressure n =ᶠ[𝓝 x] (a.localized i).pressure n :=
  copySum_germ K n _ (a.localized_pressure_support K hs n) hx

/-- Near a point of cell `i`, the corrected common amplitude is the corrected amplitude of
copy `i`. -/
theorem commonCorrected_amplitude_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (s : StripData D) (d : GraphDirections D) (n : ℕ) {i : I} {x : D}
    (hx : x ∈ K.carrier n i) :
    (a.commonCorrected s d).amplitude n =ᶠ[𝓝 x] (a.corrected s d i).amplitude n :=
  realizedCoefficient_germ (a.common_amplitude_germ K hs n hx) (a.background.frequency n)
    (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
    (d.axialField s n) (a.background.phase n)

/-- Near a point of cell `i`, the harmonic residual of the corrected common
  coefficients is that of copy `i`. -/
private theorem commonCorrected_residual_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (s : StripData D) (d : GraphDirections D) (n : ℕ) {i : I} {x : D}
    (hx : x ∈ K.carrier n i) :
    (a.commonCorrected s d).harmonicResidual s d n =ᶠ[𝓝 x]
      (a.corrected s d i).harmonicResidual s d n :=
  linearResidual_germ
    (vectorMode_germ (a.commonCorrected_amplitude_germ K hs s d n hx)
      (a.background.frequency n) (a.background.phase n))
    (mode_germ (a.common_pressure_germ K hs n hx)
      (a.background.frequency n) (a.background.phase n))
    (s.epsilon n) (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
    (d.axialField s n)
    (LinearWaveResidual.timeDirection (s.epsilon n) (d.fastField n) (fun _ ↦ d.slow))
    (LinearWaveResidual.complexBase (a.background.radius n) (a.background.radialBase n)
      (a.background.frequencyBase n) (a.background.axialBase n))

omit [NormedSpace ℝ D] in
/-- Where the cutoff of copy `i` vanishes locally, so do its localized amplitude and pressure. -/
theorem localized_zero_germs {n : ℕ} {i : I} {x : D}
    (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) :
    (a.localized i).amplitude n =ᶠ[𝓝 x] (fun _ ↦ 0) ∧
      (a.localized i).pressure n =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  constructor <;> filter_upwards [hψ] with y hy <;>
    simp [localized, raw, WaveCoefficients.withCutoff, hy]

/-- Where the cutoff of copy `i` vanishes locally, so does its corrected amplitude. -/
theorem corrected_zero_germ (s : StripData D) (d : GraphDirections D)
    {n : ℕ} {i : I} {x : D} (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) :
    (a.corrected s d i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have h := realizedCoefficient_germ (a.localized_zero_germs hψ).1
    (a.background.frequency n) (a.background.radius n) (d.radialField n)
    (fun _ ↦ d.angular) (d.axialField s n) (a.background.phase n)
  simp only [realizedCoefficient_zero] at h
  exact h

/-- Where the cutoff of copy `i` vanishes locally, so does its good coefficient. -/
private theorem localGood_zero_germ (s : StripData D) (d : GraphDirections D)
    {n : ℕ} {i : I} {x : D} (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) :
    a.localGood s d n i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hc := curlCorrection_germ (a.localized_zero_germs hψ).1
    (a.background.frequency n) (a.background.radius n) (a.background.phase n)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
  simp only [coefficient_zero, curlRemainder_zero] at hc
  have hp := principal_germ hc (Filter.EventuallyEq.refl (𝓝 x) (fun _ : D ↦ (0 : ℂ)))
    (s.epsilon n) (a.background.frequency n) (a.background.radius n)
    (a.background.frequencyBase n) (a.background.axialBase n) (a.background.phase n)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n) (d.fastField n)
  have hr := remainder_germ (a.corrected_zero_germ s d hψ) (a.localized_zero_germs hψ).2
    (s.epsilon n) (a.background.frequency n) (a.background.radius n)
    (a.background.radialBase n) (a.background.frequencyBase n) (a.background.axialBase n)
    (a.background.phase n) (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    (d.fastField n) (fun _ ↦ d.slow)
  simp only [principal_zero] at hp
  simp only [remainder_zero] at hr
  filter_upwards [hp, hr] with y hpy hry
  change (a.raw i).principalVelocity s d ((a.localized i).curlCorrection s d) n y +
    (a.corrected s d i).remainder s d n y = 0
  change (a.raw i).principalVelocity s d ((a.localized i).curlCorrection s d) n y = 0 at hpy
  change (a.corrected s d i).remainder s d n y = 0 at hry
  rw [hpy, hry, add_zero]

/-- Where the cutoff of copy `i` vanishes locally, so does its tail. -/
theorem localTail_zero_germ (d : GraphDirections D)
    {n : ℕ} {i : I} {x : D} (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) :
    a.localTail d n i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hD := along_germ hψ (d.fastField n)
  filter_upwards [hD] with y hy
  change along (d.fastField n) (a.cutoff n i) y • _ = 0
  rw [hy]
  simp [HarmonicCalculus.along]

/-- The good coefficient of copy `i` is supported in cell `i`. -/
theorem localGood_support (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (s : StripData D) (d : GraphDirections D) (n : ℕ) (i : I) :
    support (a.localGood s d n i) ⊆ K.carrier n i := by
  intro x hx
  by_contra hn
  exact hx
    (a.localGood_zero_germ s d (zero_germ_of_support (K.closed n i) (hs n i) hn)).self_of_nhds

/-- The tail of copy `i` is supported in cell `i`. -/
private theorem localTail_support (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (d : GraphDirections D) (n : ℕ) (i : I) :
    support (a.localTail d n i) ⊆ K.carrier n i := by
  intro x hx
  by_contra hn
  exact hx (a.localTail_zero_germ d (zero_germ_of_support (K.closed n i) (hs n i) hn)).self_of_nhds

omit [NormedSpace ℝ D] in
/-- Outside every cell, the common amplitude and pressure vanish locally. -/
theorem common_zero_germs (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    {n : ℕ} {x : D} (hx : ∀ i, x ∉ K.carrier n i) :
    a.common.amplitude n =ᶠ[𝓝 x] (fun _ ↦ 0) ∧
      a.common.pressure n =ᶠ[𝓝 x] (fun _ ↦ 0) :=
  ⟨copySum_zero_germ K n _ (a.localized_amplitude_support K hs n) hx,
    copySum_zero_germ K n _ (a.localized_pressure_support K hs n) hx⟩

/-- Outside every cell, the corrected common amplitude vanishes locally. -/
theorem commonCorrected_zero_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (s : StripData D) (d : GraphDirections D) {n : ℕ} {x : D}
    (hx : ∀ i, x ∉ K.carrier n i) :
    (a.commonCorrected s d).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have h := realizedCoefficient_germ (a.common_zero_germs K hs hx).1
    (a.background.frequency n) (a.background.radius n) (d.radialField n)
    (fun _ ↦ d.angular) (d.axialField s n) (a.background.phase n)
  simp only [realizedCoefficient_zero] at h
  exact h

/-- Outside every cell, the harmonic residual of the corrected common coefficients vanishes
locally. -/
private theorem commonResidual_zero_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (s : StripData D) (d : GraphDirections D) {n : ℕ} {x : D}
    (hx : ∀ i, x ∉ K.carrier n i) :
    (a.commonCorrected s d).harmonicResidual s d n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hu : vectorMode (a.background.frequency n) (a.background.phase n)
      ((a.commonCorrected s d).amplitude n) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [a.commonCorrected_zero_germ K hs s d hx] with y hy
    ext i
    simp only [vectorMode, mode, hy, Pi.zero_apply, zero_mul]
  have hp : mode (a.background.frequency n) (a.background.phase n)
      (a.common.pressure n) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [(a.common_zero_germs K hs hx).2] with y hy
    simp only [mode, hy, zero_mul]
  have h := linearResidual_germ hu hp (s.epsilon n) (a.background.radius n)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    (LinearWaveResidual.timeDirection (s.epsilon n) (d.fastField n) (fun _ ↦ d.slow))
    (LinearWaveResidual.complexBase (a.background.radius n) (a.background.radialBase n)
      (a.background.frequencyBase n) (a.background.axialBase n))
  simp only [linearResidual_zero] at h
  exact h

/-- The global Gaussian field has the full native error as its germ, with
both terms and all cutoff derivatives unchanged. -/
theorem globalGaussian_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (d : GraphDirections D) (n : ℕ) {i : I} {x : D} (hx : x ∈ K.carrier n i) :
    a.globalGaussian d n =ᶠ[𝓝 x] a.localGaussian d n i := by
  have hT := copySum_germ K n _ (a.localTail_support K hs d n) hx
  have hψ := copySum_germ K n (a.cutoff n) (hs n) hx
  filter_upwards [hT, hψ] with y hTy hψy
  change copySum (a.localTail d n) y + (1 - copySum (a.cutoff n) y) • a.source n y =
    a.localTail d n i y + (1 - a.cutoff n i y) • a.source n y
  rw [hTy, hψy]

/-- The exact uncovered-source term persists outside the cutoff cells. -/
theorem globalGaussian_uncovered_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (d : GraphDirections D) {n : ℕ} {x : D} (hx : ∀ i, x ∉ K.carrier n i) :
    a.globalGaussian d n =ᶠ[𝓝 x] a.source n := by
  have hT := copySum_zero_germ K n _ (a.localTail_support K hs d n) hx
  have hψ := copySum_zero_germ K n (a.cutoff n) (hs n) hx
  filter_upwards [hT, hψ] with y hTy hψy
  change copySum (a.localTail d n) y + (1 - copySum (a.cutoff n) y) • a.source n y = _
  rw [hTy, hψy]
  simp only [sub_zero, one_smul, zero_add]

/-- Local native cancellation implies cancellation everywhere on the
whole lift.  The source need not vanish on the uncovered complement. -/
theorem common_cancellation (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (s : StripData D) (d : GraphDirections D)
    (hlocal : ∀ n i x, x ∈ s.domain → x ∈ K.carrier n i →
      (a.corrected s d i).harmonicResidual s d n x +
          (fun j ↦ a.source n x j * carrier (a.background.frequency n) (a.background.phase n) x) =
        (fun j ↦ (a.localGood s d n i x j + a.localGaussian d n i x j) *
          carrier (a.background.frequency n) (a.background.phase n) x))
    (n : ℕ) {x : D} (hx : x ∈ s.domain) :
    (a.commonCorrected s d).harmonicResidual s d n x +
        (fun j ↦ a.source n x j * carrier (a.background.frequency n) (a.background.phase n) x) =
      (fun j ↦ (a.globalGood s d n x j + a.globalGaussian d n x j) *
        carrier (a.background.frequency n) (a.background.phase n) x) := by
  classical
  by_cases h : ∃ i, x ∈ K.carrier n i
  · obtain ⟨i, hi⟩ := h
    rw [(a.commonCorrected_residual_germ K hs s d n hi).self_of_nhds,
      globalGood, (copySum_germ K n _ (a.localGood_support K hs s d n) hi).self_of_nhds,
      (a.globalGaussian_germ K hs d n hi).self_of_nhds]
    exact hlocal n i x hx hi
  · have hn := not_exists.mp h
    rw [(a.commonResidual_zero_germ K hs s d hn).self_of_nhds,
      globalGood, (copySum_zero_germ K n _ (a.localGood_support K hs s d n) hn).self_of_nhds,
      (a.globalGaussian_uncovered_germ K hs d hn).self_of_nhds]
    simp only [zero_add, Pi.zero_apply]

/-- Where the cutoff of a copy is locally one, its Gaussian slot error vanishes locally. -/
theorem localGaussian_zero_of_cutoff_one (d : GraphDirections D)
    {n : ℕ} {i : I} {x : D} (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 1) :
    a.localGaussian d n i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hD := along_germ hψ (d.fastField n)
  filter_upwards [hψ, hD] with y hψy hDy
  change along (d.fastField n) (a.cutoff n i) y • _ + (1 - a.cutoff n i y) • _ = 0
  rw [hDy, hψy]
  simp [along]

/-- Where the amplitude and source vanish locally, the Gaussian slot error vanishes locally. -/
theorem localGaussian_zero_of_fields (d : GraphDirections D)
    {n : ℕ} {i : I} {x : D}
    (hu : a.amplitude n i =ᶠ[𝓝 x] fun _ ↦ 0) (hf : a.source n =ᶠ[𝓝 x] fun _ ↦ 0) :
    a.localGaussian d n i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [hu, hf] with y huy hfy
  simp only [localGaussian, excludedSlotError, huy, hfy, smul_zero, add_zero]

/-- The globally assembled velocity is the curl of the globally
assembled potential whenever the native construction has that identity. -/
theorem common_realizes_curl (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (s : StripData D) (d : GraphDirections D)
    (hnative : ∀ n i x, x ∈ s.domain → x ∈ K.carrier n i →
      cylindricalCurl (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
        (d.axialField s n) ((a.localized i).curlPotential s d n) x =
      vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.corrected s d i).amplitude n) x)
    (n : ℕ) {x : D} (hx : x ∈ s.domain) :
    cylindricalCurl (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
      (d.axialField s n) (a.common.curlPotential s d n) x =
    vectorMode (a.background.frequency n) (a.background.phase n)
      ((a.commonCorrected s d).amplitude n) x := by
  classical
  by_cases h : ∃ i, x ∈ K.carrier n i
  · obtain ⟨i, hi⟩ := h
    have hP : a.common.curlPotential s d n =ᶠ[𝓝 x] (a.localized i).curlPotential s d n :=
      potential_germ (a.common_amplitude_germ K hs n hi) (a.background.frequency n)
        (a.background.radius n) (a.background.phase n) (d.radialField n) (fun _ ↦ d.angular)
        (d.axialField s n)
    rw [(curl_germ hP (a.background.radius n)
      (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)).self_of_nhds]
    rw [(vectorMode_germ (a.commonCorrected_amplitude_germ K hs s d n hi)
      (a.background.frequency n) (a.background.phase n)).self_of_nhds]
    exact hnative n i x hx hi
  · have hn := not_exists.mp h
    have hA : a.common.curlPotential s d n =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have h := potential_germ (a.common_zero_germs K hs hn).1 (a.background.frequency n)
        (a.background.radius n) (a.background.phase n) (d.radialField n)
        (fun _ ↦ d.angular) (d.axialField s n)
      simp only [vectorPotential_zero] at h
      exact h
    rw [(curl_germ hA (a.background.radius n)
      (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)).self_of_nhds]
    rw [(vectorMode_germ (a.commonCorrected_zero_germ K hs s d hn)
      (a.background.frequency n) (a.background.phase n)).self_of_nhds]
    ext i
    simp [cylindricalCurl_zero, HarmonicCalculus.vectorMode, HarmonicCalculus.mode]

/-- A local differential identity is transported through full neighborhood
germs, so the support boundary contributes no extra divergence. -/
theorem common_divergence_zero (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (s : StripData D) (d : GraphDirections D)
    (hnative : ∀ n i x, x ∈ s.domain → x ∈ K.carrier n i →
      cylindricalDivergence (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
        (d.axialField s n) (vectorMode (a.background.frequency n) (a.background.phase n)
          ((a.corrected s d i).amplitude n)) x = 0)
    (n : ℕ) {x : D} (hx : x ∈ s.domain) :
    cylindricalDivergence (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
      (d.axialField s n) (vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.commonCorrected s d).amplitude n)) x = 0 := by
  classical
  by_cases h : ∃ i, x ∈ K.carrier n i
  · obtain ⟨i, hi⟩ := h
    have hg := divergence_germ (vectorMode_germ (a.commonCorrected_amplitude_germ K hs s d n hi)
      (a.background.frequency n) (a.background.phase n)) (a.background.radius n)
      (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    exact hg.self_of_nhds.trans (hnative n i x hx hi)
  · have hu : vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.commonCorrected s d).amplitude n) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      filter_upwards [a.commonCorrected_zero_germ K hs s d (not_exists.mp h)] with y hy
      ext i
      simp only [HarmonicCalculus.vectorMode, HarmonicCalculus.mode, hy, Pi.zero_apply, zero_mul]
    have hg := divergence_germ hu (a.background.radius n) (d.radialField n)
      (fun _ ↦ d.angular) (d.axialField s n)
    simpa only [cylindricalDivergence_zero] using hg.self_of_nhds

open CopyAngularInvariance in
/-- The common amplitude is invariant along `v` when every cutoff and amplitude is. -/
theorem common_amplitude_invariant (v : D)
    (hψ : ∀ n i, Invariant v (a.cutoff n i))
    (hu : ∀ n i, Invariant v (a.amplitude n i)) (n : ℕ) :
    Invariant v (a.common.amplitude n) :=
  Invariant.tsum_invariant (fun i ↦ (hψ n i).map₂ (hu n i) (fun r u ↦ r • u))

open CopyAngularInvariance in
/-- The common pressure is invariant along `v` when every cutoff and pressure is. -/
theorem common_pressure_invariant (v : D)
    (hψ : ∀ n i, Invariant v (a.cutoff n i))
    (hp : ∀ n i, Invariant v (a.pressure n i)) (n : ℕ) :
    Invariant v (a.common.pressure n) :=
  Invariant.tsum_invariant (fun i ↦ (hψ n i).map₂ (hp n i) (fun r p ↦ (r : ℂ) * p))

open CopyAngularInvariance in
/-- The corrected common amplitude is invariant along `v` when its inputs are
  and every phase is affine along `v`. -/
theorem commonCorrected_invariant (s : StripData D) (d : GraphDirections D) (v : D)
    (hψ : ∀ n i, Invariant v (a.cutoff n i))
    (hu : ∀ n i, Invariant v (a.amplitude n i))
    (hR : ∀ n, Invariant v (a.background.radius n))
    (hr : ∀ n, Invariant v (d.radialField n))
    (hz : ∀ n, Invariant v (d.axialField s n))
    (hΦ : ∀ n, ∃ m, AffinePhase v m (a.background.phase n)) (n : ℕ) :
    Invariant v ((a.commonCorrected s d).amplitude n) := by
  obtain ⟨m, hm⟩ := hΦ n
  exact realizedCoefficient_invariant (hR n) (hr n) (Invariant.const _) (hz n) hm
    (a.common_amplitude_invariant v hψ hu n) (a.background.frequency n)

open CopyAngularInvariance in
/-- The global Gaussian error is invariant along `v` when every cutoff, every amplitude and the
source are. -/
theorem globalGaussian_invariant (d : GraphDirections D) (v : D)
    (hψ : ∀ n i, Invariant v (a.cutoff n i))
    (hu : ∀ n i, Invariant v (a.amplitude n i))
    (hf : ∀ n, Invariant v (a.source n)) (n : ℕ) :
    Invariant v (a.globalGaussian d n) := by
  have hT : Invariant v (a.globalTail d n) := Invariant.tsum_invariant (fun i ↦
    ((hψ n i).along (Invariant.const _)).map₂ (hu n i) (fun r u ↦ r • u))
  have hS : Invariant v (a.cutoffSum n) := Invariant.tsum_invariant (hψ n)
  exact hT.map₂ (hS.map₂ (hf n) (fun r f ↦ (1 - r) • f)) (fun u w ↦ u + w)

open CopyAngularInvariance in
/-- The global good coefficient is invariant in the angular direction when its inputs are
  and every phase is affine in that direction. -/
theorem globalGood_invariant (s : StripData D) (d : GraphDirections D)
    (hψ : ∀ n i, Invariant d.angular (a.cutoff n i))
    (hu : ∀ n i, Invariant d.angular (a.amplitude n i))
    (hp : ∀ n i, Invariant d.angular (a.pressure n i))
    (hR : ∀ n, Invariant d.angular (a.background.radius n))
    (hb : ∀ n, Invariant d.angular (a.background.radialBase n))
    (hF : ∀ n, Invariant d.angular (a.background.frequencyBase n))
    (hG : ∀ n, Invariant d.angular (a.background.axialBase n))
    (hr : ∀ n, Invariant d.angular (d.radialField n))
    (hz : ∀ n, Invariant d.angular (d.axialField s n))
    (hΦ : ∀ n, ∃ m, AffinePhase d.angular m (a.background.phase n)) (n : ℕ) :
    Invariant d.angular (a.globalGood s d n) :=
  Invariant.tsum_invariant (fun i ↦ constructedGood_invariant (a := a.raw i)
    (fun n ↦ a.cutoff n i) hR hb hF hG hr hz hΦ (fun n ↦ hu n i) (fun n ↦ hp n i)
    (fun n ↦ hψ n i) n)

end CopyData

end WaveData

section ParticularData

open CommonCoverSolve TorusInverse TorusAverages ParticularWaveBounds
open ParticularWaveAssembly HarmonicCalculus LinearWaveBounds
open CorrectionState ErrorHarmonics

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Complex copy solves with arbitrary band-dependent entry/exit
times.  In particular, a transported clock may use `exit = length / clock`.
The tangent coefficients, source, geometry, and frequency are the
inputs of `complexCopyVelocity` and its projected pressure. -/
noncomputable def complexCopyData (base : WaveCoefficients (P × Plane))
    (t : ℕ → TangentData P ℝ^3) (source : ℕ → P × Plane → ComplexVector)
    (g : ℕ → Geometry) (entry exit : ℕ → ℝ) (hab : ∀ n, entry n ≤ exit n)
    (κ : ℕ → Plane → ℝ) : CopyData (P × Plane) Frequency where
  background := base
  amplitude n k := complexCopyVelocity (t n) (source n) (g n) (hab n) k
  pressure n k := complexCopyPressure (t n) (source n) (g n) (hab n) k (base.frequency n)
  cutoff n k z := κ n ((g n).coordinates k z.2)
  source := source

end ParticularData

end NavierStokes.PeriodizedWaveBounds
