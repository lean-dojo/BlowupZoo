/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Localization.GaussianCoverage

/-!
# Support preservation for harmonic labels

The wave support convention at the end of Section 6.4 comes from the path (6.21), which keeps the
slow and transverse variables fixed, so a source that vanishes along the whole path gives a zero
linear solution with zero initial data. The argument uses the entire path, not a pointwise zero of
the source. The Gaussian clock cutoff vanishes near times outside its closed window, which gives the
temporal boundary of a carrier; the source gives the slow and transverse boundaries. The coefficient
assemblies of Section 7 (mode blocks, sums of blocks and the carrier-retaining update) keep the
prescribed supports, as used in the correction cycle of Proposition 9.6.

## Main results

* `common_zero_germs_of_native`: the assembled fields vanish near a point where the source and,
  in each covering copy, the cutoff or the raw fields vanish.
* `nativeCutoff_source_time_zero_germ`: the clock cutoff vanishes near times outside its
  window.
* `complexCopyPressure_zero_germ`: the particular pressure vanishes near a point whose path has
  vanishing source.
* `assembledBlock_inputSupport`, `blockOfCoefficients_inputSupport`: the coefficient assemblies
  keep the support.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.4: the wave support convention for the initial-value equations, after Proposition 6.6.
-/

noncomputable section

namespace NavierStokes.LabelSupportPreservation

open Set Function Filter WeightedClasses
open HarmonicCalculus LinearWaveBounds PeriodizedWaveBounds
open CommonCoverSolve TorusInverse ParticularWaveBounds PrimaryPulseBounds
open scoped Topology ContDiff BigOperators ComplexConjugate

section CopyGerms

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [NormedSpace ℝ D] in
/-- If the raw pressure vanishes near `x`, so does the localized pressure. -/
theorem localized_pressure_zero_of_raw (a : CopyData D I)
    {n : ℕ} {i : I} {x : D} (hp : a.pressure n i =ᶠ[𝓝 x] fun _ ↦ 0) :
    (a.localized i).pressure n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [hp] with y hy
  change (a.cutoff n i y : ℂ) * a.pressure n i y = 0
  rw [hy, mul_zero]

/-- The assembled fields vanish near `x` when the source vanishes there and, in every covering copy
whose carrier contains `x`, either the cutoff or both raw fields vanish near `x`. -/
theorem common_zero_germs_of_native (a : CopyData D I) (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    (s : StripData D) (d : GraphDirections D) {n : ℕ} {x : D}
    (hf : a.source n =ᶠ[𝓝 x] fun _ ↦ 0)
    (hnative : ∀ i, x ∈ K.carrier n i →
      (a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) ∨
        ((a.amplitude n i =ᶠ[𝓝 x] fun _ ↦ 0) ∧
         (a.pressure n i =ᶠ[𝓝 x] fun _ ↦ 0))) :
    ((a.commonCorrected s d).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (a.common.pressure n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (a.globalGaussian d n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  classical
  by_cases hc : ∃ i, x ∈ K.carrier n i
  · obtain ⟨i, hi⟩ := hc
    have hu := a.commonCorrected_amplitude_germ K hs s d n hi
    have hp := a.common_pressure_germ K hs n hi
    have hG := a.globalGaussian_germ K hs d n hi
    rcases hnative i hi with hz | ⟨hz, hpz⟩
    · refine ⟨hu.trans (a.corrected_zero_germ s d hz),
        hp.trans (a.localized_zero_germs hz).2, hG.trans ?_⟩
      have ht := a.localTail_zero_germ d hz
      filter_upwards [ht, hf] with y hty hfy
      rw [a.localGaussian_eq, hty, hfy, smul_zero, add_zero]
    · have hl : (a.localized i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hz] with y hy
        change a.cutoff n i y • a.amplitude n i y = 0
        rw [hy, smul_zero]
      have hc := ParticularWaveAssembly.realizedCoefficient_germ hl
        (a.background.frequency n) (a.background.radius n) (d.radialField n)
        (fun _ ↦ d.angular) (d.axialField s n) (a.background.phase n)
      simp only [realizedCoefficient_zero] at hc
      exact ⟨hu.trans hc, hp.trans (localized_pressure_zero_of_raw a hpz),
        hG.trans (a.localGaussian_zero_of_fields d hz hf)⟩
  · have hn : ∀ i, x ∉ K.carrier n i := fun i hi ↦ hc ⟨i, hi⟩
    exact ⟨a.commonCorrected_zero_germ K hs s d hn,
      (a.common_zero_germs K hs hn).2,
      (a.globalGaussian_uncovered_germ K hs d hn).trans hf⟩

end CopyGerms

section NativeGeometry

/-- Outside the closed Gaussian source window `[L/(6c), 5L/(6c)]`, the clock cutoff vanishes near
the point, even inside the padded cell. -/
theorem nativeCutoff_source_time_zero_germ {r L c : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hc : 0 < c) {z : Plane}
    (hz : z.2 ∉ Icc ((L / c) / 6) (5 * (L / c) / 6)) :
    SelectedGaussianCoverage.nativeCutoff r L hr hL c =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hlen : 0 < L / c := div_pos hL hc
  have hd : 1 / 3 < |z.2 / (L / c) - 1 / 2| := by
    by_contra! h
    obtain ⟨hlo, hhi⟩ := abs_le.mp h
    have hlow : (1 / 6 : ℝ) ≤ z.2 / (L / c) := by linarith
    have hhigh : z.2 / (L / c) ≤ (5 / 6 : ℝ) := by linarith
    have hl := (le_div_iff₀ hlen).mp hlow
    have hh := (div_le_iff₀ hlen).mp hhigh
    exact hz ⟨by nlinarith, by nlinarith⟩
  have hd' : 1 / 3 < |c * z.2 / L - 1 / 2| := by grind
  have ht : Continuous (fun y : Plane ↦ c * y.2 / L) :=
    (continuous_const.mul continuous_snd).div_const L
  have hg := (GaussianTailFlat.profile_eventually_zero hd').comp_tendsto ht.continuousAt
  filter_upwards [hg] with y hy
  simp only [comp_def] at hy
  simp only [SelectedGaussianCoverage.nativeCutoff, GaussianTailFlat.slotCutoff, hy, mul_zero]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The projected particular pressure vanishes near a point whose whole path has vanishing source;
the time coordinate lies in the open integration interval. -/
theorem complexCopyPressure_zero_germ (t : TangentData P ℝ^3)
    (g : Geometry) {a b : ℝ} (hab : a ≤ b) (k : Frequency) (frequency : ℝ)
    {f : P × Plane → ComplexVector} {x : P × Plane}
    (heta : (g.coordinates k x.2).2 ∈ Ioo a b)
    (hf : ∀ v ∈ Icc a b, f =ᶠ[𝓝 (x.1, g.path k x.2 v)] fun _ ↦ 0) :
    complexCopyPressure t f g hab k frequency =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hall := SelectedGaussianCoverage.whole_path_zero_germ g k hf
  have ht : Continuous (fun y : P × Plane ↦ (g.coordinates k y.2).2) :=
    (g.coordinates_contDiff k).continuous.snd.comp continuous_snd
  have htime : ∀ᶠ y in 𝓝 x, (g.coordinates k y.2).2 ∈ Ioo a b :=
    ht.continuousAt (isOpen_Ioo.mem_nhds heta)
  filter_upwards [hall, htime] with y hy hty
  exact complexCopyPressure_zero_of_path t f g hab k frequency y.1 y.2 hy ⟨hty.1.le, hty.2.le⟩

end NativeGeometry

section CoefficientSupport

open HarmonicSourceSupport HarmonicResidual HarmonicMeanInteraction
open HarmonicFields ErrorHarmonics

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A mode block keeps the support when its velocity, pressure and source coefficients vanish on `U
\\ K`; only the values at the zero-angle section are used. -/
private theorem modeBlock_inputSupport {U : Set D} {K : ℕ → Set D}
    (j : ℤ) (frequency : ℕ → ℝ) (phase : ℕ → D → ℝ) (angularFrequency : ℕ → ℤ)
    {v g : ℕ → D → ComplexVector} {p : ℕ → D → ℂ}
    (hv : ∀ n x, x ∈ U → x ∉ K n → v n x = 0)
    (hp : ∀ n x, x ∈ U → x ∉ K n → p n x = 0)
    (hg : ∀ n x, x ∈ U → x ∉ K n → g n x = 0) :
    InputSupportOn U K (ParticularWaveAssembly.modeBlock j frequency phase angularFrequency v p)
      (ParticularWaveAssembly.modeBlock j frequency phase angularFrequency g
        (fun _ _ ↦ 0)).velocity
      0 := by
  have hpair {K : Set D} {f : D → ℂ} (hf : ∀ x, x ∈ U → x ∉ K → f x = 0) :
      NonzeroSupportedOn U K (realCoefficients (conjugatePair j f)) := by
    apply NonzeroSupportedOn.realProjection
    intro m _ x hx hn
    simp [ParticularWaveAssembly.pair_apply, hf x hx hn]
  refine ⟨fun n i ↦ hpair fun x hx hn ↦ ?_, fun n ↦ hpair (hp n),
    fun n i ↦ hpair fun x hx hn ↦ ?_, ?_⟩
  · simp only [hv n x hx hn, Pi.zero_apply]
  · simp only [hg n x hx hn, Pi.zero_apply]
  · intro n i m _ x _ _
    simp [realCoefficients_apply]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Two successive additions of blocks with the same support and no alias error keep the support,
so no axisymmetric aliases are added to a label. -/
theorem inputSupport_two_updates {U : Set D} {K : ℕ → Set D}
    {a b c : CorrectionState.HarmonicBlock D} {G H J A : BlockCoefficients D}
    (ha : InputSupportOn U K a G A) (hb : InputSupportOn U K b H 0)
    (hc : InputSupportOn U K c J 0) :
    InputSupportOn U K (HarmonicWaveInteraction.addBlock (HarmonicWaveInteraction.addBlock a b) c)
      (G + H + J) A := by
  have hadd {a b : CorrectionState.HarmonicBlock D} {G H : BlockCoefficients D}
      (ha : InputSupportOn U K a G A) (hb : InputSupportOn U K b H 0) :
      InputSupportOn U K (HarmonicWaveInteraction.addBlock a b) (G + H) A := by
    refine ⟨fun n i ↦ ?_, fun n ↦ ?_, fun n i ↦ ?_, ha.aliasError⟩
    · change NonzeroSupportedOn U (K n) (realCoefficients (a.velocity n i + b.velocity n i))
      rw [realCoefficients_add]
      exact (ha.velocity n i).add (hb.velocity n i)
    · change NonzeroSupportedOn U (K n) (realCoefficients (a.pressure n + b.pressure n))
      rw [realCoefficients_add]
      exact (ha.pressure n).add (hb.pressure n)
    · change NonzeroSupportedOn U (K n) (realCoefficients (G n i + H n i))
      rw [realCoefficients_add]
      exact (ha.gaussian n i).add (hb.gaussian n i)
  exact hadd (hadd ha hb) hc

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The assembled block over the modes `|j| ≤ N` keeps the support. -/
theorem assembledBlock_inputSupport {U : Set D} {K : ℕ → Set D}
    (N : ℕ) (frequency : ℕ → ℝ) (phase : ℕ → D → ℝ) (angularFrequency : ℕ → ℤ)
    {v g : ℤ → ℕ → D → ComplexVector} {p : ℤ → ℕ → D → ℂ}
    (hv : ∀ j ∈ ParticularWaveAssembly.modes N, ∀ n x, x ∈ U → x ∉ K n → v j n x = 0)
    (hp : ∀ j ∈ ParticularWaveAssembly.modes N, ∀ n x, x ∈ U → x ∉ K n → p j n x = 0)
    (hg : ∀ j ∈ ParticularWaveAssembly.modes N, ∀ n x, x ∈ U → x ∉ K n → g j n x = 0) :
    InputSupportOn U K
      (ParticularWaveAssembly.assembledBlock N frequency phase angularFrequency v p)
      (ParticularWaveAssembly.assembledBlock N frequency phase angularFrequency g
        (fun _ _ _ ↦ 0)).velocity
      0 := by
  classical
  have hsum {L : Finset ℤ} {K : Set D} (f : ℤ → HarmonicFields.Coefficients D)
      (hf : ∀ l ∈ L, NonzeroSupportedOn U K (realCoefficients (f l))) :
      NonzeroSupportedOn U K (realCoefficients (∑ l ∈ L, f l)) := by
    induction L using Finset.induction_on with
    | empty =>
        intro j _ x _ _
        simp [realCoefficients_apply]
    | @insert l L hl ih =>
        rw [Finset.sum_insert hl, realCoefficients_add]
        exact (hf l (Finset.mem_insert_self _ _)).add
          (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))
  have hs j (hj : j ∈ ParticularWaveAssembly.modes N) :=
    modeBlock_inputSupport j frequency phase angularFrequency (hv j hj) (hp j hj) (hg j hj)
  refine ⟨fun n i ↦ hsum _ fun l hl ↦ (hs l hl).velocity n i,
    fun n ↦ hsum _ fun l hl ↦ (hs l hl).pressure n,
    fun n i ↦ hsum _ fun l hl ↦ (hs l hl).gaussian n i, ?_⟩
  · intro n i m _ x _ _
    simp [realCoefficients_apply]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The block of a coefficient family keeps the support of its zero-angle values. -/
theorem blockOfCoefficients_inputSupport {U : Set D} {K : ℕ → Set D}
    (a : WaveCoefficients (D × ℝ)) (angularFrequency : ℕ → ℤ)
    {g : ℕ → D × ℝ → ComplexVector}
    (hv : ∀ n x, x ∈ U → x ∉ K n → a.amplitude n (x, 0) = 0)
    (hp : ∀ n x, x ∈ U → x ∉ K n → a.pressure n (x, 0) = 0)
    (hg : ∀ n x, x ∈ U → x ∉ K n → g n (x, 0) = 0) :
    InputSupportOn U K (SignedWaveUpdate.blockOfCoefficients a angularFrequency)
      (SignedWaveUpdate.coefficientBlock a.frequency (fun n x ↦ a.phase n (x, 0)) angularFrequency
        (fun n x ↦ g n (x, 0)) (fun _ _ ↦ 0)).velocity 0 :=
  modeBlock_inputSupport 1 a.frequency (fun n x ↦ a.phase n (x, 0)) angularFrequency hv hp hg

end CoefficientSupport

end NavierStokes.LabelSupportPreservation
