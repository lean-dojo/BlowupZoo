/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Periodic.SourceSupport
import NavierStokes.Iteration.Localization.Bounds

/-!
# Gaussian cutoff errors from support-local primitive estimates

The uniform Gaussian cutoff bound of Proposition 9.1 holds for localized wave copies, as used in
parts (ii) and (iii) of the proof of Proposition 9.3. The analytic phase patch may be smaller than
the closed periodization cell, and only primitive amplitude, source and cutoff jets on that patch
enter the Gaussian estimate.

On the rest of the cell, zero germs of the inputs give a zero germ of the two-term cutoff error.
The global source complement is kept once, as in `CopyData.globalGaussian`.

## Main definitions

* `UniformComplementJets`: source jets on the uncovered set, uniform in the label.
* `indexedCutoffError`: the two-term cutoff error of each copy.

## Main results

* `localGaussian_zero_of_inactive`: the local Gaussian error has a zero germ off the patch.
* `uniform_globalGaussian_class_with_complement`: the global Gaussian errors lie in a uniform class.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.1: the pulse-cutoff tails; the proof of Proposition 9.3, Parts (ii)
  and (iii).
-/

noncomputable section

namespace NavierStokes.LocalizedGaussianBounds

open Set Function Filter WeightedClasses PeriodizedWaveBounds
open HarmonicCalculus LinearWaveBounds GaussianTailFlat
open scoped Topology ContDiff BigOperators

section CopyBounds

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable (a : CopyData D I)

/-- The local Gaussian error has a zero germ where the cutoff and the source do. -/
theorem localGaussian_zero_of_cutoff_source (d : GraphDirections D)
    {n : ℕ} {i : I} {x : D}
    (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0)
    (hf : a.source n =ᶠ[𝓝 x] fun _ ↦ 0) :
    a.localGaussian d n i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [a.localTail_zero_germ d hψ, hf] with y hy hfy
  rw [a.localGaussian_eq, hy, hfy, smul_zero, add_zero]

/-- The local Gaussian error vanishes near points where the cutoff or amplitude and the source have
zero germs. -/
theorem localGaussian_zero_of_inactive (d : GraphDirections D)
    {n : ℕ} {i : I} {x : D}
    (h : ((a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) ∧ (a.source n =ᶠ[𝓝 x] fun _ ↦ 0)) ∨
      ((a.amplitude n i =ᶠ[𝓝 x] fun _ ↦ 0) ∧ (a.source n =ᶠ[𝓝 x] fun _ ↦ 0))) :
    a.localGaussian d n i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  rcases h with ⟨hψ, hf⟩ | ⟨hu, hf⟩
  · exact localGaussian_zero_of_cutoff_source a d hψ hf
  · exact a.localGaussian_zero_of_fields d hu hf

end CopyBounds

/-! ## Gaussian absorption with an arbitrary extra index -/

section UniformGluing

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {E L I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Source jets on the uncovered set, with constants chosen
before the spatial label as well as the band and point. -/
structure UniformComplementJets (s : StripData D) (w : L → ℕ → D → ℝ) (α : ℝ)
    (K : L → ℕ → I → Set D) (f : L → ℕ → D → E) : Prop where
  /-- Every family member is smooth at strip points outside all localization sets. -/
  smooth : ∀ l n x, x ∈ s.domain → (∀ i, x ∉ K l n i) → ContDiffAt ℝ ∞ (f l n) x
  /-- Finite derivative jets outside all localization sets obey a common weighted majorant. -/
  bounds : ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∃ p : ℕ,
    ∀ l n x, x ∈ s.domain → (∀ i, x ∉ K l n i) → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (f l n) x‖ ≤ majorant s (w l) α A p n x

namespace UniformComplementJets

/-- Zero germs off the cells give uniform complement jets. -/
theorem of_zero_germs (s : StripData D) (w : L → ℕ → D → ℝ) (α : ℝ)
    (K : L → ℕ → I → Set D) (f : L → ℕ → D → E)
    (hg : ∀ l n x, x ∈ s.domain → (∀ i, x ∉ K l n i) → f l n =ᶠ[𝓝 x] fun _ ↦ 0) :
    UniformComplementJets s w α K f := by
  refine ⟨fun l n x hx hn ↦ contDiffAt_const.congr_of_eventuallyEq (hg l n x hx hn),
    fun m ↦ ⟨0, le_rfl, 0, fun l n x hx hn j _ ↦ ?_⟩⟩
  rw [((hg l n x hx hn).iteratedFDeriv ℝ j).self_of_nhds]
  simp [majorant]

end UniformComplementJets

/-- Uniform local bounds on the cells and complement germs give a uniform class for the sum. -/
private theorem uniformClass_of_local_and_complement_germs
    {s : StripData D} {w : L → ℕ → D → ℝ} {α : ℝ}
    {K : L → ℕ → I → Set D} {f : L → ℕ → I → D → E} {f₀ F : L → ℕ → D → E}
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x)
    (hlocal : UniformLocalJets s w α K f) (houtside : UniformComplementJets s w α K f₀)
    (hactive : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → F l n =ᶠ[𝓝 x] f l n i)
    (hinactive : ∀ l n x, x ∈ s.domain → (∀ i, x ∉ K l n i) → F l n =ᶠ[𝓝 x] f₀ l n) :
    LabelSumBounds.UniformClass s w α F := by
  classical
  refine ⟨hw, ?_, ?_⟩
  · intro l n
    apply s.isOpen_domain.contDiffOn_iff.mpr
    intro x hx
    by_cases h : ∃ i, x ∈ K l n i
    · obtain ⟨i, hi⟩ := h
      exact (hlocal.smooth l n i x hx hi).congr_of_eventuallyEq (hactive l n i x hx hi)
    · exact (houtside.smooth l n x hx (not_exists.mp h)).congr_of_eventuallyEq
        (hinactive l n x hx (not_exists.mp h))
  · intro m
    obtain ⟨A, hA, p, hb⟩ := hlocal.bounds m
    obtain ⟨B, hB, q, hb₀⟩ := houtside.bounds m
    refine ⟨A + B, add_nonneg hA hB, max p q, ?_⟩
    intro l n x hx j hj
    by_cases h : ∃ i, x ∈ K l n i
    · obtain ⟨i, hi⟩ := h
      rw [((hactive l n i x hx hi).iteratedFDeriv ℝ j).self_of_nhds]
      exact (hb l n i x hx hi j hj).trans
        ((majorant_mono_degree s (w l) α hA (le_max_left _ _) n x (hw l n x hx)).trans
          (majorant_mono_constant s (w l) α (le_add_of_nonneg_right hB) _ n x (hw l n x hx)))
    · rw [((hinactive l n x hx (not_exists.mp h)).iteratedFDeriv ℝ j).self_of_nhds]
      exact (hb₀ l n x hx (not_exists.mp h) j hj).trans
        ((majorant_mono_degree s (w l) α hB (le_max_right _ _) n x (hw l n x hx)).trans
          (majorant_mono_constant s (w l) α (le_add_of_nonneg_left hA) _ n x (hw l n x hx)))

end UniformGluing

/-! ## Primitive cutoff errors, uniformly over spatial labels -/

section UniformCopyBounds

open LocalizedWaveBounds

variable {D I L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The two-term cutoff error: the fast derivative of the cutoff times the wave, plus the uncut
remainder of the source. -/
noncomputable def indexedCutoffError (d : GraphDirections D)
    (ψ : ℕ → I → D → ℝ) (u f : ℕ → I → D → ComplexVector)
    (n : ℕ) (i : I) (x : D) : ComplexVector :=
  d.fastDerivative (fun n ↦ ψ n i) n x • u n i x + (1 - ψ n i x) • f n i x

/-- The indexed cutoff error lies in the local wave class. -/
theorem indexedCutoffError_wave_class {s : StripData D} (d : GraphDirections D)
    {K : ℕ → I → Set D} {w : ℕ → I → D → ℝ} {α : ℝ}
    {ψ : ℕ → I → D → ℝ} {u f : ℕ → I → D → ComplexVector}
    (hψ : LocalUnweighted s K 0 ψ) (hfast : BandBound s 0 d.fastScale)
    (hu : LocalClass s K w α u) (hf : LocalClass s K w α f) :
    LocalClass s K w α (indexedCutoffError d ψ u f) := by
  have hD : LocalUnweighted s K 0 (fun n i ↦ d.fastDerivative (fun n ↦ ψ n i) n) := by
    have hh : LocalUnweighted s K 0
        (fun n i x ↦ d.fastScale n * fderiv ℝ (ψ n i) x d.fast) := by
      simpa using
      (LocalClass.band_const (K := K) hfast).smul (hψ.directional d.fast)
    convert! hh using 1
    funext n i x
    simp [GraphDirections.fastDerivative, GraphDirections.fastField, HarmonicCalculus.along]
  have hminus : LocalUnweighted s K 0 (fun n i x ↦ 1 - ψ n i x) :=
    (local_const (s := s) (K := K) (1 : ℝ)).sub hψ
  have he := (unweighted_smul hD hu).add (unweighted_smul hminus hf)
  rw [zero_add] at he
  exact he

/-- The global Gaussian errors lie in a uniform class once the source complement is kept. -/
theorem uniform_globalGaussian_class_with_complement
    (a : L → CopyData D I) (K : L → Cells D I)
    (hs : ∀ l n i, support ((a l).cutoff n i) ⊆ (K l).carrier n i)
    {s : StripData D} (d : GraphDirections D) {w : L → ℕ → D → ℝ} {α : ℝ}
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x)
    (hg : UniformLocalJets s w α (fun l ↦ (K l).carrier) (fun l ↦ (a l).localGaussian d))
    (hf : UniformComplementJets s w α (fun l ↦ (K l).carrier) (fun l ↦ (a l).source)) :
    LabelSumBounds.UniformClass s w α (fun l ↦ (a l).globalGaussian d) :=
  uniformClass_of_local_and_complement_germs hw hg hf
    (fun l n _ _ _ hx ↦ (a l).globalGaussian_germ (K l) (hs l) d n hx)
    (fun l _ _ _ hx ↦ (a l).globalGaussian_uncovered_germ (K l) (hs l) d hx)

end UniformCopyBounds

end NavierStokes.LocalizedGaussianBounds
