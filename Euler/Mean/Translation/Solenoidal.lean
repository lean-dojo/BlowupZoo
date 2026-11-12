/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Solenoidal.Space

/-!
# Translation invariance of the solenoidal projection

The mean inverse is differentiated in space through difference quotients. Spatial translation
acts isometrically on L²(ℝ³), maps gradients to gradients, and preserves the weak divergence
constraint. It therefore commutes with the orthogonal projection onto solenoidal fields.

## Main definitions

* `translation`: spatial translation as a linear isometry of L².

## Main results

* `solenoidalSpace_map_translation`: translation preserves the solenoidal space.
* `solenoidalProjection_translation`: translation commutes with the Helmholtz projection.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanSolenoidal

open MeasureTheory InnerProductSpace
open scoped ContDiff Gradient

/-- Spatial translation `u ↦ u(· + a)` as a linear isometry of L². -/
@[expose] def translation (a : ℝ^3) : L2 →ₗᵢ[ℝ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ^3 ↦ x + a)
    (measurePreserving_add_right (volume : Measure ℝ^3) a)

/-- `translation a u` is almost everywhere `x ↦ u (x + a)`. -/
theorem translation_ae (a : ℝ^3) (u : L2) :
    translation a u =ᵐ[volume] fun x ↦ u (x + a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)

/-- Translations compose additively. -/
theorem translation_add (a b : ℝ^3) (u : L2) :
    translation a (translation b u) = translation (a + b) u := by
  apply Lp.ext
  filter_upwards [translation_ae a (translation b u),
    (measurePreserving_add_right (volume : Measure ℝ^3) a).quasiMeasurePreserving.ae
      (translation_ae b u), translation_ae (a + b) u] with x hx hy hz
  rw [hx, hy, hz, add_assoc]

/-- Translation by zero is the identity. -/
@[simp] theorem translation_zero (u : L2) : translation 0 u = u := by
  apply Lp.ext
  filter_upwards [translation_ae 0 u] with x hx
  simpa only [add_zero] using hx

/-- The gradient of a translated function is the translated gradient. -/
theorem gradient_translated (a : ℝ^3) (φ : ℝ^3 → ℝ) (x : ℝ^3) :
    ∇ (fun y ↦ φ (y + a)) x = ∇ φ (x + a) := by
  simp only [gradient, fderiv_comp_add_right]

/-- Translation maps gradients of test functions to gradients of test functions. -/
private theorem translated_generator (a : ℝ^3) {g : L2} (hg : g ∈ gradientGenerators) :
    translation a g ∈ gradientGenerators := by
  obtain ⟨φ, hc, hs, hg⟩ := hg
  refine ⟨fun x ↦ φ (x + a), hc.comp_homeomorph (Homeomorph.addRight a),
    hs.comp (contDiff_id.add contDiff_const), ?_⟩
  filter_upwards [translation_ae a g,
    (measurePreserving_add_right (volume : Measure ℝ^3) a).quasiMeasurePreserving.ae hg]
    with x hx hy
  rw [hx, hy, gradient_translated]

/-- Translation preserves the gradient space. -/
private theorem translation_gradient_mem (a : ℝ^3) {g : L2} (hg : g ∈ gradientSpace) :
    translation a g ∈ gradientSpace := by
  let τ := (translation a).toContinuousLinearMap
  have hspan : Submodule.span ℝ gradientGenerators ≤ gradientSpace.comap τ.toLinearMap := by
    apply Submodule.span_le.2
    intro f hf
    exact (Submodule.span ℝ gradientGenerators).le_topologicalClosure
      (Submodule.subset_span (translated_generator a hf))
  exact (Submodule.span ℝ gradientGenerators).topologicalClosure_minimal hspan
    (gradientSpace_closed.preimage τ.continuous) hg

/-- Translation preserves the solenoidal space. -/
theorem translation_solenoidal_mem (a : ℝ^3) {u : L2} (hu : u ∈ solenoidalSpace) :
    translation a u ∈ solenoidalSpace := by
  intro g hg
  calc
    ⟪g, translation a u⟫_ℝ =
        ⟪translation a (translation (-a) g), translation a u⟫_ℝ := by
      rw [translation_add, add_neg_cancel, translation_zero]
    _ = ⟪translation (-a) g, u⟫_ℝ := (translation a).inner_map_map _ _
    _ = 0 := hu _ (translation_gradient_mem (-a) hg)

/-- The image of the solenoidal space under translation is the solenoidal space. -/
private theorem solenoidalSpace_map_translation (a : ℝ^3) :
    solenoidalSpace.map (translation a).toLinearMap = solenoidalSpace := by
  apply le_antisymm
  · rintro u ⟨v, hv, rfl⟩
    exact translation_solenoidal_mem a hv
  · intro u hu
    refine ⟨translation (-a) u, translation_solenoidal_mem (-a) hu, ?_⟩
    change translation a (translation (-a) u) = u
    rw [translation_add, add_neg_cancel, translation_zero]

/-- Ordinary Helmholtz projection commutes with every spatial translation. -/
theorem solenoidalProjection_translation (a : ℝ^3) (u : L2) :
    translation a (solenoidalProjection u) = solenoidalProjection (translation a u) := by
  have hmap := solenoidalSpace_map_translation a
  let : (solenoidalSpace.map (translation a).toLinearMap).HasOrthogonalProjection := by
    rw [hmap]
    infer_instance
  simpa only [solenoidalProjection, hmap] using
    (translation a).map_starProjection solenoidalSpace u

end EulerMeanSolenoidal
