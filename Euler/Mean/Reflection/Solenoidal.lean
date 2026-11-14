/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Measure.Haar.Unique

public import Euler.Mean.Translation.Solenoidal

/-!
# Spatial reflection on L²

Reflection `u ↦ u(-·)` is a linear isometry of vector L² on ℝ³. It preserves the closed gradient
and solenoidal spaces, and so commutes with the Helmholtz projection. The scalar test is reflected
with a minus sign, `φ ↦ -φ(-·)`, so that its gradient is the reflected vector field.

## Main definitions

* `reflection`: spatial reflection as a linear isometry of L².

## Main results

* `reflection_gradient_mem`: reflection preserves the gradient space.
* `reflection_solenoidal_mem`: reflection preserves the solenoidal space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 8 and 9.
-/

public section

noncomputable section

namespace EulerMeanSolenoidal

open MeasureTheory InnerProductSpace
open scoped ContDiff Gradient

/-- `x ↦ -x` preserves Lebesgue measure. -/
theorem measurePreserving_reflection :
    MeasurePreserving (fun x : ℝ^3 ↦ -x) (volume : Measure ℝ^3) volume :=
  Measure.measurePreserving_neg volume

/-- Spatial reflection `u ↦ u(-·)` as a linear isometry of L². -/
@[expose] def reflection : L2 →ₗᵢ[ℝ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ^3 ↦ -x) measurePreserving_reflection

/-- Reflection acts almost everywhere by `u(-x)`. -/
theorem reflection_ae (u : L2) : reflection u =ᵐ[volume] fun x ↦ u (-x) :=
  Lp.coeFn_compMeasurePreserving u measurePreserving_reflection

/-- Reflection is an involution. -/
@[simp] theorem reflection_involutive (u : L2) : reflection (reflection u) = u := by
  apply Lp.ext
  filter_upwards [reflection_ae (reflection u),
    measurePreserving_reflection.quasiMeasurePreserving.ae (reflection_ae u)] with x hx hy
  rw [hx, hy, neg_neg]

/-- The two signs in the derivative of `-f(-x)` cancel. -/
theorem fderiv_neg_reflect {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ^3 → F) (hf : Differentiable ℝ f) (x : ℝ^3) :
    fderiv ℝ (fun y ↦ -f (-y)) x = fderiv ℝ f (-x) := by
  have hd : HasFDerivAt f (fderiv ℝ f (-x)) ((-id) x) := (hf (-x)).hasFDerivAt
  have hh := (hd.comp x (hasFDerivAt_id (𝕜 := ℝ) x).neg).neg
  have he : -((fderiv ℝ f (-x)).comp (-(ContinuousLinearMap.id ℝ ℝ^3))) =
      fderiv ℝ f (-x) := by norm_num
  rw [he] at hh
  exact hh.fderiv

/-- `∇(-φ(-·))(x) = ∇φ(-x)`. -/
private theorem gradient_neg_reflect (φ : ℝ^3 → ℝ) (hφ : Differentiable ℝ φ) (x : ℝ^3) :
    ∇ (fun y ↦ -φ (-y)) x = ∇ φ (-x) := by
  simp only [gradient, fderiv_neg_reflect φ hφ]

/-- Reflection maps test gradients to test gradients. -/
private theorem reflected_generator {g : L2} (hg : g ∈ gradientGenerators) :
    reflection g ∈ gradientGenerators := by
  obtain ⟨φ, hc, hs, hg⟩ := hg
  refine ⟨fun x ↦ -φ (-x), (hc.comp_homeomorph (Homeomorph.neg ℝ^3)).neg,
    (hs.comp contDiff_id.neg).neg, ?_⟩
  filter_upwards [reflection_ae g,
    measurePreserving_reflection.quasiMeasurePreserving.ae hg] with x hx hy
  rw [hx, hy, gradient_neg_reflect φ (hs.differentiable (by simp))]

/-- Reflection preserves the gradient space. -/
private theorem reflection_gradient_mem {g : L2} (hg : g ∈ gradientSpace) :
    reflection g ∈ gradientSpace := by
  let ρ := reflection.toContinuousLinearMap
  have hspan : Submodule.span ℝ gradientGenerators ≤ gradientSpace.comap ρ.toLinearMap := by
    apply Submodule.span_le.2
    intro f hf
    exact (Submodule.span ℝ gradientGenerators).le_topologicalClosure
      (Submodule.subset_span (reflected_generator hf))
  exact (Submodule.span ℝ gradientGenerators).topologicalClosure_minimal hspan
    (gradientSpace_closed.preimage ρ.continuous) hg

/-- Reflection preserves the solenoidal space. -/
theorem reflection_solenoidal_mem {u : L2} (hu : u ∈ solenoidalSpace) :
    reflection u ∈ solenoidalSpace := by
  intro g hg
  calc
    ⟪g, reflection u⟫_ℝ = ⟪reflection (reflection g), reflection u⟫_ℝ := by norm_num
    _ = ⟪reflection g, u⟫_ℝ := reflection.inner_map_map _ _
    _ = 0 := hu _ (reflection_gradient_mem hg)

end EulerMeanSolenoidal
