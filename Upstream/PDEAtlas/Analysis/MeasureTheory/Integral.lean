/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The integral of a sum of four functions

## Motivation

A product `(a + b) (c + d) e` is a sum of four terms. When is it integrable, and when is its
integral the sum of the four integrals? The estimates of a product of two fields that are each
a sum of two parts need this several times.

## The idea

Three applications of the additivity of the integral, stated once, for a function that is given
at every point as a sum of four integrable functions.

## Main results

* `PDE.Analysis.integrable_and_integral_eq_add_four` (scope: all measure spaces, all real
  functions): such a function is integrable and its integral is the sum of the four integrals.

## Relations

Uses `MeasureTheory.integral_add`. `PDE.Analysis.integral_add_three` of PDEAtlas is the case of
three complex functions on a set of the plane.

## What stays open

Functions with values in a normed space.
-/

@[expose] public section

open MeasureTheory

namespace PDE.Analysis

/-- A function that is at every point the sum of four integrable functions is integrable, and
its integral is the sum of the four integrals. -/
theorem integrable_and_integral_eq_add_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (hf : ∀ x, f x = f₁ x + f₂ x + f₃ x + f₄ x) :
    Integrable f μ ∧ ∫ x, f x ∂μ =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + ∫ x, f₄ x ∂μ := by
  have h₁₂ : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  have h₁₂₃ : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) μ := h₁₂.add h₃
  have h₁₂₃₄ : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) μ := h₁₂₃.add h₄
  refine ⟨h₁₂₃₄.congr (.of_forall fun x ↦ (hf x).symm), ?_⟩
  rw [integral_congr_ae (.of_forall hf), integral_add h₁₂₃ h₄, integral_add h₁₂ h₃,
    integral_add h₁ h₂]

end PDE.Analysis
