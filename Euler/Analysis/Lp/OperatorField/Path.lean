/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.OperatorField.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# The supported multiplier as a continuous linear map of its coefficient

The multiplier `supported μ S hS A` by a bounded continuous coefficient field
`A : α →ᵇ (E →L[ℝ] F)`, acting between the supported `L²` spaces over `S`, is linear in `A`.
Its operator norm is at most `‖A‖` (`supported_norm`), so the coefficient-to-operator map is a
continuous linear map.

## Main definitions

* `Euler.LpOperatorField.supportedLinear`: the multiplier as a linear map of its coefficient.
* `Euler.LpOperatorField.supportedMap`: the multiplier as a continuous linear map of its
  coefficient.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpOperatorField

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LpSupportedSubspace
open scoped BoundedContinuousFunction

variable {α E F : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] (μ : Measure α) (S : Set α) (hS : MeasurableSet S)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (supportedSpace (V := E) μ S hS) := inferInstance
private local instance : NormedSpace ℝ (supportedSpace (V := E) μ S hS) := inferInstance
private local instance : NormedAddCommGroup (supportedSpace (V := F) μ S hS) := inferInstance
private local instance : NormedSpace ℝ (supportedSpace (V := F) μ S hS) := inferInstance
private local instance : NormedAddCommGroup
    (supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS) := inferInstance
private local instance : NormedSpace ℝ
    (supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS) := inferInstance

/-- Linearity in the rectangular coefficient field. -/
theorem supported_add (A B : α →ᵇ E →L[ℝ] F) :
    supported μ S hS (A + B) = supported μ S hS A + supported μ S hS B := by rfl

/-- The supported multiplier is homogeneous in the coefficient. -/
theorem supported_smul (r : ℝ) (A : α →ᵇ E →L[ℝ] F) :
    supported μ S hS (r • A) = r • supported μ S hS A := by rfl

/-- The linear dependence of the supported multiplier on its coefficient. -/
@[expose] def supportedLinear : (α →ᵇ E →L[ℝ] F) →ₗ[ℝ]
    (supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS) where
  toFun := supported μ S hS
  map_add' := supported_add μ S hS
  map_smul' := supported_smul μ S hS

/-- The real coefficient-to-L²-operator map on the supported spaces. -/
@[expose] def supportedMap : (α →ᵇ E →L[ℝ] F) →L[ℝ]
    (supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS) where
  toLinearMap := supportedLinear μ S hS
  cont := by
    exact AddMonoidHomClass.continuous_of_bound (supportedLinear μ S hS) 1 (fun A ↦ by
      change ‖supported μ S hS A‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using
        supported_norm μ S hS A ‖A‖ (norm_nonneg _) (fun x _ ↦ A.norm_coe_le_norm x))

/-- The supported map sends `A` to the supported multiplier of `A`. -/
@[simp] theorem supportedMap_apply (A : α →ᵇ E →L[ℝ] F) :
    supportedMap μ S hS A = supported μ S hS A := by rfl

end Euler.LpOperatorField
