/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.PointwiseMultiplier
public import Euler.Analysis.Lp.Supported.Subspace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Rectangular coefficient fields acting on spatial L²

Bounded continuous fields of operators E→F act on Bochner L²
classes, with their pointwise representatives. The action restricts
to the closed supported spaces, where its norm needs a bound only on the
support region. This supplies the physical frame and projected forcing maps.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpOperatorField

open Set MeasureTheory ContinuousLinearMap Euler.LpSupportedSubspace
open scoped BoundedContinuousFunction

variable {α E F : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] (μ : Measure α)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ (E →L[ℝ] F)) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ (E →L[ℝ] F)) := inferInstance
private local instance : NormedAddCommGroup (Lp E 2 μ) := inferInstance
private local instance : NormedSpace ℝ (Lp E 2 μ) := inferInstance
private local instance : NormedAddCommGroup (Lp F 2 μ) := inferInstance
private local instance : NormedSpace ℝ (Lp F 2 μ) := inferInstance
private local instance : NormedAddCommGroup (Lp E 2 μ →L[ℝ] Lp F 2 μ) := inferInstance
private local instance : NormedSpace ℝ (Lp E 2 μ →L[ℝ] Lp F 2 μ) := inferInstance

/-- A continuous coefficient field is a measurable multiplier with bound `‖A‖`.
The same Lᵖ construction therefore gives its action on full spatial L². -/
@[expose] def full (A : α →ᵇ (E →L[ℝ] F)) : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  Euler.LpPointwiseMultiplier.operator μ A A.continuous.aestronglyMeasurable
    ‖A‖ A.norm_coe_le_norm

/-- The multiplier acts pointwise almost everywhere. -/
theorem full_ae (A : α →ᵇ (E →L[ℝ] F)) (u : Lp E 2 μ) :
    full μ A u =ᵐ[μ] fun x ↦ A x (u x) :=
  Euler.LpPointwiseMultiplier.operator_ae μ A A.continuous.aestronglyMeasurable
    ‖A‖ A.norm_coe_le_norm u

/-- The multiplier has norm at most the sup norm of the coefficient. -/
theorem full_norm (A : α →ᵇ (E →L[ℝ] F)) : ‖full μ A‖ ≤ ‖A‖ :=
  opNorm_le_bound _ (norm_nonneg A)
    (Euler.LpPointwiseMultiplier.applyLp_norm_le μ A A.continuous.aestronglyMeasurable
      ‖A‖ A.norm_coe_le_norm)

/-- The multiplier is additive in the coefficient. -/
theorem full_add (A B : α →ᵇ (E →L[ℝ] F)) : full μ (A + B) = full μ A + full μ B := by rfl

/-- The multiplier is homogeneous in the coefficient. -/
theorem full_smul (r : ℝ) (A : α →ᵇ (E →L[ℝ] F)) : full μ (r • A) = r • full μ A := by rfl

/-- Rectangular multiplier formation is itself a linear contraction. -/
@[expose] def fullMap : (α →ᵇ (E →L[ℝ] F)) →L[ℝ] (Lp E 2 μ →L[ℝ] Lp F 2 μ) where
  toLinearMap := { toFun := full μ, map_add' := full_add μ, map_smul' := full_smul μ }
  cont := AddMonoidHomClass.continuous_of_bound
    ({ toFun := full μ, map_add' := full_add μ, map_smul' := full_smul μ } :
      (α →ᵇ (E →L[ℝ] F)) →ₗ[ℝ] (Lp E 2 μ →L[ℝ] Lp F 2 μ)) 1
    (fun A ↦ by
      change ‖full μ A‖ ≤ (1 : ℝ) * ‖A‖
      simpa only [one_mul] using full_norm μ A)

end Euler.LpOperatorField

namespace Euler.LpOperatorField

open Set MeasureTheory ContinuousLinearMap Euler.LpSupportedSubspace
open scoped BoundedContinuousFunction

variable {α E F : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] (μ : Measure α)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (S : Set α) (hS : MeasurableSet S)

/-- The multiplier preserves the supported subspace. -/
theorem full_mem (A : α →ᵇ (E →L[ℝ] F)) (u : supportedSpace (V := E) μ S hS) :
    full μ A (u : Lp E 2 μ) ∈ supportedSpace μ S hS := by
  apply (mem_supportedSpace_ae μ S hS _).2
  filter_upwards [full_ae μ A (u : Lp E 2 μ),
    (mem_supportedSpace_ae μ S hS (u : Lp E 2 μ)).1 u.property] with x ha hu hx
  rw [ha, hu hx, map_zero]

/-- The rectangular multiplier between the supported Hilbert spaces. -/
@[expose] def supported (A : α →ᵇ (E →L[ℝ] F)) :
    supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS :=
  ((full μ A).comp (supportedSpace μ S hS).subtypeL).codRestrict
    (supportedSpace μ S hS) (full_mem μ S hS A)

/-- Only values on the supporting region enter the operator norm. -/
theorem supported_norm (A : α →ᵇ (E →L[ℝ] F)) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ x ∈ S, ‖A x‖ ≤ C) : ‖supported μ S hS A‖ ≤ C := by
  apply opNorm_le_bound _ hC
  intro u
  change ‖full μ A (u : Lp E 2 μ)‖ ≤ C * ‖(u : Lp E 2 μ)‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [full_ae μ A (u : Lp E 2 μ),
    (mem_supportedSpace_ae μ S hS (u : Lp E 2 μ)).1 u.property] with x ha hu
  rw [ha]
  by_cases hx : x ∈ S
  · exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA x hx) (norm_nonneg _))
  · simp only [hu hx, map_zero, norm_zero, mul_zero, le_refl]

end Euler.LpOperatorField
