/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Bounded.Field.Calculus
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Multilinear operations on bounded fields

A continuous multilinear map `L` acts pointwise on tuples of bounded continuous fields and gives a
continuous multilinear map between the bounded-field spaces, with norm at most `‖L‖`. The Faà di
Bruno terms in the composition estimates of §3.1 are operations of this form.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

open scoped BigOperators BoundedContinuousFunction

namespace Euler.BoundedFieldCalculus

variable {α ι : Type*} [TopologicalSpace α] [Fintype ι]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private local instance (i : ι) : NormedAddCommGroup (α →ᵇ V i) := inferInstance
private local instance (i : ι) : NormedSpace ℝ (α →ᵇ V i) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ W) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ W) := inferInstance

/-- The pointwise value `x ↦ L (f₁ x, ..., fₙ x)` as a bounded continuous field. -/
@[expose] def multilinearValue (L : ContinuousMultilinearMap ℝ V W)
    (f : ∀ i, α →ᵇ V i) : α →ᵇ W :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ L (fun i ↦ f i x))
    (L.cont.comp (continuous_pi (fun i ↦ (f i).continuous)))
    (‖L‖ * ∏ i, ‖f i‖) (fun x ↦ (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun i _ ↦ (f i).norm_coe_le_norm x)) (norm_nonneg L)))

/-- The pointwise value field at `x` is `L (f₁ x, ..., fₙ x)`. -/
@[simp] theorem multilinearValue_apply (L : ContinuousMultilinearMap ℝ V W)
    (f : ∀ i, α →ᵇ V i) (x : α) :
    multilinearValue L f x = L (fun i ↦ f i x) := by rfl

/-- Uniform bound `‖L(f)‖ ≤ ‖L‖ ∏ ‖fᵢ‖`. -/
theorem multilinearValue_norm (L : ContinuousMultilinearMap ℝ V W)
    (f : ∀ i, α →ᵇ V i) :
    ‖multilinearValue L f‖ ≤ ‖L‖ * ∏ i, ‖f i‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))) _

/-- The pointwise action of `L` as an algebraic multilinear map on bounded fields. -/
@[expose] def multilinearAlgebra (L : ContinuousMultilinearMap ℝ V W) :
    MultilinearMap ℝ (fun i ↦ α →ᵇ V i) (α →ᵇ W) := by
  classical
  refine MultilinearMap.mk' (multilinearValue L) ?_ ?_
  · intro f i a b
    apply BoundedContinuousFunction.ext
    intro x
    change L (fun j ↦ Function.update f i (a + b) j x) =
      L (fun j ↦ Function.update f i a j x) + L (fun j ↦ Function.update f i b j x)
    have he (c : α →ᵇ V i) :
        (fun j ↦ Function.update f i c j x) =
          Function.update (fun j ↦ f j x) i (c x) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    simp only [he, BoundedContinuousFunction.add_apply]
    exact L.map_update_add _ _ _ _
  · intro f i r a
    apply BoundedContinuousFunction.ext
    intro x
    change L (fun j ↦ Function.update f i (r • a) j x) =
      r • L (fun j ↦ Function.update f i a j x)
    have he (c : α →ᵇ V i) :
        (fun j ↦ Function.update f i c j x) =
          Function.update (fun j ↦ f j x) i (c x) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    simp only [he, BoundedContinuousFunction.smul_apply]
    exact L.map_update_smul _ _ _ _

/-- The pointwise action of `L` as a continuous multilinear map on bounded fields. -/
@[expose] def multilinearMap (L : ContinuousMultilinearMap ℝ V W) :
    ContinuousMultilinearMap ℝ (fun i ↦ α →ᵇ V i) (α →ᵇ W) :=
  (multilinearAlgebra L).mkContinuous ‖L‖ (multilinearValue_norm L)

/-- The multilinear map on bounded fields acts pointwise: at `x` it is `L (f₁ x, ..., fₙ x)`. -/
@[simp] theorem multilinearMap_apply (L : ContinuousMultilinearMap ℝ V W)
    (f : ∀ i, α →ᵇ V i) (x : α) :
    multilinearMap L f x = L (fun i ↦ f i x) := by rfl

end Euler.BoundedFieldCalculus
