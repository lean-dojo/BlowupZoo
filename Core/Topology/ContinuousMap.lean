/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import PDE.Analysis.Normed.ContinuousMap.Bounded.Bilinear
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Bounded operations on continuous functions

Pointwise application preserves the bilinear operator bound in the supremum norm.
This covers matrix action, scalar multiplication, and evaluation of parameter derivatives.
We transfer LeanPDE's version for bounded continuous functions,
`ContinuousLinearMap.compLeftContinuousBounded₂` from
`PDE.Analysis.Normed.ContinuousMap.Bounded.Bilinear`, to `C(X, E)` on a compact space `X`.
-/

public section

noncomputable section

open BoundedContinuousFunction

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A bounded bilinear map acts pointwise on continuous functions on a compact space,
using their isometric identification with bounded continuous functions. -/
@[expose] def compLeftContinuous₂ (L : E →L[𝕜] F →L[𝕜] G)
    (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    C(X, E) →L[𝕜] C(X, F) →L[𝕜] C(X, G) :=
  let eE := ContinuousMap.linearIsometryBoundedOfCompact X E 𝕜
  let eF := ContinuousMap.linearIsometryBoundedOfCompact X F 𝕜
  let eG := ContinuousMap.linearIsometryBoundedOfCompact X G 𝕜
  (eF.symm.toContinuousLinearEquiv.arrowCongr
    eG.symm.toContinuousLinearEquiv).toContinuousLinearMap.comp
      ((L.compLeftContinuousBounded₂ X).comp
        (eE : C(X, E) →L[𝕜] (X →ᵇ E)))

/-- Pointwise lifting does not increase the bilinear operator norm. -/
theorem norm_compLeftContinuous₂_le (L : E →L[𝕜] F →L[𝕜] G)
    (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    ‖L.compLeftContinuous₂ X‖ ≤ ‖L‖ := by
  apply opNorm_le_bound₂ _ (norm_nonneg L)
  intro f g
  -- The compact and bounded function spaces have definitionally equal supremum norms.
  exact (L.compLeftContinuousBounded₂ X).le_of_opNorm₂_le_of_le
    (L.norm_compLeftContinuousBounded₂_le X)
    (le_refl ‖ContinuousMap.linearIsometryBoundedOfCompact X E 𝕜 f‖)
    (le_refl ‖ContinuousMap.linearIsometryBoundedOfCompact X F 𝕜 g‖)

/-- `L.compLeftContinuous₂ X f g` is the function `x ↦ L (f x) (g x)`. -/
@[simp] theorem compLeftContinuous₂_apply (L : E →L[𝕜] F →L[𝕜] G)
    (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (f : C(X, E)) (g : C(X, F)) (x : X) :
    L.compLeftContinuous₂ X f g x = L (f x) (g x) := by rfl

/-- Postcomposition on continuous functions preserves the operator norm bound. -/
theorem norm_compLeftContinuous_le (L : E →L[𝕜] F)
    (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    ‖L.compLeftContinuous 𝕜 X‖ ≤ ‖L‖ := by
  apply opNorm_le_bound _ (norm_nonneg L)
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
  intro x
  exact L.le_opNorm_of_le (f.norm_coe_le_norm x)

-- Without these shortcuts, instance search for the norm on `C(X, E →L[𝕜] F)` times out.
private local instance : NormedAddCommGroup (E →L[𝕜] F) := inferInstance
private local instance : NormedSpace 𝕜 (E →L[𝕜] F) := inferInstance

variable (𝕜) in
/-- Pointwise application of a continuous operator family to a continuous function. -/
@[expose] def applyContinuous (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    C(X, E →L[𝕜] F) →L[𝕜] C(X, E) →L[𝕜] C(X, F) :=
  (ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).compLeftContinuous₂ X

/-- `applyContinuous 𝕜 X A f` is the function `x ↦ A x (f x)`. -/
@[simp] theorem applyContinuous_apply (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (A : C(X, E →L[𝕜] F)) (f : C(X, E)) (x : X) :
    applyContinuous 𝕜 X A f x = A x (f x) := by rfl

/-- Pointwise operator application has bilinear norm at most one. -/
theorem norm_applyContinuous_le (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    letI : NormedAddCommGroup (E →L[𝕜] F) := inferInstance
    letI : NormedSpace 𝕜 (E →L[𝕜] F) := inferInstance
    ‖applyContinuous 𝕜 X (E := E) (F := F)‖ ≤ 1 :=
  (norm_compLeftContinuous₂_le _ X).trans norm_id_le

/-- Applying a continuous operator family `A` is an operator of norm at most `‖A‖`. -/
theorem norm_applyContinuous_apply_le (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (A : C(X, E →L[𝕜] F)) : ‖applyContinuous 𝕜 X A‖ ≤ ‖A‖ := by
  simpa only [one_mul] using
    (applyContinuous 𝕜 X (E := E) (F := F)).le_of_opNorm_le
      (norm_applyContinuous_le (𝕜 := 𝕜) (E := E) (F := F) X) A

end ContinuousLinearMap
