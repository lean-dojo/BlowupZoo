/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.SelfSimilar.Modulated
import PDE.Representations.Similarity.Calculus
import PDE.Representations.Similarity.Dynamic
import Questions.NavierStokes

/-!
# The self-similar fields of this folder and the similarity ansatz of LeanPDE

## Motivation

Are the self-similar fields of this folder the similarity ansatz that LeanPDE already has?
This folder answers a part of question `zoom` (Hou's fifth question; thought experiment `zoom`
of the site): is the blowup self-similar near the singular point, and in which sense? It does
so with the definitions `field`, `zoom` and `ModulatedOn`. This file proves that these
definitions are the ansatz of LeanPDE at the singular time `1` and the centre `0`, so that the
two sets of results are about the same objects.

## The idea

LeanPDE writes fields as functions of the point and then the time, with a general singular
time `T` and centre `x₀`: its backward self-similar ansatz is
`(T - t)^(-α) • U ((T - t)^(-β) • (x - x₀))`. The library `NavierStokes` writes fields on
space-time `ℝ × E`, time first, with the singular time `1` and the centre `0`. Unfolding the
definitions gives the bridges. The derivative in time of a self-similar field is then the
lemma of LeanPDE, read in the notation of this folder.

## Main results

All statements are for all fields and profiles: the first three on real normed spaces, the
fourth on `ℝⁿ`, where the lemma of LeanPDE is stated.

* **general lemma** `NavierStokes.SelfSimilar.field_eq_backwardSelfSimilarAnsatz`: for all real `α`,
  `β`, every profile `U` and every point `(t, x)`, `field α β U (t, x)` is
  `PDE.Representations.Similarity.backwardSelfSimilarAnsatz U α β 1 0 x t`.
* **general lemma** `NavierStokes.SelfSimilar.zoom_eq_dynamicPullback`: for every field `u`,
  `zoom α β u τ y` is the dynamic pullback of `u` with the amplitude `τ^α`, the length `τ^β`
  and the physical time `1 - τ`.
* **general lemma** `NavierStokes.SelfSimilar.modulatedOn_smul_id_iff`: a modulated form whose
  rescalings are multiples `μ(t) • id` of the identity is the scaled profile ansatz
  `PDE.Representations.Similarity.scaledProfileAnsatz U lam μ 0`.
* **general lemma** `NavierStokes.SelfSimilar.hasDerivAt_field`: on `ℝⁿ`, for `t < 1` and a profile
  that is differentiable at `y = (1 - t)^(-β) • x`, the derivative in time of `field α β U` at
  `(t, x)` is `(1 - t)^(-(α + 1)) • (α • U y + β • D U (y) y)`.

## Relations

* Uses `PDE.Representations.Similarity.backwardSelfSimilarAnsatz`,
  `PDE.Representations.Similarity.scaledProfileAnsatz`,
  `PDE.Representations.Similarity.dynamicPullback`,
  `PDE.Representations.Similarity.similarityGenerator` and
  `PDE.Representations.Similarity.hasDerivAt_backward_self_similar_ansatz` of LeanPDE.
  `hasDerivAt_field` is the last lemma at `T = 1`, `x₀ = 0`.
* Used by `NavierStokes/SelfSimilar/Residual.lean` (`temporalDerivative_field`), where
  `driftDefect_eq_similarityGenerator` identifies the drift defect with the similarity
  generator of LeanPDE minus the viscous term.
* `NavierStokes/SelfSimilar/Basic.lean` and `NavierStokes/SelfSimilar/Modulated.lean` add to
  the ansatz of LeanPDE the statements that read exponents from data and the obstructions to
  a self-similar form; they are stated for `SelfSimilarOn` and `ModulatedOn` and apply to the
  ansatz through these bridges.

## What stays open

The results of this folder are stated at the singular time `1` and the centre `0`. They are not
restated for a general time and centre. The ansatz with different scales in different
directions (`ModulatedOn` with a diagonal `σ(t)`) has no counterpart in LeanPDE.
-/

noncomputable section

namespace NavierStokes.SelfSimilar

open PDE.Representations.Similarity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The field of this folder is the backward self-similar ansatz of LeanPDE.** For all real
`α`, `β`, every profile `U` and every point `(t, x)`: `field α β U (t, x)` is
`backwardSelfSimilarAnsatz U α β 1 0 x t`, the ansatz at the singular time `1` and the centre
`0`. Why it matters: the statements about `SelfSimilarOn` are statements about that ansatz.
Idea of the proof: both sides unfold to the same expression. -/
@[answers zoom : lemma]
theorem field_eq_backwardSelfSimilarAnsatz (α β : ℝ) (U : E → F) (t : ℝ) (x : E) :
    field α β U (t, x) = backwardSelfSimilarAnsatz U α β 1 0 x t := by
  simp only [field, backwardSelfSimilarAnsatz, scaledProfileAnsatz, backwardPowerScale,
    centeredDilation, sub_zero]

/-- **The zoom is a dynamic pullback.** For every field `u`, `zoom α β u τ y` is
`dynamicPullback` of LeanPDE for the field `(x, t) ↦ u (t, x)`, with the amplitude scale
`τ ↦ τ^α`, the spatial scale `τ ↦ τ^β` and the physical time `τ ↦ 1 - τ`. Why it matters: the
zoom limits of this folder are statements about a dynamic pullback of LeanPDE. Idea of the
proof: the two sides are equal by definition. -/
theorem zoom_eq_dynamicPullback (α β : ℝ) (u : ℝ × E → F) (τ : ℝ) (y : E) :
    zoom α β u τ y =
      dynamicPullback (fun x t ↦ u (t, x)) (fun τ ↦ τ ^ α) (fun τ ↦ τ ^ β) (fun τ ↦ 1 - τ) y
        τ := rfl

/-- **Modulated forms with isotropic rescalings are scaled profiles.** A field `u` has the
modulated form with amplitude `lam` and rescalings `μ(t) • id` on a set `S` if and only if it
equals the scaled profile ansatz `scaledProfileAnsatz U lam μ 0` of LeanPDE at every point of
`S`. Why it matters: `ModulatedOn` contains that ansatz, and allows rescalings that are not
multiples of the identity in addition. Idea of the proof: both sides unfold to the same
identity at each point of `S`. -/
theorem modulatedOn_smul_id_iff (u : ℝ × E → F) (lam μ : ℝ → ℝ) (U : E → F)
    (S : Set (ℝ × E)) :
    ModulatedOn u lam (fun t ↦ μ t • ContinuousLinearMap.id ℝ E) U S ↔
      ∀ z ∈ S, u z = scaledProfileAnsatz U lam μ 0 z.2 z.1 := by
  simp only [ModulatedOn, Set.EqOn, scaledProfileAnsatz, centeredDilation, sub_zero,
    FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq]

/-- **The derivative in time of a self-similar field.** Let `t < 1`, let `x` be a point of `ℝⁿ`
and let the profile `U` be differentiable at `y = (1 - t)^(-β) • x`. Then
`s ↦ field α β U (s, x)` has at `t` the derivative
`(1 - t)^(-(α + 1)) • (α • U y + β • D U (y) y)`. Why it matters: a derivative in time costs
the factor `(1 - t)^(-1)` and produces the similarity generator of the profile. Idea of the
proof: it is `hasDerivAt_backward_self_similar_ansatz` of LeanPDE at the singular time `1` and
the centre `0`, in the notation of this folder. -/
theorem hasDerivAt_field {n : ℕ} (α β : ℝ) {U : EuclideanSpace ℝ (Fin n) → F} {t : ℝ}
    (ht : t < 1) (x : EuclideanSpace ℝ (Fin n))
    (hU : DifferentiableAt ℝ U ((1 - t) ^ (-β) • x)) :
    HasDerivAt (fun s : ℝ ↦ field α β U (s, x))
      ((1 - t) ^ (-(α + 1)) • (α • U ((1 - t) ^ (-β) • x) +
        β • fderiv ℝ U ((1 - t) ^ (-β) • x) ((1 - t) ^ (-β) • x))) t := by
  have h := hasDerivAt_backward_self_similar_ansatz U α β 1 0 x t
    (by simpa only [backwardPowerScale, centeredDilation, sub_zero] using hU) ht
  simp only [backwardPowerScale, centeredDilation, sub_zero, similarityGenerator] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  exact field_eq_backwardSelfSimilarAnsatz α β U s x

end NavierStokes.SelfSimilar
