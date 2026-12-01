/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.CoordinateSystems.Spherical.CompactifiedQuadrant
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Frobenius product of two linear maps of `ℝ³` in the spherical frame

## Motivation

A gradient pairing `∑_k ⟨∂_k u, ∂_k v⟩` is written with the standard basis, and the tables of a
field in spherical coordinates give the entries of its derivative in the spherical frame. Is
the sum the same in the frame?

## The idea

Yes: both are the trace of `T'ᵀ T`. By Parseval in the frame `⟨T e_k, T' e_k⟩` is a sum over the
frame vectors `f_p`; moving `T`, `T'` to the other side by the adjoint and applying Parseval in
the standard basis gives `∑_p ⟨Tᵀ f_p, T'ᵀ f_p⟩`, and the same two steps in the other order give
the sum over the frame.

## Main results

* `sum_inner_apply_single_eq_sum_inner_frame` (scope: all pairs of continuous linear maps of
  `ℝ³`, all angles): `∑_k ⟨T e_k, T' e_k⟩ = ∑_{pq} ⟨f_p, T f_q⟩ ⟨f_p, T' f_q⟩`.

## Relations

`PDE.CoordinateSystems.Spherical.CompactifiedQuadrant` has the statement for any two operators
and any orthonormal bases as the private lemmas `sum_sum_inner_mul_inner_eq_sum_inner` and
`sum_sum_inner_mul_inner_orthonormalBasis`, and its public case for two derivatives written
with `PDE.partialDeriv` (`sum_partialDeriv_mul_partialDeriv_eq_frame`). The theorem here is the
case of two maps in the form that a pairing of `fderiv` columns needs. BlowupZoo uses it for
the gradient pairing of stored odd fields
(`NavierStokes/Nonuniqueness/Exact/Candidates/OddGradientRule.lean`), where an `example` derives
level 8's identity for the squared entries of one map from it.

## What stays open

Making the private lemma of `CompactifiedQuadrant` public would replace this proof by one
application; the proof here repeats its adjoint argument for `ℝ³`.
-/

@[expose] public noncomputable section

namespace PDE.CoordinateSystems.Spherical

open Finset
open scoped RealInnerProductSpace

/-- **The Frobenius product of two linear maps of `ℝ³` in the spherical frame.** For continuous
linear maps `T`, `T'` of `ℝ³` and all angles, `∑_k ⟨T e_k, T' e_k⟩` over the standard basis is
`∑_{pq} ⟨f_p, T f_q⟩ ⟨f_p, T' f_q⟩` over the spherical frame `f`: both are the trace of
`T'ᵀ T`. -/
theorem sum_inner_apply_single_eq_sum_inner_frame (T T' : ℝ^3 →L[ℝ] ℝ^3) (θ φ : ℝ) :
    ∑ k : Fin 3, ⟪T (EuclideanSpace.single k 1), T' (EuclideanSpace.single k 1)⟫ =
      ∑ p, ∑ q, ⟪frame θ φ p, T (frame θ φ q)⟫ * ⟪frame θ φ p, T' (frame θ φ q)⟫ := by
  have he : ∀ u w : ℝ^3, ∑ k : Fin 3, ⟪u, EuclideanSpace.single k (1 : ℝ)⟫ *
      ⟪w, EuclideanSpace.single k (1 : ℝ)⟫ = ⟪u, w⟫ := fun u w ↦ by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner u w]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, real_inner_comm (EuclideanSpace.single k 1) w]
  calc ∑ k : Fin 3, ⟪T (EuclideanSpace.single k 1), T' (EuclideanSpace.single k 1)⟫
      = ∑ k : Fin 3, ∑ p, ⟪frame θ φ p, T (EuclideanSpace.single k 1)⟫ *
          ⟪frame θ φ p, T' (EuclideanSpace.single k 1)⟫ :=
        sum_congr rfl fun k _ ↦ inner_eq_sum_frame θ φ _ _
    _ = ∑ p, ∑ k : Fin 3,
          ⟪(ContinuousLinearMap.adjoint T) (frame θ φ p), EuclideanSpace.single k 1⟫ *
            ⟪(ContinuousLinearMap.adjoint T') (frame θ φ p), EuclideanSpace.single k 1⟫ := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun k _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    _ = ∑ p, ⟪(ContinuousLinearMap.adjoint T) (frame θ φ p),
          (ContinuousLinearMap.adjoint T') (frame θ φ p)⟫ :=
        sum_congr rfl fun p _ ↦ he _ _
    _ = ∑ p, ∑ q, ⟪frame θ φ q, (ContinuousLinearMap.adjoint T) (frame θ φ p)⟫ *
          ⟪frame θ φ q, (ContinuousLinearMap.adjoint T') (frame θ φ p)⟫ :=
        sum_congr rfl fun p _ ↦ inner_eq_sum_frame θ φ _ _
    _ = ∑ p, ∑ q, ⟪frame θ φ p, T (frame θ φ q)⟫ * ⟪frame θ φ p, T' (frame θ φ q)⟫ := by
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm (frame θ φ p) (T (frame θ φ q)),
          real_inner_comm (frame θ φ p) (T' (frame θ φ q))]

end PDE.CoordinateSystems.Spherical
