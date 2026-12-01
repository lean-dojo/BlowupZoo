/-
Copyright 2026 Anthropic, PBC
SPDX-License-Identifier: Apache-2.0

The coordinate determinant calculation is adapted from
`CCPoint/Lib/R04/DetLiouville.lean` in the September CCPoint archive.

Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FlowDeterminant.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.LinearFlow
public import Euler.Torus.Statement
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Ring

/-!
# Liouville's formula for a matrix flow on `ℝ³`

We prove Liouville's formula for a path `F` of linear maps of `ℝ³` with `F' = M F`: the determinant
has the derivative `tr(M) det F`. The main result is `TorusEuler.det_flow_eq_one`: if `M` has trace
zero on an interval and `F` is the identity at one time of it, then `det F = 1` on the whole
interval. `Euler.Torus.Flow.LabelFlowGeometry` applies it to the Jacobian of a label flow, which is
how the flow of a divergence-free velocity is seen to preserve volume.

## Motivation

Why does the flow of a divergence-free velocity preserve volume? In Section 4 of the paper the
flow `X` of a divergence-free parent is volume preserving, `det D_aX = 1`. The proof of
Theorem 4.2 uses this through the Piola identity `div_x (B ∘ X⁻¹) = (div_a v) ∘ X⁻¹`, which
makes the mean correction divergence-free. This module proves the fact about ordinary
differential equations behind it: Liouville's formula for a solution of `F' = M F`, and
`det F = 1` when `M` has trace zero and `F` starts at the identity.

## The idea

The determinant of a `3 × 3` matrix is a sum of six products of three entries. Differentiating
each product and inserting `F' = M F` gives `(det F)' = tr(M) det F`. If the trace vanishes, then
`det F` solves the scalar linear equation `y' = 0 · y` with `y(t₀) = 1`, and so does the constant
one. Uniqueness for linear equations on an interval gives `det F = 1`, to both sides of `t₀`.

## Main results

* **lemma** `TorusEuler.hasDerivWithinAt_det_flow`: if a path `F` of linear maps of `ℝ³` has the
  derivative `M ∘ F(t)` at the time `t` within a set `s`, then `det F` has the derivative
  `tr(M) det F(t)` at `t` within `s`.
* **lemma** `TorusEuler.det_flow_eq_one`: on an interval `J` of times, if `F' = M(t) F` within
  `J`, `tr M(t) = 0` on `J` and `F(t₀)` is the identity for one `t₀ ∈ J`, then `det F(t) = 1` for
  all `t ∈ J`.

## Relations

`det_flow_eq_one` follows from `hasDerivWithinAt_det_flow` and from the uniqueness theorem
`TorusEuler.linearODE_unique_of_mem` (`Euler.Torus.Affine.LinearFlow`).
`TorusEuler.IsLabelFlowOn.det_labelDerivative` (`Euler.Torus.Flow.LabelFlowGeometry`) applies it
to the Jacobian of the flow of a divergence-free velocity, and
`TorusEuler.trace_deriv_comp_inverse_eq_zero` (`Euler.Torus.Flow.Piola`) uses the formula for the
derivative of the determinant along a line of labels. Declarations of this module are adapted
from an earlier Lean development, which the header comment of the file names.

## What stays open

The equation `F' = M F` is a hypothesis: `TorusEuler.IsLabelFlowOn.labelDerivative_evolves`
supplies it for the Jacobian of a label flow. The formula is proved for `ℝ³` only, by expanding
the determinant in coordinates. No statement for other dimensions is made.
-/

@[expose] public section

open Set

namespace TorusEuler

private noncomputable def flowMatrix (A : Vec3 →L[ℝ] Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  LinearMap.toMatrix b b A.toLinearMap

private theorem flowMatrix_apply (A : Vec3 →L[ℝ] Vec3) (i j : Fin 3) :
    flowMatrix A i j = (A (EuclideanSpace.single j 1)) i := by
  simp [flowMatrix, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

private theorem flowMatrix_comp (A F : Vec3 →L[ℝ] Vec3) :
    flowMatrix (A.comp F) = flowMatrix A * flowMatrix F :=
  LinearMap.toMatrix_comp _ _ _ A.toLinearMap F.toLinearMap

private theorem matrix_det_hasDerivWithinAt {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun r => f r i j) ((A * f t) i j) s t) :
    HasDerivWithinAt (fun r => (f r).det) (A.trace * (f t).det) s t := by
  have h₁ := ((h 0 0).mul (h 1 1)).mul (h 2 2)
  have h₂ := ((h 0 0).mul (h 1 2)).mul (h 2 1)
  have h₃ := ((h 0 1).mul (h 1 0)).mul (h 2 2)
  have h₄ := ((h 0 1).mul (h 1 2)).mul (h 2 0)
  have h₅ := ((h 0 2).mul (h 1 0)).mul (h 2 1)
  have h₆ := ((h 0 2).mul (h 1 1)).mul (h 2 0)
  have hdet := ((((h₁.sub h₂).sub h₃).add h₄).add h₅).sub h₆
  simp only [Matrix.det_fin_three]
  refine hdet.congr_deriv ?_
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Pi.mul_apply]
  ring

/-- Liouville's determinant identity for a variational equation on `Vec3`. If a path `F` of
linear maps of `Vec3` has the derivative `M ∘ F(t)` at `t` within a set `s` of times, then
`det F` has the derivative `tr(M) * det F(t)` at `t` within `s`. The derivative within `s`
allows one-sided derivatives at the ends of a time interval. `det_flow_eq_one` and the Piola
identity (`trace_deriv_comp_inverse_eq_zero`) use it. The proof writes `F` as a `3 × 3` matrix,
differentiates the six products of the determinant, and collects the trace. -/
theorem hasDerivWithinAt_det_flow {F : ℝ → Vec3 →L[ℝ] Vec3}
    {M : Vec3 →L[ℝ] Vec3} {s : Set ℝ} {t : ℝ}
    (hF : HasDerivWithinAt F (M.comp (F t)) s t) :
    HasDerivWithinAt (fun r => LinearMap.det (F r).toLinearMap)
      (LinearMap.trace ℝ Vec3 M.toLinearMap * LinearMap.det (F t).toLinearMap) s t := by
  have hcoord (i j : Fin 3) : HasDerivWithinAt (fun r => flowMatrix (F r) i j)
      ((flowMatrix M * flowMatrix (F t)) i j) s t := by
    rw [← flowMatrix_comp]
    simp only [flowMatrix_apply]
    have hev : HasDerivWithinAt (fun r => F r (EuclideanSpace.single j 1))
        ((M.comp (F t)) (EuclideanSpace.single j 1)) s t := by
      simpa using hF.clm_apply (hasDerivWithinAt_const t s (EuclideanSpace.single j 1))
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t hev
  simpa only [flowMatrix, LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace] using
    matrix_det_hasDerivWithinAt hcoord

/-- A normalized flow with trace-free coefficient has determinant one on its interval. Let `J`
be an interval of times and `t₀ ∈ J`. If `F` has the derivative `M(t) ∘ F(t)` within `J` at every
`t ∈ J`, every `M(t)` with `t ∈ J` has trace zero, and `F(t₀)` is the identity, then
`det F(t) = 1` for all `t ∈ J`. `IsLabelFlowOn.det_labelDerivative` applies this to the Jacobian
of the flow of a divergence-free velocity. By Liouville's formula the determinant has
derivative zero, and so has the constant one, so the two agree by uniqueness for the linear
equation `y' = 0`. -/
theorem det_flow_eq_one {F M : ℝ → Vec3 →L[ℝ] Vec3} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hF : ∀ t ∈ J, HasDerivWithinAt F ((M t).comp (F t)) J t)
    (htr : ∀ t ∈ J, LinearMap.trace ℝ Vec3 (M t).toLinearMap = 0)
    (h₀ : F t₀ = ContinuousLinearMap.id ℝ Vec3) :
    ∀ t ∈ J, LinearMap.det (F t).toLinearMap = 1 := by
  refine linearODE_unique_of_mem (A := fun _ => 0) hJ ht₀ continuousOn_const
    (fun t ht => ?_) (fun t _ => by simpa using hasDerivWithinAt_const t J (1 : ℝ)) ?_
  · simpa only [htr t ht, zero_mul, zero_apply] using hasDerivWithinAt_det_flow (hF t ht)
  · rw [h₀]
    exact LinearMap.det_id

end TorusEuler
