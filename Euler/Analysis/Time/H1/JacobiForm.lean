/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Euler.Analysis.Time.H1.OperatorProduct
public import Euler.Analysis.Time.Weak.Derivative

/-!
# The kinetic-minus-potential form in a Jacobi frame

Let `A` be an operator path on `[0, T]` with `A' = A₁` and `A₁' = A₂`, and let `ξ`, `ζ` be the
terminal primitives of `u`, `v` in time `L²`, so `ξ(T) = ζ(T) = 0`. One integration by parts gives

`⟪(A ξ)', (A ζ)'⟫ + ⟪A₂ ξ, A ζ⟫ = ⟪A u, (A ζ)'⟫ - ⟪A₁ u, A ζ⟫ - ⟪A₁(0) ξ(0), A(0) ζ(0)⟫`.

If `A` solves the Jacobi equation `A₂ = -H A`, the left side is the form
`∫ (η_t · ζ_t - H η · ζ) dt` of (3.21) and (3.27) at `η = A ξ`, and the right side contains `A`
and `A₁` only. So `H` is not a coefficient of the two variational problems of §3.3 and §3.4: it
enters them only through the Jacobi equation and the upper bound that makes the form coercive.
The identity needs no symmetry of `H`. Pointwise the right side is
`⟪AᵀA u, v⟫ + ⟪u, (AᵀA₁ - A₁ᵀA) ζ⟫`. For symmetric `H` the matrix `AᵀA₁ - A₁ᵀA` has zero time
derivative, so it is constant; this remark is not used and not proved here.

## Main results

* `productDerivative_inner_second`: the identity for any `A₂` with `A₁' = A₂`.
* `productDerivative_inner_jacobi`: the same with `A₂ = -H A`, for the form of (3.21) and (3.27).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.4: the forms (3.21) and (3.27).
-/

public section

noncomputable section

namespace Euler.TimeH1JacobiForm

open Set MeasureTheory InnerProductSpace ContinuousLinearMap Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.VolterraConvolution Euler.TimeH1OperatorProduct
  Euler.TimeWeakDerivative

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (A A₁ A₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E))

omit [CompleteSpace U] [CompleteSpace E] in
/-- If `A₂ = -H A` at every time, then `A₂ w = -H (A w)` in time `L²`. -/
theorem timeMultiplier_jacobi (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hJ : ∀ t, A₂ t = -((H t).comp (A t))) (w : TimeLp T U) :
    timeMultiplier T hT A₂ w = -timeMultiplier T hT H (timeMultiplier T hT A w) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT A₂ w,
    timeMultiplier_ae T hT H (timeMultiplier T hT A w), timeMultiplier_ae T hT A w,
    Lp.coeFn_neg (timeMultiplier T hT H (timeMultiplier T hT A w))] with t h₂ hH hA hneg
  rw [h₂, hneg, Pi.neg_apply, hH, hA]
  simp only [extendPath, hJ, neg_apply, ContinuousLinearMap.comp_apply]

variable (hA : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT A) (A₁ t) (Icc (0 : ℝ) T) t)
  (hA₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT A₁) (A₂ t) (Icc (0 : ℝ) T) t)

include hA hA₁ in
/-- For an operator path with `A' = A₁` and `A₁' = A₂`, and `ξ`, `ζ` the terminal primitives of
`u`, `v`: `⟪(A ξ)', (A ζ)'⟫ + ⟪A₂ ξ, A ζ⟫ = ⟪A u, (A ζ)'⟫ - ⟪A₁ u, A ζ⟫ - ⟪A₁(0) ξ(0), A(0) ζ(0)⟫`.
Here `(A ζ)'` is `productDerivative A A₁ v` and `A ζ` is its terminal primitive. -/
theorem productDerivative_inner_second (u v : TimeLp T U) :
    ⟪productDerivative T hT A A₁ u, productDerivative T hT A A₁ v⟫_ℝ +
      ⟪timeMultiplier T hT A₂ (primitiveTimeLp T hT u),
        primitiveTimeLp T hT (productDerivative T hT A A₁ v)⟫_ℝ =
    ⟪timeMultiplier T hT A u, productDerivative T hT A A₁ v⟫_ℝ -
      ⟪timeMultiplier T hT A₁ u, primitiveTimeLp T hT (productDerivative T hT A A₁ v)⟫_ℝ -
      ⟪A₁ ⟨0, le_rfl, hT⟩ (initialTrace T hT u), A ⟨0, le_rfl, hT⟩ (initialTrace T hT v)⟫_ℝ := by
  have hp := primitive_inner_identity T hT (productDerivative T hT A₁ A₂ u)
    (productDerivative T hT A A₁ v)
  rw [primitiveTimeLp_productDerivative T hT A₁ A₂ hA₁,
    initialTrace_productDerivative T hT A₁ A₂ hA₁,
    initialTrace_productDerivative T hT A A₁ hA] at hp
  have hD : productDerivative T hT A A₁ u =
      timeMultiplier T hT A₁ (primitiveTimeLp T hT u) + timeMultiplier T hT A u := rfl
  have hD₁ : productDerivative T hT A₁ A₂ u =
      timeMultiplier T hT A₂ (primitiveTimeLp T hT u) + timeMultiplier T hT A₁ u := rfl
  rw [hD₁, inner_add_left] at hp
  rw [hD, inner_add_left]
  linarith

include hA hA₁ in
/-- **The form of (3.21) and (3.27) without the Hessian.** If `A' = A₁` and `A₁' = -H A`, then for
`η = A ξ` and `ζ` the terminal primitives of `productDerivative A A₁ u` and of `v`,
`⟪η_t, (A ζ)_t⟫ - ⟪H η, A ζ⟫ = ⟪A u, (A ζ)_t⟫ - ⟪A₁ u, A ζ⟫ - ⟪A₁(0) ξ(0), A(0) ζ(0)⟫`.
The right side contains no `H`, and no symmetry of `H` is used. -/
theorem productDerivative_inner_jacobi (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hJ : ∀ t, A₂ t = -((H t).comp (A t))) (u v : TimeLp T U) :
    ⟪productDerivative T hT A A₁ u, productDerivative T hT A A₁ v⟫_ℝ -
      ⟪timeMultiplier T hT H (primitiveTimeLp T hT (productDerivative T hT A A₁ u)),
        primitiveTimeLp T hT (productDerivative T hT A A₁ v)⟫_ℝ =
    ⟪timeMultiplier T hT A u, productDerivative T hT A A₁ v⟫_ℝ -
      ⟪timeMultiplier T hT A₁ u, primitiveTimeLp T hT (productDerivative T hT A A₁ v)⟫_ℝ -
      ⟪A₁ ⟨0, le_rfl, hT⟩ (initialTrace T hT u), A ⟨0, le_rfl, hT⟩ (initialTrace T hT v)⟫_ℝ := by
  have h := productDerivative_inner_second T hT A A₁ A₂ hA hA₁ u v
  rw [timeMultiplier_jacobi T hT A A₂ H hJ, inner_neg_left] at h
  rw [primitiveTimeLp_productDerivative T hT A A₁ hA u]
  linarith

end Euler.TimeH1JacobiForm
