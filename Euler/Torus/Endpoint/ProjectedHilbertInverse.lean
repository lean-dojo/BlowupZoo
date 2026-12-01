/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ProjectedHilbertInverse.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# A coercive operator is invertible on a closed subspace, after projection

On a closed subspace `H` of a real Hilbert space with orthogonal projection `P`, a bounded operator
`A` with `c ‖u‖² ≤ ⟨A u, u⟩` for all `u` in `H`, `c > 0`, gives an invertible map `u ↦ P (A u)` of
`H`, by the Lax-Milgram theorem. `TorusEuler.projectedHilbertOperator` is this map, and
`TorusEuler.projectedHilbertEquiv` is the same map as a continuous linear equivalence of `H`.
`Euler.Torus.Endpoint.CoefficientCompatibility` applies it to multiplication by an elliptic
coefficient `K` on the divergence-free fields of `L²` of the torus.

## Motivation

In Appendix A of the paper both inversions have the form `ℛ(B v) = f` in the range of an
orthogonal projection `ℛ`, with `B` coercive on that range. What does the Lax-Milgram theorem
give for an operator that is restricted to a closed subspace and projected back onto it? The
answer is stated here once, in a real Hilbert space. The proof of Theorem A.1 needs it for
`v ↦ ℙ(K(t) v)` on the divergence-free fields of `L²`, where it identifies the weak solution
with its representative that is continuous in time.

## The idea

Let `H` be a closed subspace of a real Hilbert space with orthogonal projection `P`, and let
`A` be a bounded operator with `⟨A u, u⟩ ≥ c |u|²` for all `u` in `H`, `c > 0`. For `u` and `w`
in `H` one has `⟨P A u, w⟩ = ⟨A u, w⟩`, since `w` is fixed by `P`. So the bilinear form
`(u, w) ↦ ⟨P A u, w⟩` on `H` is bounded and coercive, and the Lax-Milgram theorem makes
`u ↦ P A u` a continuous linear bijection of `H` with continuous inverse.

## Main results

* **definition** `TorusEuler.projectedHilbertOperator`: for a closed subspace `H` and a bounded
  operator `A`, the operator `u ↦ P (A u)` on `H`.
* **lemma** `TorusEuler.inner_projectedHilbertOperator`: `⟪P (A u), w⟫ = ⟪A u, w⟫` for `u`, `w` in
  `H`.
* **lemma** `TorusEuler.projectedHilbertBilin_coercive`: if `c * ‖u‖² ≤ ⟪A u, u⟫` for all `u` in
  `H`, with `c > 0`, then the bilinear form of the projected operator is coercive.
* **definition** `TorusEuler.projectedHilbertEquiv`: under the same hypothesis, the projected
  operator as a continuous linear equivalence of `H`.
* **lemma** `TorusEuler.projectedHilbertEquiv_apply`: the equivalence acts as the projected
  operator.

## Relations

The module imports Mathlib only; the Lax-Milgram theorem is Mathlib's
`IsCoercive.continuousLinearEquivOfBilin`. `TorusEuler.endpointWeakCoefficientEquiv` in
`Euler.Torus.Endpoint.CoefficientCompatibility` applies `projectedHilbertEquiv` to
multiplication by `K(t)` on the divergence-free fields of `L²` of the torus, where the
coercivity is the ellipticity (A.1). Its injectivity identifies the weak solution at almost
every time with the representative that is continuous in time, the step after (A.9).

## What stays open

No bound for the inverse is recorded, although the Lax-Milgram theorem gives `1 / c`. The
coercivity is a hypothesis. The lemma gives invertibility in a Hilbert space only: the
inverses in the Hölder space `C^(0,1/2)` come from the freezing argument of Lemma A.2
(`Euler.Torus.Endpoint.FreezingSolvability`).
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Restrict the domain to a closed subspace and orthogonally project the image onto it.

For a closed subspace `H` of a real Hilbert space, with orthogonal projection `P`, and a
bounded operator `A`, this is the bounded operator `u ↦ P (A u)` on `H`. With `H` the
divergence-free fields and `A` the multiplication by `K(t)` it is the map `v ↦ ℙ(K(t) v)` of
the paper. -/
noncomputable def projectedHilbertOperator (H : Submodule ℝ E) (hH : IsClosed (H : Set E))
    (A : E →L[ℝ] E) : H →L[ℝ] H := by
  letI : CompleteSpace H := hH.completeSpace_coe
  exact H.orthogonalProjectionOnto.comp (A.comp H.subtypeL)

/-- The projection drops out against a vector of the subspace: for `u` and `w` in `H`, the
inner product of the projected operator applied to `u` with `w` is `⟪A u, w⟫`. The coercivity
of the projected form follows from it. It holds because the orthogonal projection is
self-adjoint and fixes `w`. -/
theorem inner_projectedHilbertOperator (H : Submodule ℝ E) (hH : IsClosed (H : Set E))
    (A : E →L[ℝ] E) (u w : H) :
    ⟪projectedHilbertOperator H hH A u, w⟫_ℝ = ⟪A (u : E), (w : E)⟫_ℝ := by
  let : CompleteSpace H := hH.completeSpace_coe
  exact H.inner_orthogonalProjectionOnto_eq_of_mem_right w (A (u : E))

/-- The bounded bilinear form `(u, w) ↦ ⟪P (A u), w⟫` on the closed subspace `H`. -/
noncomputable def projectedHilbertBilin (H : Submodule ℝ E)
    (hH : IsClosed (H : Set E)) (A : E →L[ℝ] E) : H →L[ℝ] H →L[ℝ] ℝ :=
  (innerSL ℝ).comp (projectedHilbertOperator H hH A)

/-- If `c * ‖u‖² ≤ ⟪A u, u⟫` for every `u` in the closed subspace `H`, with `c > 0`, then the
bilinear form of the projected operator is coercive on `H` with the same constant. The
Lax-Milgram theorem is applied to this form. The proof removes the projection with
`inner_projectedHilbertOperator`. -/
theorem projectedHilbertBilin_coercive (H : Submodule ℝ E)
    (hH : IsClosed (H : Set E)) (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hA : ∀ u : H, c * ‖u‖ ^ 2 ≤ ⟪A (u : E), (u : E)⟫_ℝ) :
    IsCoercive (projectedHilbertBilin H hH A) := by
  refine ⟨c, hc, fun u => ?_⟩
  change c * ‖u‖ * ‖u‖ ≤ ⟪projectedHilbertOperator H hH A u, u⟫_ℝ
  rw [inner_projectedHilbertOperator, mul_assoc, ← pow_two]
  exact hA u

/-- The compressed operator is a continuous linear equivalence by Lax–Milgram.
For the projected endpoint equation in Appendix A, the ambient operator is
`K - J ∘L Ω` and the ambient right-hand side is `-L`.

Let `H` be a closed subspace of a real Hilbert space and `A` a bounded operator with
`c * ‖u‖² ≤ ⟪A u, u⟫` for every `u` in `H`, where `c > 0`. Then `u ↦ P (A u)` is a continuous
linear equivalence of `H`: for every `f` in `H` the equation `P (A u) = f` has exactly one
solution `u` in `H`, and it depends continuously on `f`. The library uses it for
multiplication by `K(t)` on the divergence-free fields of `L²`
(`endpointWeakCoefficientEquiv`). The equivalence is the one that the Lax-Milgram theorem
attaches to the coercive form `projectedHilbertBilin`. -/
noncomputable def projectedHilbertEquiv (H : Submodule ℝ E) (hH : IsClosed (H : Set E))
    (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hA : ∀ u : H, c * ‖u‖ ^ 2 ≤ ⟪A (u : E), (u : E)⟫_ℝ) : H ≃L[ℝ] H := by
  letI : CompleteSpace H := hH.completeSpace_coe
  exact (projectedHilbertBilin_coercive H hH A hc hA).continuousLinearEquivOfBilin

/-- The equivalence of `projectedHilbertEquiv` sends `u` to `P (A u)`: it is the projected
operator, now known to be invertible. The users of the equivalence rewrite it into the
projected operator with this lemma. It follows from the uniqueness part of the theorem of Lax
and Milgram. -/
theorem projectedHilbertEquiv_apply (H : Submodule ℝ E) (hH : IsClosed (H : Set E))
    (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hA : ∀ u : H, c * ‖u‖ ^ 2 ≤ ⟪A (u : E), (u : E)⟫_ℝ) (u : H) :
    projectedHilbertEquiv H hH A hc hA u = projectedHilbertOperator H hH A u := by
  let : CompleteSpace H := hH.completeSpace_coe
  exact ((projectedHilbertBilin_coercive H hH A hc hA).unique_continuousLinearEquivOfBilin
    (v := u) (f := projectedHilbertOperator H hH A u) (fun _ => rfl)).symm

end TorusEuler
