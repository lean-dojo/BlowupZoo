/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.GradientParity
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2MirrorGrid

/-!
# The gradient of a stored odd field at every point from the nodes of a grid

## Motivation

(4.69) of arXiv:2509.25116v3 (p. 42) bounds the gradient of the eigenfunction at every point
but the origin. A computation reaches the nodes of a grid in the compactified radius `β` and
the polar angle `θ`. Which bound at the nodes of a grid of the quadrant `[0, π/2]²` bounds the
Frobenius norm of the gradient of a stored odd field at every point but the origin?

## The idea

The grid bound (7.2) of the paper, p. 67, in its form for the Euclidean norm of several tables
(the paper states it for one scalar function). The nine entries of the gradient in the
spherical frame are the values of nine trigonometric tables `G_ij` of the degree
`(2M + 6, 2L + 1)`. Bernstein's inequality bounds the second derivatives of a
trigonometric sum by the square of its degree times its largest value, so the largest value of
`∑ G_ij²` on the plane is at most `(S / (1 - a))²` if the sum is at most `S²` at the nodes of a
grid of a rectangle that carries every value of it, with
`a = (((2M + 6) h_β)² + ((2L + 1) h_θ)²)/8 < 1`. The tables are odd about `β = π/2` and have a
parity about `θ = 0` and `θ = π/2`, but none about `β = 0`: the part of the first angular column
is odd there and the part of the later columns is even. So the rectangle is
`[-π/2, π/2] × [0, π/2]`, and the values at its nodes with `β < 0` are, up to a sign, the values
at the nodes of the quadrant of the second matrix of tables, the first part minus the second
(`reflectedGradientTrig`). The bound at the nodes of the quadrant is asked for both matrices.

## Main results

Both for every stored odd field and every grid of the quadrant (scope: all); the second needs a
positive scale.

* `sum_sq_gradientTrig_le_of_quadrant_nodes`: if `∑ G_ij² ≤ S²` and `∑ H_ij² ≤ S²` at the nodes
  `(j π/(2Nβ), n π/(2Nθ))`, `j ≤ Nβ`, `n ≤ Nθ`, with `G = gradientTrig`,
  `H = reflectedGradientTrig` and `S ≥ 0`, and `a < 1`, then `∑ G_ij² ≤ (S / (1 - a))²` at every
  `(β, θ)`.
* `sqrt_sum_norm_sq_fderiv_le_of_quadrant_nodes`: under the same hypotheses the Frobenius norm
  of the derivative of the field is at most `S / (1 - a)` at every point `x ≠ 0`.

## Relations

The grid bound is the staged `PDE.Analysis.TrigPoly2.sum_sq_eval_le_of_mirror_grid`
(`Upstream/PDEAtlas/.../TrigPoly2MirrorGrid.lean`) for the family of the nine tables. The
parities are `gradientTrig_parityAtβ_pi_div_two`, `gradientTrig_parityAtθ_zero`,
`gradientTrig_parityAtθ_pi_div_two`, and the values at `-β` are `eval_gradientTrig_neg`
(`Exact/Odd/GradientParity.lean`). The passage from the tables to the points of space is
`sqrt_sum_norm_sq_fderiv_le_of_tables` (`Exact/Odd/GradientSup.lean`).
`ExactCert/EigenResidual/GradBound.lean` applies the second statement to the November
eigenfunction on the grid of 2008 by 705 cells. `Exact/Odd/VelocitySup.lean` has the bound of
the field itself from the nodes of a grid, by a cover of the quadrant with moment bounds in the
place of (7.2).

## What stays open

The two bounds at the nodes are hypotheses here: they are what a certificate of (4.69) has to
compute. The origin is excluded: the field is not claimed to be differentiable there.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
  Set Finset
open scoped RealInnerProductSpace

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- **The nine gradient tables from the nodes of the quadrant** (the grid bound (7.2) of
arXiv:2509.25116v3, p. 67, in its form for the Frobenius norm). Let `G = B.gradientTrig` and
`H = B.reflectedGradientTrig` for a stored odd field `B`, and let `S ≥ 0`. If `∑ G_ij² ≤ S²`
and `∑ H_ij² ≤ S²` at the nodes `(j h_β, n h_θ)`, `j ≤ Nβ`, `n ≤ Nθ`, with `h_β = π/(2Nβ)`,
`h_θ = π/(2Nθ)`, and `a = (((2M + 6) h_β)² + ((2L + 1) h_θ)²)/8 < 1`, then
`∑ G_ij(β, θ)² ≤ (S / (1 - a))²` at every `(β, θ)`. Both matrices are needed: the tables have
no parity about `β = 0`, and `G(-β, θ) = -H(β, θ)`. -/
theorem sum_sq_gradientTrig_le_of_quadrant_nodes {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ)
    {S : ℝ} (hS : 0 ≤ S)
    (hplus : ∀ j : ℕ, j ≤ Nβ → ∀ n : ℕ, n ≤ Nθ → ∑ i : Fin 3, ∑ k : Fin 3,
      (B.gradientTrig i k).eval (j * (Real.pi / (2 * Nβ))) (n * (Real.pi / (2 * Nθ))) ^ 2 ≤
        S ^ 2)
    (hminus : ∀ j : ℕ, j ≤ Nβ → ∀ n : ℕ, n ≤ Nθ → ∑ i : Fin 3, ∑ k : Fin 3,
      (B.reflectedGradientTrig i k).eval (j * (Real.pi / (2 * Nβ)))
        (n * (Real.pi / (2 * Nθ))) ^ 2 ≤ S ^ 2)
    (hden : (((2 * M + 6 : ℕ) * (Real.pi / (2 * Nβ))) ^ 2 +
      ((2 * L + 1 : ℕ) * (Real.pi / (2 * Nθ))) ^ 2) / 8 < 1) (β θ : ℝ) :
    ∑ i : Fin 3, ∑ k : Fin 3, (B.gradientTrig i k).eval β θ ^ 2 ≤
      (S / (1 - (((2 * M + 6 : ℕ) * (Real.pi / (2 * Nβ))) ^ 2 +
        ((2 * L + 1 : ℕ) * (Real.pi / (2 * Nθ))) ^ 2) / 8)) ^ 2 := by
  have eβ : Real.pi / (2 * (Nβ : ℝ)) = Real.pi / 2 / Nβ := (div_div _ _ _).symm
  have eθ : Real.pi / (2 * (Nθ : ℝ)) = Real.pi / 2 / Nθ := (div_div _ _ _).symm
  rw [eβ, eθ] at hden ⊢
  have key := sum_sq_eval_le_of_mirror_grid (fun p : Fin 3 × Fin 3 ↦ B.gradientTrig p.1 p.2)
    (fun p ↦ ⟨_, B.gradientTrig_parityAtβ_pi_div_two p.1 p.2⟩)
    (fun p ↦ ⟨_, B.gradientTrig_parityAtθ_zero p.1 p.2⟩)
    (fun p ↦ ⟨_, B.gradientTrig_parityAtθ_pi_div_two p.1 p.2⟩) hNβ hNθ hS
    (fun a ha b hb ↦ ?_) (fun a ha b hb ↦ ?_) hden β θ
  · rw [Fintype.sum_prod_type] at key
    exact key
  · -- the nodes of the quadrant
    rw [Fintype.sum_prod_type, ← eβ, ← eθ]
    exact hplus a ha b hb
  · -- their images under `β ↦ -β`: the reflected tables at the nodes of the quadrant
    rw [Fintype.sum_prod_type, ← eβ, ← eθ]
    simp only [eval_gradientTrig_neg, neg_sq]
    exact hminus a ha b hb

/-- **The gradient of a stored odd field at every point from the nodes of the quadrant.** Let
`B` be a stored odd field of positive scale, `G = B.gradientTrig`, `H = B.reflectedGradientTrig`
and `S ≥ 0`. If `∑ G_ij² ≤ S²` and `∑ H_ij² ≤ S²` at the nodes `(j h_β, n h_θ)`, `j ≤ Nβ`,
`n ≤ Nθ`, with `h_β = π/(2Nβ)`, `h_θ = π/(2Nθ)`, and
`a = (((2M + 6) h_β)² + ((2L + 1) h_θ)²)/8 < 1`, then the Frobenius norm of the derivative of
the field is at most `S / (1 - a)` at every point `x ≠ 0`. -/
theorem sqrt_sum_norm_sq_fderiv_le_of_quadrant_nodes (hs : 0 < B.scale) {Nβ Nθ : ℕ}
    (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ} (hS : 0 ≤ S)
    (hplus : ∀ j : ℕ, j ≤ Nβ → ∀ n : ℕ, n ≤ Nθ → ∑ i : Fin 3, ∑ k : Fin 3,
      (B.gradientTrig i k).eval (j * (Real.pi / (2 * Nβ))) (n * (Real.pi / (2 * Nθ))) ^ 2 ≤
        S ^ 2)
    (hminus : ∀ j : ℕ, j ≤ Nβ → ∀ n : ℕ, n ≤ Nθ → ∑ i : Fin 3, ∑ k : Fin 3,
      (B.reflectedGradientTrig i k).eval (j * (Real.pi / (2 * Nβ)))
        (n * (Real.pi / (2 * Nθ))) ^ 2 ≤ S ^ 2)
    (hden : (((2 * M + 6 : ℕ) * (Real.pi / (2 * Nβ))) ^ 2 +
      ((2 * L + 1 : ℕ) * (Real.pi / (2 * Nθ))) ^ 2) / 8 < 1) {x : ℝ^3} (hx : x ≠ 0) :
    √(∑ i : Fin 3, ‖fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2) ≤
      S / (1 - (((2 * M + 6 : ℕ) * (Real.pi / (2 * Nβ))) ^ 2 +
        ((2 * L + 1 : ℕ) * (Real.pi / (2 * Nθ))) ^ 2) / 8) :=
  B.sqrt_sum_norm_sq_fderiv_le_of_tables hs (div_nonneg hS (sub_pos.mpr hden).le)
    (fun β _ θ _ ↦ B.sum_sq_gradientTrig_le_of_quadrant_nodes hNβ hNθ hS hplus hminus hden β θ)
    hx

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
