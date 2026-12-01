/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Compensation
public import Upstream.PDEAtlas.Analysis.Approximation.TableRectangle
public import CAS.Analysis.Matrix.QuadraticFormBounds

/-!
# The estimate of Section 7.4 for a symmetric matrix given by six tables

## Motivation

The quadratic forms of (4.70) to (4.72) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) are
forms of symmetric `3 × 3` matrices, which a certificate stores as six entries. When the six
entries are trigonometric tables in `(β, θ)`, what do bounds of the second derivatives of each
table and a lower bound of the form at the nodes of a grid give on a rectangle?

## The idea

The form is `∑ₑ weightₑ(w) Sₑ` with the weights `w₀², 2 w₀ w₁, 2 w₀ w₂, w₁², 2 w₁ w₂, w₂²`. The
six tables fill a symmetric matrix of tables, whose Frobenius norm counts the entries off the
diagonal twice, so bounds `dₑ` of the six second derivatives give the Frobenius bound
`D² = d₀² + d₃² + d₅² + 2 (d₁² + d₂² + d₄²)`, and the estimate of Section 7.4 for a matrix of
tables applies. At a node a certificate knows the six entries only up to an error `δ`; the
form then moves by at most `3 δ |w|²`.

## Main results

* `neg_le_sum_symmetricSixWeight_of_abs_sub_le` (all six real entries, all `w`): if the entries
  `E` are within `δ` of `V` and `-T |w|² ≤ ∑ₑ weightₑ(w) Vₑ`, then
  `-(T + 3 δ) |w|² ≤ ∑ₑ weightₑ(w) Eₑ`.
* `le_sum_symmetricSixWeight_of_grid` (all six real tables of one degree, all rectangles with a
  uniform grid): with bounds `d₀ e`, `d₁ e` of `dβ (dβ Sₑ)` and `dθ (dθ Sₑ)` on the rectangle,
  whose weighted squares are at most `D₀²`, `D₁²`, and `m |w|² ≤ ∑ₑ weightₑ(w) Sₑ` at the
  nodes, the form is at least `(m - (D₀ k₀² + D₁ k₁²) / 8) |w|²` on the rectangle.

## Relations

`symmetricMatrixFromSix`, `symmetricSixWeight`, `quadForm_symmetricMatrixFromSix_eq_sum` and
`sum_sq_symmetricMatrixFromSix` are level 8's (`Profile/Compensation.lean`). The estimate is
`TrigMatrix.le_dotProduct_mulVec_of_grid` for `TrigPoly2.trigMatrix` (staged in `Upstream/`),
and the change of the form is SymLean's `CAS.Analysis.Matrix.abs_quadForm_le_of_abs_le`. The
certificate of the outer bound of (4.71) (`ExactCert/Strain/Outer.lean`) uses both for the
six tables of the symmetric part of the frame matrix of the velocity derivative.
`neg_le_sum_symmetricSixWeight_of_abs_sub_le` is the case of six entries of
`CAS.Numerics.dotProduct_mulVec_ge_of_center` with
`abs_dotProduct_mulVec_sub_le_of_abs_le_const` (staged in
`Upstream/SymLean/Numerics/MatrixPerturbation.lean`), stated with the weights. Level 8's
`abs_sum_symmetricSixWeight_le` (`Profile/FluidCompensationBlocks.lean`, above its certificate
of the fluid compensation) is the case `V = 0`, `T = 0`; `Compensation/GradientLevel8.lean`
proves it from here.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.Analysis.Approximation Set Finset Matrix

/-- **The form of six entries known up to an error.** If each of the six entries `E e` is
within `δ` of `V e` and the form of `V` is at least `-T |w|²`, the form of `E` is at least
`-(T + 3 δ) |w|²`. -/
theorem neg_le_sum_symmetricSixWeight_of_abs_sub_le {E V : Fin 6 → ℝ} {δ T : ℝ}
    (h : ∀ e, |E e - V e| ≤ δ) {w : Fin 3 → ℝ}
    (hV : -T * ∑ i, w i ^ 2 ≤ ∑ e, symmetricSixWeight w e * V e) :
    -(T + 3 * δ) * ∑ i, w i ^ 2 ≤ ∑ e, symmetricSixWeight w e * E e := by
  have hE := CAS.Analysis.Matrix.abs_quadForm_le_of_abs_le (ε := δ)
    (R := symmetricMatrixFromSix fun e ↦ E e - V e)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> exact h _) w
  rw [quadForm_symmetricMatrixFromSix_eq_sum, abs_le, Fintype.card_fin, Nat.cast_ofNat] at hE
  have hs : ∑ e, symmetricSixWeight w e * E e =
      ∑ e, symmetricSixWeight w e * V e + ∑ e, symmetricSixWeight w e * (E e - V e) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ ↦ by ring
  rw [hs]
  linarith [hE.1]

variable {Mβ Mθ : ℕ}

/-- **The estimate of Section 7.4 for a symmetric matrix of six tables.** Let `S` be six real
tables, the entries `(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)` of a symmetric matrix. On the
rectangle `[a, a + n₀ k₀] × [c, c + n₁ k₁]` let `|dβ (dβ Sₑ)| ≤ d₀ e` and `|dθ (dθ Sₑ)| ≤ d₁ e`,
with `d₀ 0² + d₀ 3² + d₀ 5² + 2 (d₀ 1² + d₀ 2² + d₀ 4²) ≤ D₀²` and the same for `d₁`, `D₁`. If
`m |w|² ≤ ∑ₑ weightₑ(w) Sₑ` at the nodes `(a + i k₀, c + j k₁)`, `i ≤ n₀`, `j ≤ n₁`, then
`(m - (D₀ k₀² + D₁ k₁²) / 8) |w|² ≤ ∑ₑ weightₑ(w) Sₑ(β, θ)` on the rectangle. -/
theorem le_sum_symmetricSixWeight_of_grid (S : Fin 6 → TrigPoly2 Mβ Mθ ℝ)
    {a c k₀ k₁ D₀ D₁ m : ℝ} {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hk₀ : 0 < k₀)
    (hk₁ : 0 < k₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) {d₀ d₁ : Fin 6 → ℝ}
    (hT : ∀ e, ∀ β ∈ Icc a (a + n₀ * k₀), ∀ θ ∈ Icc c (c + n₁ * k₁),
      |(dβ (dβ (S e))).eval β θ| ≤ d₀ e)
    (hΘ : ∀ e, ∀ β ∈ Icc a (a + n₀ * k₀), ∀ θ ∈ Icc c (c + n₁ * k₁),
      |(dθ (dθ (S e))).eval β θ| ≤ d₁ e)
    (hd₀ : d₀ 0 ^ 2 + d₀ 3 ^ 2 + d₀ 5 ^ 2 + 2 * (d₀ 1 ^ 2 + d₀ 2 ^ 2 + d₀ 4 ^ 2) ≤ D₀ ^ 2)
    (hd₁ : d₁ 0 ^ 2 + d₁ 3 ^ 2 + d₁ 5 ^ 2 + 2 * (d₁ 1 ^ 2 + d₁ 2 ^ 2 + d₁ 4 ^ 2) ≤ D₁ ^ 2)
    (w : Fin 3 → ℝ)
    (hv : ∀ i ≤ n₀, ∀ j ≤ n₁, m * ∑ k, w k ^ 2 ≤
      ∑ e, symmetricSixWeight w e * (S e).eval (a + i * k₀) (c + j * k₁))
    {β θ : ℝ} (hβ : β ∈ Icc a (a + n₀ * k₀)) (hθ : θ ∈ Icc c (c + n₁ * k₁)) :
    (m - (D₀ * k₀ ^ 2 + D₁ * k₁ ^ 2) / 8) * ∑ k, w k ^ 2 ≤
      ∑ e, symmetricSixWeight w e * (S e).eval β θ := by
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → Fin 3 → TrigPoly2 Mβ Mθ ℝ,
      ∀ (f : TrigPoly2 Mβ Mθ ℝ → ℝ) (i j : Fin 3),
        f (P i j) = symmetricMatrixFromSix (fun e ↦ f (S e)) i j :=
    ⟨![![S 0, S 1, S 2], ![S 1, S 3, S 4], ![S 2, S 4, S 5]], fun f i j ↦ by
      fin_cases i <;> fin_cases j <;> rfl⟩
  have e : ∀ β θ : ℝ, ∑ e, symmetricSixWeight w e * (S e).eval β θ =
      w ⬝ᵥ (Matrix.of fun i j ↦ (P i j).eval β θ) *ᵥ w := fun β θ ↦ by
    rw [← quadForm_symmetricMatrixFromSix_eq_sum,
      ← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
      rw [Matrix.of_apply, hP (fun p ↦ p.eval β θ) i j]
  have hF : ∀ (f : TrigPoly2 Mβ Mθ ℝ → ℝ) (d : Fin 6 → ℝ) (D : ℝ), (∀ e, |f (S e)| ≤ d e) →
      d 0 ^ 2 + d 3 ^ 2 + d 5 ^ 2 + 2 * (d 1 ^ 2 + d 2 ^ 2 + d 4 ^ 2) ≤ D ^ 2 →
      ∑ i, ∑ j, f (P i j) ^ 2 ≤ D ^ 2 := fun f d D hf hd ↦ by
    have hsq : ∀ e, f (S e) ^ 2 ≤ d e ^ 2 := fun e ↦ by
      rw [← sq_abs (f (S e))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf e) 2
    have e1 : ∑ i, ∑ j, f (P i j) ^ 2 =
        ∑ i, ∑ j, symmetricMatrixFromSix (fun e ↦ f (S e)) i j ^ 2 :=
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hP f i j]
    rw [e1, sum_sq_symmetricMatrixFromSix]
    linarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, hsq 5]
  rw [e, CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
  exact (trigMatrix P).le_dotProduct_mulVec_of_grid hn₀ hn₁ hk₀ hk₁ hD₀ hD₁
    (fun β hβ θ hθ ↦ hF (fun p ↦ (dβ (dβ p)).eval β θ) d₀ D₀ (fun e ↦ hT e β hβ θ hθ) hd₀)
    (fun β hβ θ hθ ↦ hF (fun p ↦ (dθ (dθ p)).eval β θ) d₁ D₁ (fun e ↦ hΘ e β hβ θ hθ) hd₁) w
    (fun i hi j hj ↦ by
      rw [← e, ← CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
      exact hv i hi j hj) hβ hθ

end NavierStokes.SpectralProfile
