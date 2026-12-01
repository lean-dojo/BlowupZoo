/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.SymmetricTables
public import Upstream.PDEAtlas.Analysis.Approximation.MatrixModel

/-!
# A symmetric matrix of six tables against its quadratic model on a cell

## Motivation

Inside the ball the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) is about
the sum of two matrices with large second derivatives whose smallest eigenvalue is nearly
constant. The estimate of Section 7.4 for the symmetric part `G` of the frame matrix of `∇Ū`
on a cell of its mesh costs more than the room. Can `G` be replaced on the cell by a polynomial
that is known from the nodes, at a small cost?

## The idea

Yes, by its quadratic model. Let `b₀ e`, `b₁ e` be numbers close to the two pure second
derivatives of the entry `e` on the cell, within `δ₀ e` and `δ₁ e`. The model has the corner
values of `G` and the constant curvatures `b₀`, `b₁`, and the form of `G` is within
`(E₀ h₀² + E₁ h₁²) / 8 · |w|²` of the form of the model, where `E₀`, `E₁` bound the Frobenius
norms of the six `δ₀ e` and of the six `δ₁ e`. So a lower bound of the form of the model plus
any other matrix gives one of the form of `G` plus that matrix, with this loss.

## Main results

* `quadModel_symmetricMatrixFromSix` (all entries, all points): the model of symmetric matrices
  of six entries is the symmetric matrix of the six scalar models.
* `le_sum_symmetricSixWeight_add_of_quadModel` (all six real tables, all cells, all matrices
  `Q`): the lower bound of the form of `G + Q` from that of `model + Q`.

## Relations

`MatrixCellBound.le_dotProduct_mulVec_add_of_quadModel` and `quadModel` (staged for PDEAtlas,
`MatrixModel`), with the matrix of tables of `le_sum_symmetricSixWeight_of_grid`
(`Compensation/SymmetricTables.lean`). The bounds `δ₀`, `δ₁` come from the second differences
at the corners of the cell by `TrigPoly2.abs_eval_dβ_dβ_sub_le_of_cell_differences` and its
twin. `ExactCert/Strain/Inner.lean` uses the theorem for the November profile, and
`ExactCert/Strain/InnerPoints.lean` uses `quadModel_symmetricMatrixFromSix`.

## What stays open

The upper twin is not stated.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.Analysis.Approximation Set Finset Matrix

/-- **The model of a symmetric matrix of six entries**: the quadratic model of the symmetric
matrices of the corner entries and of the curvatures is the symmetric matrix of the six scalar
models. -/
theorem quadModel_symmetricMatrixFromSix (A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ : Fin 6 → ℝ)
    (a b c d s θ : ℝ) :
    quadModel (symmetricMatrixFromSix A₀₀) (symmetricMatrixFromSix A₁₀)
        (symmetricMatrixFromSix A₀₁) (symmetricMatrixFromSix A₁₁) (symmetricMatrixFromSix B₀)
        (symmetricMatrixFromSix B₁) a b c d s θ =
      symmetricMatrixFromSix fun e ↦
        ((b - s) * (d - θ) * A₀₀ e + (s - a) * (d - θ) * A₁₀ e + (b - s) * (θ - c) * A₀₁ e +
          (s - a) * (θ - c) * A₁₁ e) / ((b - a) * (d - c)) +
        bubble a b s * B₀ e + bubble c d θ * B₁ e := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable {Mβ Mθ : ℕ}

/-- **The form of six tables plus a matrix, from the form of their quadratic model plus the
matrix.** Let `S` be six real tables, the entries of a symmetric matrix `G`, and let
`[a, a + h₀] × [c, c + h₁]` be a cell on which `|dβ (dβ Sₑ) - b₀ e| ≤ δ₀ e` and
`|dθ (dθ Sₑ) - b₁ e| ≤ δ₁ e`, with `δ₀ 0² + δ₀ 3² + δ₀ 5² + 2 (δ₀ 1² + δ₀ 2² + δ₀ 4²) ≤ E₀²`
and the same for `δ₁`, `E₁`. If `m |w|² ≤ wᵀ (model + Q) w` at a point of the cell, for the
quadratic model with the corner values of `G` and the curvatures `b₀`, `b₁`, then
`(m - (E₀ h₀² + E₁ h₁²) / 8) |w|² ≤ ∑ₑ weightₑ(w) Sₑ + wᵀ Q w` there. The bounds `d₀`, `d₁`,
`D₀`, `D₁` of the second derivatives on the plane only say that `G` is twice differentiable
with bounded second derivatives; they do not enter the conclusion. -/
theorem le_sum_symmetricSixWeight_add_of_quadModel (S : Fin 6 → TrigPoly2 Mβ Mθ ℝ)
    {a c h₀ h₁ D₀ D₁ E₀ E₁ m : ℝ} (hh₀ : 0 < h₀) (hh₁ : 0 < h₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) {d₀ d₁ b₀ b₁ δ₀ δ₁ : Fin 6 → ℝ}
    (hT : ∀ e β θ, |(dβ (dβ (S e))).eval β θ| ≤ d₀ e)
    (hΘ : ∀ e β θ, |(dθ (dθ (S e))).eval β θ| ≤ d₁ e)
    (hd₀ : d₀ 0 ^ 2 + d₀ 3 ^ 2 + d₀ 5 ^ 2 + 2 * (d₀ 1 ^ 2 + d₀ 2 ^ 2 + d₀ 4 ^ 2) ≤ D₀ ^ 2)
    (hd₁ : d₁ 0 ^ 2 + d₁ 3 ^ 2 + d₁ 5 ^ 2 + 2 * (d₁ 1 ^ 2 + d₁ 2 ^ 2 + d₁ 4 ^ 2) ≤ D₁ ^ 2)
    (hδ₀ : ∀ e, ∀ β ∈ Icc a (a + h₀), ∀ θ ∈ Icc c (c + h₁),
      |(dβ (dβ (S e))).eval β θ - b₀ e| ≤ δ₀ e)
    (hδ₁ : ∀ e, ∀ β ∈ Icc a (a + h₀), ∀ θ ∈ Icc c (c + h₁),
      |(dθ (dθ (S e))).eval β θ - b₁ e| ≤ δ₁ e)
    (hE₀' : δ₀ 0 ^ 2 + δ₀ 3 ^ 2 + δ₀ 5 ^ 2 + 2 * (δ₀ 1 ^ 2 + δ₀ 2 ^ 2 + δ₀ 4 ^ 2) ≤ E₀ ^ 2)
    (hE₁' : δ₁ 0 ^ 2 + δ₁ 3 ^ 2 + δ₁ 5 ^ 2 + 2 * (δ₁ 1 ^ 2 + δ₁ 2 ^ 2 + δ₁ 4 ^ 2) ≤ E₁ ^ 2)
    (w : Fin 3 → ℝ) {β θ : ℝ} (hβ : β ∈ Icc a (a + h₀)) (hθ : θ ∈ Icc c (c + h₁))
    (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hN : m * ∑ k, w k ^ 2 ≤
      w ⬝ᵥ (quadModel (symmetricMatrixFromSix fun e ↦ (S e).eval a c)
        (symmetricMatrixFromSix fun e ↦ (S e).eval (a + h₀) c)
        (symmetricMatrixFromSix fun e ↦ (S e).eval a (c + h₁))
        (symmetricMatrixFromSix fun e ↦ (S e).eval (a + h₀) (c + h₁))
        (symmetricMatrixFromSix b₀) (symmetricMatrixFromSix b₁) a (a + h₀) c (c + h₁) β θ +
          Q) *ᵥ w) :
    (m - (E₀ * h₀ ^ 2 + E₁ * h₁ ^ 2) / 8) * ∑ k, w k ^ 2 ≤
      ∑ e, symmetricSixWeight w e * (S e).eval β θ + w ⬝ᵥ Q *ᵥ w := by
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → Fin 3 → TrigPoly2 Mβ Mθ ℝ,
      ∀ (f : TrigPoly2 Mβ Mθ ℝ → ℝ) (i j : Fin 3),
        f (P i j) = symmetricMatrixFromSix (fun e ↦ f (S e)) i j :=
    ⟨![![S 0, S 1, S 2], ![S 1, S 3, S 4], ![S 2, S 4, S 5]], fun f i j ↦ by
      fin_cases i <;> fin_cases j <;> rfl⟩
  -- the matrix of the tables is the symmetric matrix of the six entries
  have hGe : ∀ u v : ℝ, (Matrix.of fun i j ↦ (P i j).eval u v) =
      symmetricMatrixFromSix fun e ↦ (S e).eval u v := fun u v ↦ by
    ext i j
    rw [Matrix.of_apply, hP (fun p ↦ p.eval u v) i j]
  -- a Frobenius norm of the matrix of six numbers, from bounds of the six
  have hF : ∀ (g d : Fin 6 → ℝ) (D : ℝ), (∀ e, |g e| ≤ d e) →
      d 0 ^ 2 + d 3 ^ 2 + d 5 ^ 2 + 2 * (d 1 ^ 2 + d 2 ^ 2 + d 4 ^ 2) ≤ D ^ 2 →
      ∑ i, ∑ j, symmetricMatrixFromSix g i j ^ 2 ≤ D ^ 2 := fun g d D hg hd ↦ by
    have hsq : ∀ e, g e ^ 2 ≤ d e ^ 2 := fun e ↦ by
      rw [← sq_abs (g e)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg e) 2
    rw [sum_sq_symmetricMatrixFromSix]
    linarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, hsq 5]
  have hG := (trigMatrix P).matrixCellBound (a := a) (b := a + h₀) (c := c) (d := c + h₁)
    hD₀ hD₁
    (fun s _ v _ ↦ by
      have e1 : ∑ i, ∑ j, (Matrix.of fun i j ↦ (dβ (dβ (P i j))).eval s v) i j ^ 2 =
          ∑ i, ∑ j, symmetricMatrixFromSix (fun e ↦ (dβ (dβ (S e))).eval s v) i j ^ 2 :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
          rw [Matrix.of_apply, hP (fun p ↦ (dβ (dβ p)).eval s v) i j]
      rw [e1]
      exact hF _ d₀ D₀ (fun e ↦ hT e s v) hd₀)
    (fun s _ v _ ↦ by
      have e1 : ∑ i, ∑ j, (Matrix.of fun i j ↦ (dθ (dθ (P i j))).eval s v) i j ^ 2 =
          ∑ i, ∑ j, symmetricMatrixFromSix (fun e ↦ (dθ (dθ (S e))).eval s v) i j ^ 2 :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
          rw [Matrix.of_apply, hP (fun p ↦ (dθ (dθ p)).eval s v) i j]
      rw [e1]
      exact hF _ d₁ D₁ (fun e ↦ hΘ e s v) hd₁)
  -- the second derivatives against the curvatures, in the Frobenius norm
  have hc₀ : ∀ v ∈ Icc c (c + h₁), ∀ s ∈ Ioo a (a + h₀),
      ∑ i, ∑ j, ((Matrix.of fun i j ↦ (dβ (dβ (P i j))).eval s v) i j -
        symmetricMatrixFromSix b₀ i j) ^ 2 ≤ E₀ ^ 2 := fun v hv s hs ↦ by
    have e1 : ∑ i, ∑ j, ((Matrix.of fun i j ↦ (dβ (dβ (P i j))).eval s v) i j -
          symmetricMatrixFromSix b₀ i j) ^ 2 =
        ∑ i, ∑ j,
          symmetricMatrixFromSix (fun e ↦ (dβ (dβ (S e))).eval s v - b₀ e) i j ^ 2 :=
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
        rw [Matrix.of_apply, hP (fun p ↦ (dβ (dβ p)).eval s v) i j]
        fin_cases i <;> fin_cases j <;> rfl
    rw [e1]
    exact hF _ δ₀ E₀ (fun e ↦ hδ₀ e s (Ioo_subset_Icc_self hs) v hv) hE₀'
  have hc₁ : ∀ s ∈ Icc a (a + h₀), ∀ v ∈ Ioo c (c + h₁),
      ∑ i, ∑ j, ((Matrix.of fun i j ↦ (dθ (dθ (P i j))).eval s v) i j -
        symmetricMatrixFromSix b₁ i j) ^ 2 ≤ E₁ ^ 2 := fun s hs v hv ↦ by
    have e1 : ∑ i, ∑ j, ((Matrix.of fun i j ↦ (dθ (dθ (P i j))).eval s v) i j -
          symmetricMatrixFromSix b₁ i j) ^ 2 =
        ∑ i, ∑ j,
          symmetricMatrixFromSix (fun e ↦ (dθ (dθ (S e))).eval s v - b₁ e) i j ^ 2 :=
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
        rw [Matrix.of_apply, hP (fun p ↦ (dθ (dθ p)).eval s v) i j]
        fin_cases i <;> fin_cases j <;> rfl
    rw [e1]
    exact hF _ δ₁ E₁ (fun e ↦ hδ₁ e s hs v (Ioo_subset_Icc_self hv)) hE₁'
  have key := hG.le_dotProduct_mulVec_add_of_quadModel (B₀ := symmetricMatrixFromSix b₀)
    (B₁ := symmetricMatrixFromSix b₁) (by linarith) (by linarith) hE₀ hE₁ hc₀ hc₁ w hβ hθ Q
    (m := m) (by
      rw [hGe, hGe, hGe, hGe, ← CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
      exact hN)
  have e2 : (a + h₀ - a) = h₀ := by ring
  have e3 : (c + h₁ - c) = h₁ := by ring
  rw [e2, e3, hGe, Matrix.add_mulVec, dotProduct_add,
    ← CAS.Analysis.Matrix.sum_sq_eq_dotProduct,
    ← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec,
    quadForm_symmetricMatrixFromSix_eq_sum] at key
  exact key

end NavierStokes.SpectralProfile
