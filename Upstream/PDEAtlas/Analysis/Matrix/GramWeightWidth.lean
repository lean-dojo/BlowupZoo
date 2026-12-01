/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Matrix.CenterCertificates

/-!
# The Gram matrix of columns for weights that are known up to a width

## Motivation

The Gram matrix `Xᵀ diag(w) X` of columns `X` should be the identity, but the weights `w` are
only known between `u - τ` and `u`. How far from the identity can it be, when the Gram matrix
with the weights `u` has been computed?

## The idea

The two Gram matrices differ by `Xᵀ diag(u - w) X`, with `0 ≤ u - w ≤ τ`. An entry of it is at
most `τ` times `∑ₖ |X k i| |X k j|` in absolute value, which is at most the mean of the squared
norms of the columns `i` and `j`. So every entry of `Xᵀ diag(w) X - I` is at most `ε + τ ζ` in
absolute value, where `ε` bounds the entries of `Xᵀ diag(u) X - I` and `ζ` the squared norms of
the columns, and the Frobenius norm is at most the number of columns times that.

## Main results

* `sum_sq_weightedGram_sub_one_le` (all columns and all weights between `u - τ` and `u`): the
  sum of the squares of the entries of `Xᵀ diag(w) X - I` is at most `(m (ε + τ ζ))²` for `m`
  columns.

## Relations

The certificate of the retained eigenvalues of arXiv:2509.25116v3 uses it for the Gram defect
`‖I - G_E‖_F` of (4.76), with level 8's two-sided table of the energies of the ball modes
(`evenGramDefect_sq_le`, `oddGramDefect_sq_le` in
`NavierStokes/Nonuniqueness/ExactCert/Capture/`). The matrix forms of the same family are in
`PDE/Analysis/Matrix/CenterCertificates.lean` (`gramMatrix_nonneg_of_center`).

## What stays open

The bound of an entry uses the two column norms only, and the Frobenius norm is bounded entry
by entry, which costs the factor `m` on the term `ε`. A sharper bound is not needed.
-/

@[expose] public section

open Finset

namespace PDE.Analysis.Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The Gram matrix for weights known up to a width.** Let `u - τ ≤ w ≤ u` entrywise, let
every column of `X` have squared norm at most `ζ`, and let every entry of `Xᵀ diag(u) X - I` be
at most `ε` in absolute value. Then the sum of the squares of the entries of
`Xᵀ diag(w) X - I` is at most `(m (ε + τ ζ))²`, with `m` the number of columns. This is how a
table of weights with a known width bounds the distance of a Gram matrix from the identity. The
proof bounds every entry of `Xᵀ diag(u - w) X` by `τ ζ`. -/
theorem sum_sq_weightedGram_sub_one_le (w u : ι → ℝ) (X : ι → κ → ℝ) {τ ζ ε : ℝ} (hτ : 0 ≤ τ)
    (hwu : ∀ k, w k ≤ u k) (huw : ∀ k, u k - τ ≤ w k) (hζ : ∀ j, ∑ k, X k j ^ 2 ≤ ζ)
    (hε : ∀ i j, |(∑ k, u k * X k i * X k j) - if i = j then 1 else 0| ≤ ε) :
    ∑ i, ∑ j, ((∑ k, w k * X k i * X k j) - if i = j then 1 else 0) ^ 2 ≤
      (Fintype.card κ * (ε + τ * ζ)) ^ 2 := by
  have hR : ∀ i j, |∑ k, (u k - w k) * X k i * X k j| ≤ τ * ζ := by
    intro i j
    calc |∑ k, (u k - w k) * X k i * X k j|
        ≤ ∑ k, |(u k - w k) * X k i * X k j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, τ * (1 / 2 * X k i ^ 2 + 1 / 2 * X k j ^ 2) := by
          refine sum_le_sum fun k _ ↦ ?_
          have h0 : 0 ≤ u k - w k := sub_nonneg.mpr (hwu k)
          have h1 : u k - w k ≤ τ := by linarith [huw k]
          have h2 : |X k i * X k j| ≤ 1 / 2 * X k i ^ 2 + 1 / 2 * X k j ^ 2 := by
            rw [abs_le]
            constructor <;> nlinarith [sq_nonneg (X k i + X k j), sq_nonneg (X k i - X k j)]
          rw [mul_assoc, abs_mul, abs_of_nonneg h0]
          exact mul_le_mul h1 h2 (abs_nonneg _) hτ
      _ = τ * (1 / 2 * ∑ k, X k i ^ 2 + 1 / 2 * ∑ k, X k j ^ 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ τ * ζ := mul_le_mul_of_nonneg_left (by linarith [hζ i, hζ j]) hτ
  have hterm : ∀ i j, ((∑ k, w k * X k i * X k j) - if i = j then (1 : ℝ) else 0) ^ 2 ≤
      (ε + τ * ζ) ^ 2 := by
    intro i j
    have hsplit : (∑ k, w k * X k i * X k j) - (if i = j then (1 : ℝ) else 0) =
        ((∑ k, u k * X k i * X k j) - if i = j then (1 : ℝ) else 0) -
          ∑ k, (u k - w k) * X k i * X k j := by
      have hsub : ∑ k, (u k - w k) * X k i * X k j =
          ∑ k, u k * X k i * X k j - ∑ k, w k * X k i * X k j := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun k _ ↦ by ring
      rw [hsub]
      ring
    rw [hsplit, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hε i j) (hR i j))) 2
  calc ∑ i, ∑ j, ((∑ k, w k * X k i * X k j) - if i = j then (1 : ℝ) else 0) ^ 2
      ≤ ∑ _i : κ, ∑ _j : κ, (ε + τ * ζ) ^ 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j
    _ = (Fintype.card κ * (ε + τ * ζ)) ^ 2 := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        ring

end PDE.Analysis.Matrix
