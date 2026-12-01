/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The Gram and residual entries of a matrix with signs on both sides

## Motivation

A matrix `A = s P s` is a symmetric matrix `P` with signs `s = ±1` on both sides, and its
columns `C` are tested through `Cᵀ A C` and `A C`. A certificate works with `P` and the signed
columns `s C`. Are the entries of the two tests the same?

## The idea

The signs move from the matrix into the columns. In the Gram entry every sign goes to its
column, for any `s`. In a residual entry one sign is left as a factor, and the test squares it;
this needs `s² = 1` and a symmetric `P`.

## Main results

All for arbitrary finite index types and real matrices (scope: all).

* `dotProduct_signed_mulVec`: `Cᵢᵀ (s P s) Cⱼ = ∑ k l, (s C) k i · P k l · (s C) l j`.
* `sq_vecMul_signed_sub`: for a symmetric `P` and signs of square `1`,
  `((Cⱼᵀ (s P s)) k - μ e C k j)² = ((P (s C)) k j - μ e (s C) k j)²`.

## Relations

`deflatedMatrix_signs_dotProduct`, `gramMatrix_signs_dotProduct`
(`Upstream/PDEAtlas/Analysis/Matrix/DeflatedSigns.lean`) move the same signs in the forms of the
deflated matrix and of the Gram matrix. The paper-exact proof of Hou, Wang and Yang uses the two
lemmas here for the sums of (4.76) (`NavierStokes/Nonuniqueness/ExactCert/Capture/`).

## What stays open

Nothing here.
-/

@[expose] public section

open Finset Matrix

namespace PDE.Analysis.Matrix

variable {ι κ : Type*} [Fintype ι]

/-- **A Gram entry with the signs moved into the columns.** For the matrix `s P s` and columns
`C`, the entry `Cᵢᵀ (s P s) Cⱼ` is `∑ k l, (s k C k i) P k l (s l C l j)`, the Gram entry of `P`
on the signed columns. -/
theorem dotProduct_signed_mulVec (P : ι → ι → ℝ) (C : ι → κ → ℝ) (s : ι → ℝ) (i j : κ) :
    (fun k ↦ C k i) ⬝ᵥ (Matrix.of fun p q ↦ s p * s q * P p q) *ᵥ (fun k ↦ C k j) =
      ∑ k, ∑ l, s k * C k i * P k l * (s l * C l j) := by
  simp only [dotProduct, mulVec, of_apply, mul_sum]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- **A squared residual entry with the signs moved into the columns.** For a symmetric `P`,
signs of square `1` and numbers `μ`, `e`, the square of
`(Cⱼᵀ (s P s)) k - μ e C k j` is the square of `∑ l, P k l (s l C l j) - μ e (s k C k j)`: the
two differ by the factor `s k`. -/
theorem sq_vecMul_signed_sub (P : ι → ι → ℝ) (hP : ∀ a b, P a b = P b a) (C : ι → κ → ℝ)
    (s : ι → ℝ) (hs : ∀ p, s p ^ 2 = 1) (μ e : ℝ) (k : ι) (j : κ) :
    (((fun p ↦ C p j) ᵥ* (Matrix.of fun p q ↦ s p * s q * P p q)) k - μ * (e * C k j)) ^ 2 =
      ((∑ l, P k l * (s l * C l j)) - μ * (e * (s k * C k j))) ^ 2 := by
  have hsk : s k * s k = 1 := by rw [← sq]; exact hs k
  have h : ((fun p ↦ C p j) ᵥ* (Matrix.of fun p q ↦ s p * s q * P p q)) k - μ * (e * C k j) =
      s k * ((∑ l, P k l * (s l * C l j)) - μ * (e * (s k * C k j))) := by
    simp only [vecMul, dotProduct, of_apply]
    rw [mul_sub, mul_sum]
    congr 1
    · exact sum_congr rfl fun l _ ↦ by rw [hP k l]; ring
    · calc μ * (e * C k j) = μ * (e * (s k * s k * C k j)) := by rw [hsk, one_mul]
        _ = s k * (μ * (e * (s k * C k j))) := by ring
  rw [h, mul_pow, hs k, one_mul]

end PDE.Analysis.Matrix
