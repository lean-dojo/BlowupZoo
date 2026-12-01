/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.CertificateStatements
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
public import PDE.Analysis.Scalar.Inequalities

/-!
# The slack bound of a tree node with a real symmetric matrix

At a node of the tree certificate the incoming form `M` is compared with a base `S`, diagonal pivots
and columns. For real symmetric `M`, `S` and weights `w > 0`,
`Breakdown.CertCell.Certificate.signedSlackBound` shows: if the slack remainder `R` satisfies
`wᵢ Σⱼ |Rᵢⱼ|/wⱼ ≤ rᵢ`, then `xᵀ(S - diag_{j ∉ pivot}(rⱼ))x + Σ_{j ∈ pivot} (δⱼ - rⱼ) xⱼ² - Σ_c (Σᵢ
Fmᵢ_c xᵢ)² ≤ xᵀ M x`. This is the test of diagonal dominance with weights.
`Breakdown.CertCell.stateEnclosureCertificateNonneg_holds` uses it for the real nodes.

## Motivation

At a node of the tree certificate the incoming form `M` is compared with a base `S`, diagonal
pivots and columns. The data of a node give only weighted row sums of the difference. Do they
give an inequality between the forms? This module proves it for real symmetric matrices. It
is a lemma of linear algebra for the cell layer (question `unforced`).

## The idea

Write `M = diag_pivot(δ) + Fp Fpᵀ − Fm Fmᵀ + S + R` with the slack remainder `R`, which is
symmetric. The term `Fp Fpᵀ` is nonnegative. If `wᵢ Σⱼ |Rᵢⱼ|/wⱼ ≤ rᵢ` for positive weights `w`,
then `xᵀ R x ≥ −Σᵢ rᵢ xᵢ²`: bound `2|xᵢ||xⱼ|` by `xᵢ² wᵢ/wⱼ + xⱼ² wⱼ/wᵢ` and use the symmetry of
`R`. This is the test of diagonal dominance with weights. The radii `r` are subtracted from
the pivots and from the diagonal of the base outside the pivots.

## Main results

* **general lemma** `Breakdown.CertCell.Certificate.signedSlackBound`: the proposition
  `SignedSlackBound`: for symmetric `M`, `S` on a finite index set, a pivot set, real `δ`, `r`,
  positive `w` and matrices `Fp`, `Fm` with
  `wᵢ Σⱼ |slackRemainder M S pivot δ Fp Fm i j|/wⱼ ≤ rᵢ` for all `i`, every real `x` satisfies
  `xᵀ(S − diag_{j ∉ pivot}(rⱼ))x + Σ_{j ∈ pivot} (δⱼ − rⱼ) xⱼ² − Σ_c (Σᵢ Fmᵢ_c xᵢ)² ≤ xᵀ M x`.

The module has 6 private lemmas: the quadratic value of sums, of a pivot diagonal and of
`F Fᵀ`, the weighted inequality for a product, and the lower bound for the remainder.

## Relations

`Breakdown.CertCell.Certificate.slackRemainder` and
`Breakdown.CertCell.Certificate.pivotDiagonal` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`. The result is used by
`Breakdown.CertCell.Certificate.realNodeEnclosureBound_of_slackBound`
(`NavierStokes.Unforced.CertCell.CertificateEnclosureStatements`) through
`Breakdown.CertCell.stateEnclosureCertificateNonneg_holds`, and by
`NavierStokes.Unforced.CertCell.Certificate`. The Hermitian case is
`NavierStokes.Unforced.CertCell.CertComplexSlackBound`.

## What stays open

Nothing: the lemma is proved for all matrices as stated.
-/

open PDE.Analysis

@[expose] public section

open Matrix Breakdown.CellCert.Finite

noncomputable section

namespace Breakdown.CertCell.Certificate

private theorem quadValue_pairMatrix {n p : Type*} [Fintype n] [Fintype p] (F : Matrix n p ℝ)
    (x : n → ℝ) : quadValue (F * Fᵀ) x = ∑ c, (∑ i, F i c * x i) ^ 2 := by
  rw [quadValue, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp [dotProduct, mulVec, sq]

private theorem neg_weighted_le_quadValue {n : Type*} [Fintype n] (D : Matrix n n ℝ)
    (hD : Dᵀ = D) (w r : n → ℝ) (hw : ∀ j, 0 < w j)
    (hr : ∀ i, w i * ∑ j, |D i j| / w j ≤ r i) (x : n → ℝ) :
    -∑ i, r i * x i ^ 2 ≤ quadValue D x := by
  have hsymm : ∀ i j, |D j i| = |D i j| := by
    intro i j
    have := congrFun (congrFun hD i) j
    rw [transpose_apply] at this
    rw [this]
  have h1 : quadValue D x = ∑ i, ∑ j, x i * (D i j * x j) := by
    simp [quadValue, dotProduct, mulVec, Finset.mul_sum]
  have h2 : |quadValue D x| ≤ ∑ i, ∑ j, |D i j| * (|x i| * |x j|) := by
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_)))
    rw [abs_mul, abs_mul]; ring
  have h3 : 2 * ∑ i, ∑ j, |D i j| * (|x i| * |x j|)
      ≤ ∑ i, ∑ j, |D i j| * (x i ^ 2 * w i / w j) + ∑ i, ∑ j, |D i j| * (x j ^ 2 * w j / w i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := two_abs_mul_le_sq_mul_div (x i) (x j) (w i) (w j) (hw i) (hw j)
    have hab := abs_nonneg (D i j)
    nlinarith [mul_le_mul_of_nonneg_left this hab]
  have h4 : ∑ i, ∑ j, |D i j| * (x j ^ 2 * w j / w i)
      = ∑ i, ∑ j, |D i j| * (x i ^ 2 * w i / w j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hsymm i j]
  have h5 : ∑ i, ∑ j, |D i j| * (x i ^ 2 * w i / w j) ≤ ∑ i, r i * x i ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have he : ∑ j, |D i j| * (x i ^ 2 * w i / w j) = x i ^ 2 * (w i * ∑ j, |D i j| / w j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [he, mul_comm (r i)]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have h6 := neg_abs_le (quadValue D x)
  linarith

/-- The proposition `SignedSlackBound`, a lower bound of `quadValue M x` for a symmetric real matrix
`M`. For symmetric `M`, `S` on a finite index set, a pivot set, real `δ`, `r`, positive `w` and
matrices `Fp`, `Fm` with `w i * ∑ j, |slackRemainder M S pivot δ Fp Fm i j| / w j ≤ r i` for all
`i`, every real `x` satisfies `quadValue (S - pivotDiagonal (Finset.univ \ pivot) r) x + ∑ j ∈
pivot, (δ j - r j) * x j ^ 2 - ∑ c, (∑ i, Fm i c * x i) ^ 2 ≤ quadValue M x`. -/
theorem signedSlackBound : SignedSlackBound := by
  intro n p q _ _ _ _ M S pivot δ w r Fp Fm hM hS hw hr x
  set D := slackRemainder M S pivot δ Fp Fm with hDdef
  have hdecomp : M = pivotDiagonal pivot δ + Fp * Fpᵀ - Fm * Fmᵀ + S + D := by
    rw [hDdef, slackRemainder]; abel
  have hDsym : Dᵀ = D := by
    rw [hDdef, slackRemainder, pivotDiagonal]
    simp only [transpose_sub, transpose_add, transpose_mul, transpose_transpose, diagonal_transpose,
      hM, hS]
  have hkey := neg_weighted_le_quadValue D hDsym w r hw hr x
  have hfp : 0 ≤ ∑ c, (∑ i, Fp i c * x i) ^ 2 := Finset.sum_nonneg (fun c _ => sq_nonneg _)
  have hsplit : ∑ j ∈ Finset.univ \ pivot, r j * x j ^ 2 + ∑ j ∈ pivot, r j * x j ^ 2
      = ∑ j, r j * x j ^ 2 := Finset.sum_sdiff (Finset.subset_univ pivot)
  have hdiff : ∑ j ∈ pivot, (δ j - r j) * x j ^ 2
      = ∑ j ∈ pivot, δ j * x j ^ 2 - ∑ j ∈ pivot, r j * x j ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  conv_rhs => rw [hdecomp]
  simp only [CellCert.Finite.quad_add, CellCert.Finite.quad_sub_forms, quadValue_pivotDiagonal, quadValue_pairMatrix]
  rw [hdiff]
  linarith

end Breakdown.CertCell.Certificate
