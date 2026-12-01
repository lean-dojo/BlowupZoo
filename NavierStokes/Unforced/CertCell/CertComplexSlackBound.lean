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
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Complex.Numbers

/-!
# The slack bound of a tree node with a Hermitian matrix

At a node of the tree certificate a Hermitian matrix is written as
`M = diag_pivot(δ) + Fp Fpᴴ − Fm Fmᴴ + S + R`, with `S` Hermitian and `R` a remainder.
`Breakdown.CertCell.Certificate.complexSignedSlackBound` shows that if `wᵢ Σⱼ |Rᵢⱼ|/wⱼ ≤ rᵢ` for
positive weights `w`, then `z* M z` is bounded below, for all `z`, by the same expression with `R`
replaced by `−diag(r)` and `Fp Fpᴴ` dropped. `NavierStokes.Unforced.CertCell.Certificate` uses the
lemma, which is proved for all matrices.

## Motivation

The tree certificate of the cell layer shows that a quadratic form in finitely many variables
is nonnegative by eliminating variables node by node. At a node the incoming form `M` is
compared with a simpler form made of a base `S`, diagonal pivots and columns, and the
difference is controlled by weighted row sums only. This module proves that comparison for
complex Hermitian matrices. It is a lemma of linear algebra for the cell layer (question
`unforced`).

## The idea

Write `M = diag_pivot(δ) + Fp Fpᴴ − Fm Fmᴴ + S + R`, where `R` is the slack remainder. The term
`Fp Fpᴴ` is nonnegative. If `wᵢ Σⱼ |Rᵢⱼ|/wⱼ ≤ rᵢ` for positive weights `w`, then
`|z* R z| ≤ Σᵢ rᵢ |zᵢ|²`: bound `2|zᵢ||zⱼ|` by `|zᵢ|² wᵢ/wⱼ + |zⱼ|² wⱼ/wᵢ` and use that `R` is
Hermitian. Hence `z* M z` is at least the base form with the radii `r` subtracted on the
diagonal outside the pivots, plus `(δⱼ − rⱼ)|zⱼ|²` on the pivots, minus the squares of the
pairings with the columns of `Fm`.

## Main results

* **general lemma** `Breakdown.CertCell.Certificate.complexSignedSlackBound`: the proposition
  `ComplexSignedSlackBound`: for Hermitian `M`, `S` on a finite index set, a pivot set, real
  `δ`, `r`, positive `w` and matrices `Fp`, `Fm` with
  `wᵢ Σⱼ ‖complexSlackRemainder M S pivot δ Fp Fm i j‖/wⱼ ≤ rᵢ` for all `i`, every complex `z`
  satisfies `z*(S − diag_{j ∉ pivot}(rⱼ))z + Σ_{j ∈ pivot} (δⱼ − rⱼ)|zⱼ|² − Σ_c |Σᵢ conj(Fmᵢ_c) zᵢ|²
  ≤ z* M z`.

The module has 9 private lemmas: the form value of sums, of diagonal matrices and of products
`F Fᴴ`, the weighted inequality for a product, and the lower bound for the remainder.

## Relations

The proposition and `Breakdown.CertCell.Certificate.complexSlackRemainder` are defined in
`NavierStokes.Unforced.CertCell.CertificateStatements` and
`NavierStokes.Unforced.CertCell.StatementDefs`.
`Breakdown.CertCell.Certificate.complexNodeRealBound`
(`NavierStokes.Unforced.CertCell.Certificate`) uses the result. The real case is
`NavierStokes.Unforced.CertCell.CertSlackBound`.

## What stays open

Nothing: the lemma is proved for all matrices as stated.
-/

open PDE.Analysis

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown.CertCell.Certificate

private lemma formValue_add {n : Type*} [Fintype n] (M N : Matrix n n ℂ) (z : n → ℂ) :
    Coupling.quadForm (M + N) z = Coupling.quadForm M z + Coupling.quadForm N z := by
  unfold Coupling.quadForm
  rw [add_mulVec, dotProduct_add, Complex.add_re]

private lemma formValue_eq_sum {n : Type*} [Fintype n] (M : Matrix n n ℂ) (z : n → ℂ) :
    Coupling.quadForm M z = ∑ i, ∑ j, (star (z i) * M i j * z j).re := by
  unfold Coupling.quadForm
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, mul_assoc]

private lemma formValue_pairMatrix {n q : Type*} [Fintype n] [Fintype q] (F : Matrix n q ℂ)
    (z : n → ℂ) :
    Coupling.quadForm (F * Fᴴ) z = ∑ c, ‖∑ i, star (F i c) * z i‖ ^ 2 := by
  unfold Coupling.quadForm
  rw [← mulVec_mulVec, dotProduct_mulVec]
  have h : star z ᵥ* F = star (Fᴴ *ᵥ z) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [h]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [re_star_mul_self]
  simp [mulVec, dotProduct, conjTranspose_apply]

private lemma remainder_lower {n : Type*} [Fintype n] (R : Matrix n n ℂ) (w r : n → ℝ)
    (hR : ∀ i j, ‖R j i‖ = ‖R i j‖) (hw : ∀ j, 0 < w j)
    (hr : ∀ i, w i * ∑ j, ‖R i j‖ / w j ≤ r i) (z : n → ℂ) :
    -∑ i, r i * ‖z i‖ ^ 2 ≤ Coupling.quadForm R z := by
  rw [formValue_eq_sum]
  have h1 : ∀ i j, -(‖R i j‖ * ((w i / w j * ‖z i‖ ^ 2 + w j / w i * ‖z j‖ ^ 2) / 2))
      ≤ (star (z i) * R i j * z j).re := by
    intro i j
    have e1 : -‖star (z i) * R i j * z j‖ ≤ (star (z i) * R i j * z j).re := by
      have := Complex.abs_re_le_norm (star (z i) * R i j * z j)
      have := neg_abs_le (star (z i) * R i j * z j).re
      linarith
    have e2 : ‖star (z i) * R i j * z j‖ = ‖R i j‖ * (‖z i‖ * ‖z j‖) := by
      rw [norm_mul, norm_mul, norm_star]
      ring
    have e3 := mul_le_half_div_mul_sq_add (a := ‖z i‖) (b := ‖z j‖) (hw i) (hw j)
    have e4 := mul_le_mul_of_nonneg_left e3 (norm_nonneg (R i j))
    linarith
  have h2 : ∑ i, ∑ j, ‖R i j‖ * ((w i / w j * ‖z i‖ ^ 2 + w j / w i * ‖z j‖ ^ 2) / 2)
      = ∑ i, (w i * ∑ j, ‖R i j‖ / w j) * ‖z i‖ ^ 2 := by
    have s1 : ∀ i j, ‖R i j‖ * ((w i / w j * ‖z i‖ ^ 2 + w j / w i * ‖z j‖ ^ 2) / 2)
        = ‖R i j‖ * (w i / w j * ‖z i‖ ^ 2) / 2 + ‖R i j‖ * (w j / w i * ‖z j‖ ^ 2) / 2 := by
      intro i j
      ring
    simp_rw [s1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => ‖R i j‖ * (w j / w i * ‖z j‖ ^ 2) / 2)]
    simp_rw [hR]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : ∑ i, (w i * ∑ j, ‖R i j‖ / w j) * ‖z i‖ ^ 2 ≤ ∑ i, r i * ‖z i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (by positivity)
  have h4 : -∑ i, ∑ j, ‖R i j‖ * ((w i / w j * ‖z i‖ ^ 2 + w j / w i * ‖z j‖ ^ 2) / 2)
      ≤ ∑ i, ∑ j, (star (z i) * R i j * z j).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => h1 i j
  linarith

private lemma complexDiagonal_conjTranspose {n : Type*} [DecidableEq n] (P : Finset n)
    (δ : n → ℝ) : (complexDiagonal P δ)ᴴ = complexDiagonal P δ := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [complexDiagonal, pivotDiagonal, conjTranspose_apply]
  · simp [complexDiagonal, pivotDiagonal, conjTranspose_apply, diagonal_apply_ne _ h,
      diagonal_apply_ne _ (Ne.symm h)]

/-- The proposition `ComplexSignedSlackBound`. For Hermitian `M`, `S` on a finite index set, a pivot
set, real `δ`, `r`, positive `w` and matrices `Fp`, `Fm` with `wᵢ Σⱼ ‖complexSlackRemainder M S
pivot δ Fp Fm i j‖/wⱼ ≤ rᵢ` for all `i`, every complex `z` satisfies `z*(S − diag_{j ∉ pivot}(rⱼ))z
+ Σ_{j ∈ pivot} (δⱼ − rⱼ)|zⱼ|² − Σ_c |Σᵢ conj(Fmᵢ_c) zᵢ|² ≤ z* M z`. -/
theorem complexSignedSlackBound : ComplexSignedSlackBound := by
  intro n p q _ _ _ _ M S pivot δ w r Fp Fm hM hS hw hr z
  set R := complexSlackRemainder M S pivot δ Fp Fm with hRdef
  have hRH : Rᴴ = R := by
    simp only [hRdef, complexSlackRemainder, conjTranspose_sub, conjTranspose_add,
      conjTranspose_mul, conjTranspose_conjTranspose, hM, hS, complexDiagonal_conjTranspose]
  have hRn : ∀ i j, ‖R j i‖ = ‖R i j‖ := by
    intro i j
    have := congrFun (congrFun hRH j) i
    rw [conjTranspose_apply] at this
    rw [← this, norm_star]
  have hMdec : M = S + complexDiagonal pivot δ + Fp * Fpᴴ - Fm * Fmᴴ + R := by
    simp only [hRdef, complexSlackRemainder]
    abel
  have hrem := remainder_lower R w r hRn hw hr z
  have hFp : 0 ≤ ∑ c, ‖∑ i, star (Fp i c) * z i‖ ^ 2 :=
    Finset.sum_nonneg fun c _ => by positivity
  have hsplit := Finset.sum_sdiff (f := fun j => r j * ‖z j‖ ^ 2) (Finset.subset_univ pivot)
  have hpiv : ∑ j ∈ pivot, (δ j - r j) * ‖z j‖ ^ 2
      = ∑ j ∈ pivot, δ j * ‖z j‖ ^ 2 - ∑ j ∈ pivot, r j * ‖z j‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hval : Coupling.quadForm M z = Coupling.quadForm S z + ∑ j ∈ pivot, δ j * ‖z j‖ ^ 2
      + ∑ c, ‖∑ i, star (Fp i c) * z i‖ ^ 2 - ∑ c, ‖∑ i, star (Fm i c) * z i‖ ^ 2
      + Coupling.quadForm R z := by
    rw [hMdec, formValue_add, formValue_sub, formValue_add, formValue_add, formValue_diagonal,
      formValue_pairMatrix, formValue_pairMatrix]
  have hlhs : Coupling.quadForm (S - complexDiagonal (Finset.univ \ pivot) r) z
      = Coupling.quadForm S z - ∑ j ∈ Finset.univ \ pivot, r j * ‖z j‖ ^ 2 := by
    rw [formValue_sub, formValue_diagonal]
  rw [hval, hlhs]
  linarith

end Breakdown.CertCell.Certificate
