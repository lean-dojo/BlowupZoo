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

/-!
# A Hermitian form restricted to real variables, and the columns of a complex node

A complex node of the tree certificate carries a Hermitian form `M` in complex unknowns `z = E y`
with real `y`, while the tree works with real symmetric matrices.
`Breakdown.CertCell.Certificate.realRestrictionValue` shows that the real matrix
`realRestriction E M` has the same values: `quadValue (realRestriction E M) y = Coupling.quadForm M
(E *ᵥ ofRealVec y)`. `Breakdown.CertCell.Certificate.complexColumnSplit` writes
`t ‖Σᵢ conj(Fᵢ_c)(E y)ᵢ‖²`, for `t ≥ 0`, as the sum of the squares of the pairings of `y` with two
real columns. `Breakdown.CertCell.Certificate.complexNodeRealBound` uses both.

## Motivation

A complex node of the tree certificate carries a Hermitian form `M` in complex unknowns
`z = E y`, where `y` is the vector of the real variables. The tree works with real symmetric
matrices. This module proves that the real matrix `Re(Eᴴ M E)` has the same values, and that
one complex column gives two real columns. They are lemmas of linear algebra for the cell
layer (question `unforced`).

## The idea

For a real vector `y`, `yᵀ Re(Eᴴ M E) y = Re((E y)* M (E y))`, because `y` is real. For a
column `F_c` and `t ≥ 0`, the number `Σᵢ conj(Fᵢ_c)(E y)ᵢ` is the pairing of `y` with the vector
`Eᴴ F_c`. Its squared modulus is the sum of the squares of the pairings of `y` with the real
part and with the imaginary part of that vector; the factor `√t` is put into the two real
columns.

## Main results

* **general lemma** `Breakdown.CertCell.Certificate.realRestrictionValue`: the proposition
  `RealRestrictionValue`: `quadValue (realRestriction E M) y = complexFormValue M (E y)` for all
  complex matrices `E`, `M` on finite index sets and real `y`.
* **general lemma** `Breakdown.CertCell.Certificate.complexColumnSplit`: the proposition
  `ComplexColumnSplit`: for `t ≥ 0`, `t ‖Σᵢ conj(Fᵢ_c)(E y)ᵢ‖²` is the sum of the squares of the
  pairings of `y` with the two vectors `realColumns E t F (inl c)` and `realColumns E t F (inr c)`.

The module has one further theorem, on the restriction of a sum of two matrices, and 2
private lemmas.

## Relations

`Breakdown.CertCell.Certificate.realRestriction` and `Breakdown.CertCell.Certificate.realColumns`
are defined in `NavierStokes.Unforced.CertCell.StatementDefs`.
`Breakdown.CertCell.Certificate.complexNodeRealBound`
(`NavierStokes.Unforced.CertCell.Certificate`) uses both results, and
`NavierStokes.Unforced.CertCell.CellLayerConclusion` uses `realRestrictionValue`.

## What stays open

Nothing: the identities are proved for all matrices as stated.
-/

@[expose] public section

open Matrix Breakdown.CellCert.Finite

noncomputable section

namespace Breakdown.CertCell.Certificate

private lemma re_real_quadratic {m : Type} [Fintype m] (K : Matrix m m ℂ) (y : m → ℝ) :
    (ofRealVec y ⬝ᵥ (K *ᵥ ofRealVec y)).re = y ⬝ᵥ (K.map Complex.re *ᵥ y) := by
  simp only [dotProduct, mulVec, ofRealVec, Complex.re_sum, Complex.re_ofReal_mul,
    Complex.re_mul_ofReal, Matrix.map_apply]

/-- The proposition `RealRestrictionValue`. For all complex matrices `E`, `M` on finite index sets
and every real vector `y`, `quadValue (realRestriction E M) y = Coupling.quadForm M (E *ᵥ ofRealVec
y)`. -/
theorem realRestrictionValue : RealRestrictionValue := by
  intro n m _ _ E M y
  have hstar : star (E *ᵥ ofRealVec y) = ofRealVec y ᵥ* Eᴴ := by
    rw [Matrix.star_mulVec]
    congr 1
    funext k
    simp [ofRealVec]
  unfold Coupling.quadForm quadValue realRestriction
  rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    re_real_quadratic]

private lemma column_pairing {n m q : Type} [Fintype n] [Fintype m] (E : Matrix n m ℂ)
    (F : Matrix n q ℂ) (y : m → ℝ) (c : q) :
    ∑ i, star (F i c) * (E *ᵥ ofRealVec y) i
      = ∑ k, star ((Eᴴ *ᵥ fun i => F i c) k) * (y k : ℂ) := by
  have h1 : ∑ i, star (F i c) * (E *ᵥ ofRealVec y) i
      = (star fun i => F i c) ⬝ᵥ (E *ᵥ ofRealVec y) := rfl
  have h2 : star (Eᴴ *ᵥ fun i => F i c) = (star fun i => F i c) ᵥ* E := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [h1, Matrix.dotProduct_mulVec, ← h2]
  rfl

/-- The proposition `ComplexColumnSplit`. For `t ≥ 0`, complex matrices `E`, `F` and a real vector
`y`, `t ‖Σᵢ conj(Fᵢ_c)(E y)ᵢ‖²` is the sum of the squares of the pairings of `y` with the two
vectors `realColumns E t F (inl c)` and `realColumns E t F (inr c)`. -/
theorem complexColumnSplit : ComplexColumnSplit := by
  intro n m q _ _ E F t y c ht
  rw [column_pairing]
  set g := Eᴴ *ᵥ fun i => F i c
  have hre : (∑ k, star (g k) * (y k : ℂ)).re = ∑ k, (g k).re * y k := by
    simp [Complex.re_sum]
  have him : (∑ k, star (g k) * (y k : ℂ)).im = -∑ k, (g k).im * y k := by
    simp [Complex.im_sum, Finset.sum_neg_distrib]
  have hl : realColumns E t F (Sum.inl c) ⬝ᵥ y = Real.sqrt t * ∑ k, (g k).re * y k := by
    simp only [realColumns, dotProduct, Finset.mul_sum, g]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hr : realColumns E t F (Sum.inr c) ⬝ᵥ y = Real.sqrt t * ∑ k, (g k).im * y k := by
    simp only [realColumns, dotProduct, Finset.mul_sum, g]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hl, hr, Complex.sq_norm, Complex.normSq_apply, hre, him, mul_pow, mul_pow, Real.sq_sqrt ht]
  ring

end Breakdown.CertCell.Certificate
