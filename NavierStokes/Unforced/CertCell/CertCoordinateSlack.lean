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
public import PDE.Analysis.Complex.Numbers

/-!
# Diagonal slack in complex coordinates, rewritten in the real variables

A cell contributes a Hermitian form in complex unknowns, each a real variable plus `± i` times
another, while the tree certificate works in real variables.
`Breakdown.CertCell.Certificate.coordinateSlack` rewrites a diagonal term: if
`IsCoordinateOn R pivot`, then `Σ_{j ∈ pivot} sⱼ ‖(R.matrix y)ⱼ‖² = Σ_{k ∈ R.pivotImage pivot}
R.slackOn pivot s k · y_k²`. `Breakdown.CertCell.Certificate.complexNodeRealBound` and
`Breakdown.CertCell.stateEnclosureCertificateNonneg_holds` use the identity.

## Motivation

The variables of the tree certificate are real, but a cell contributes a Hermitian form in
complex unknowns. Each complex unknown is the combination of a real variable and of `± i`
times another real variable. A diagonal term in the complex unknowns must be rewritten as a
diagonal term in the real variables. This module proves that identity. It is a lemma of linear
algebra for the cell layer (question `unforced`).

## The idea

A coordinate realification gives, for each complex index `j`, an optional real index, an
optional imaginary index and a sign `εⱼ`. Its matrix sends a real vector `y` to
`zⱼ = y_{re(j)} + εⱼ i y_{im(j)}`. If `εⱼ² = 1` and the two indices differ, then
`|zⱼ|² = y_{re(j)}² + y_{im(j)}²`. Summing `sⱼ |zⱼ|²` over the pivots and collecting the terms
of each real variable `k` gives `Σ_k slackOn(k) y_k²`, where `slackOn(k)` is the sum of `sⱼ` over
the pivots `j` that own `k`.

## Main results

* **general lemma** `Breakdown.CertCell.Certificate.coordinateSlack`: the proposition
  `CoordinateSlack`: for a coordinate realification `R` on finite index sets, a pivot set with
  `IsCoordinateOn R pivot`, real numbers `sⱼ` and a real vector `y`,
  `Σ_{j ∈ pivot} sⱼ ‖(R.matrix y)ⱼ‖² = Σ_{k ∈ R.pivotImage pivot} R.slackOn pivot s k · y_k²`.

The module has 5 private lemmas on the value of an optional index and on the norm of one
coordinate.

## Relations

`Breakdown.CertCell.Certificate.CoordinateRealification` and
`Breakdown.CertCell.Certificate.IsCoordinateOn` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`. The result is used by
`Breakdown.CertCell.Certificate.complexNodeRealBound`
(`NavierStokes.Unforced.CertCell.Certificate`) and by
`Breakdown.CertCell.stateEnclosureCertificateNonneg_holds`
(`NavierStokes.Unforced.CertCell.CellLayerConclusion`).

## What stays open

Nothing: the identity is proved for all realifications as stated.
-/

open PDE.Analysis

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown.CertCell.Certificate

private def optionValue {m : Type} [Fintype m] [DecidableEq m] (y : m → ℝ) (o : Option m) : ℝ :=
  ∑ k, if o = some k then y k else 0

private lemma optionValue_sq {m : Type} [Fintype m] [DecidableEq m] (y : m → ℝ) (o : Option m) :
    optionValue y o ^ 2 = ∑ k, if o = some k then y k ^ 2 else 0 := by
  cases o with
  | none => simp [optionValue]
  | some a => simp [optionValue]

private lemma matrix_mulVec_apply {n m : Type} [Fintype m] [DecidableEq m]
    (R : CoordinateRealification n m) (y : m → ℝ) (j : n) :
    (R.matrix *ᵥ ofRealVec y) j
      = ((optionValue y (R.realIndex j) : ℝ) : ℂ)
        + (R.imagSign j : ℂ) * Complex.I * ((optionValue y (R.imagIndex j) : ℝ) : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, CoordinateRealification.matrix, ofRealVec, optionValue,
    Complex.ofReal_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> push_cast <;> ring

open Classical in
private lemma owned_sum {n m : Type} [Fintype m] [DecidableEq m]
    (R : CoordinateRealification n m) (y : m → ℝ) (j : n)
    (h : ∀ k, R.realIndex j = some k → R.imagIndex j ≠ some k) :
    optionValue y (R.realIndex j) ^ 2 + optionValue y (R.imagIndex j) ^ 2
      = ∑ k, if R.Owns j k then y k ^ 2 else 0 := by
  rw [optionValue_sq, optionValue_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : R.realIndex j = some k <;> by_cases h2 : R.imagIndex j = some k
  · exact absurd h2 (h k h1)
  · simp [CoordinateRealification.Owns, h1, h2]
  · simp [CoordinateRealification.Owns, h1, h2]
  · simp [CoordinateRealification.Owns, h1, h2]

/-- For a coordinate realification `R` and a pivot set with `IsCoordinateOn R pivot`, a diagonal
term in the complex unknowns is diagonal in the real variables. For real numbers `sⱼ` and a real
vector `y`, `Σ_{j ∈ pivot} sⱼ ‖(R.matrix y)ⱼ‖² = Σ_{k ∈ R.pivotImage pivot} R.slackOn pivot s k ·
y_k²`. This is the proposition `CoordinateSlack`. -/
theorem coordinateSlack : CoordinateSlack := by
  intro n m _ _ _ R pivot s y hR
  classical
  have hnorm : ∀ j ∈ pivot, s j * ‖(R.matrix *ᵥ ofRealVec y) j‖ ^ 2
      = ∑ k, s j * if R.Owns j k then y k ^ 2 else 0 := by
    intro j hj
    rw [matrix_mulVec_apply, norm_add_sign_mul_I_mul_sq _ _ _ (hR.sign_sq j hj),
      owned_sum R y j (hR.real_ne_imag j hj), Finset.mul_sum]
  rw [Finset.sum_congr rfl hnorm, Finset.sum_comm, CoordinateRealification.pivotImage,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [CoordinateRealification.slackOn, Finset.sum_mul]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · push Not at hk
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [hk j hj]

end Breakdown.CertCell.Certificate
