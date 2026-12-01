/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeDefs
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Calculus.Deriv

/-!
# The basis polynomials of a jet: derivatives at the two ends of a cell

A jet spline is built on each cell `[a, b]` from polynomials for the derivatives at the left end,
polynomials for those at the right end, and bubbles. For `a ≠ b` and `o < n`,
`Breakdown.CertCell.GivenShape.iterate_derivative_nodalLeft_eval_left` shows that the `o`-th
derivative of `nodalLeft n p a b` at `a` is `1` if `o = p` and `0` otherwise. Five more lemmas give
the value `0` at `b`, the mirror statements for `nodalRight`, and the vanishing of the bubbles at
both ends. `Breakdown.CertCell.GivenShape.jetSplineJoined` in
`NavierStokes.Unforced.CertCell.ShapeJetJoin` uses the six lemmas.

## Motivation

A spline given by jets is built from three kinds of polynomials on a cell `[a, b]`: one
for each derivative at the left end, one for each derivative at the right end, and bubbles.
Their defining property is the list of their derivatives at the two ends. This module
proves that list. It serves the join order of the splines of the given field, in the cell
layer (question `unforced`).

## The idea

`jetUnit n p = (X^p/p!) (1 - X)^n ∑_{s<n-p} C(n-1+s, s) X^s`. The sum is the truncation of
the power series of `(1 - X)^{-n}`, so `(1 - X)^n` times the sum is `1` plus a multiple of
`X^(n-p)`, and `jetUnit n p = X^p/p! + X^n · (…)`. Hence at `0` its derivative of order
`o < n` is `1` for `o = p` and `0` otherwise. The factor `(1 - X)^n` makes all derivatives
of order below `n` vanish at `1`. `nodalLeft n p a b` is `(b - a)^p` times `jetUnit n p`
in the variable `(X - a)/(b - a)`; the chain rule gives the same list at `a` and `b`.
`nodalRight` uses the variable `(b - X)/(b - a)` and the factor `(a - b)^p`, which
exchanges the ends. `bubblePoly n s a b` contains `((X - a)(b - X))^n` and vanishes to
order `n` at both ends.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.iterate_derivative_jetUnit_eval_zero`,
  `Breakdown.CertCell.GivenShape.iterate_derivative_jetUnit_eval_one`: for `o < n`, the
  derivative of order `o` of `jetUnit n p` is `1` at `0` if `o = p` and `0` otherwise, and
  is `0` at `1`.
* **general lemma** `Breakdown.CertCell.GivenShape.iterate_derivative_nodalLeft_eval_left`,
  `Breakdown.CertCell.GivenShape.iterate_derivative_nodalLeft_eval_right`: for `a ≠ b` and
  `o < n`, the derivative of order `o` of `nodalLeft n p a b` is `1` at `a` if `o = p` and
  `0` otherwise, and is `0` at `b`.
* **general lemma** `Breakdown.CertCell.GivenShape.iterate_derivative_nodalRight_eval_right`,
  `Breakdown.CertCell.GivenShape.iterate_derivative_nodalRight_eval_left`: the same for
  `nodalRight n p a b` with the two ends exchanged.
* **general lemma** `Breakdown.CertCell.GivenShape.iterate_derivative_bubblePoly_eval_left`,
  `Breakdown.CertCell.GivenShape.iterate_derivative_bubblePoly_eval_right`: for `o < n`, the
  derivative of order `o` of `bubblePoly n s a b` vanishes at `a` and at `b`.

The module has 4 private declarations: derivatives of a polynomial with a factor of high
order, the chain rule for an affine change of variable, and a binomial identity.

## Relations

The polynomials are defined in `NavierStokes.Unforced.CertCell.StatementDefs`; the module
imports `NavierStokes.Unforced.CertCell.ShapeDefs`. The six statements on `nodalLeft`,
`nodalRight` and `bubblePoly` are the inputs of
`Breakdown.CertCell.GivenShape.jetSplineJoined_of_endJets` in
`NavierStokes.Unforced.CertCell.ShapeJetJoin`; they are also used by
`NavierStokes.Unforced.CellReduction.PotCell`,
`NavierStokes.Unforced.CellReduction.PotFluxPolar`,
`NavierStokes.Unforced.CellReduction.PotFluxRadialCell`,
`NavierStokes.Unforced.CellReduction.PotScalarOriginParts` and
`NavierStokes.Unforced.CellReduction.PotScalarDecayFactor`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open Polynomial

theorem iterate_derivative_jetUnit_eval_zero (n p o : ℕ) (ho : o < n) :
    (derivative^[o] (jetUnit n p)).eval 0 = if o = p then 1 else 0 := by
  by_cases hp : p < n
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    obtain ⟨R, hR⟩ := X_pow_dvd_mul_choose_sub_one d (d + 1 - p)
    have hsplit : jetUnit (d + 1) p = C ((p.factorial : ℂ)⁻¹) * X ^ p +
        (X - C 0) ^ (d + 1) * (C ((p.factorial : ℂ)⁻¹) * R) := by
      have h1 : (1 - X : Polynomial ℂ) ^ (d + 1) *
          (∑ s ∈ Finset.range (d + 1 - p), C ((Nat.choose (d + 1 - 1 + s) s : ℕ) : ℂ) * X ^ s) =
          1 + X ^ (d + 1 - p) * R := by
        rw [← hR]
        ring
      have h2 : (X : Polynomial ℂ) ^ (d + 1) = X ^ p * X ^ (d + 1 - p) := by
        rw [← pow_add]
        congr 1
        omega
      unfold jetUnit
      rw [mul_assoc (C _ * X ^ p), h1, map_zero, sub_zero, h2]
      ring
    rw [hsplit, iterate_map_add derivative, eval_add, eval_zero_iterate_derivative_monomial,
      eval_iterate_derivative_eq_zero_of_dvd (dvd_mul_right _ _) ho, add_zero]
    split_ifs
    · exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p))
    · rfl
  · have h0 : jetUnit n p = 0 := by
      unfold jetUnit
      rw [show n - p = 0 by omega, Finset.range_zero, Finset.sum_empty, mul_zero]
    rw [h0, iterate_derivative_zero, eval_zero, ite_eq_right (by omega)]

theorem iterate_derivative_jetUnit_eval_one (n p o : ℕ) (ho : o < n) :
    (derivative^[o] (jetUnit n p)).eval 1 = 0 := by
  apply eval_iterate_derivative_eq_zero_of_dvd _ ho
  have h1 : (X - C (1 : ℂ)) ∣ (1 - X) := ⟨-1, by rw [map_one]; ring⟩
  unfold jetUnit
  exact (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h1 n) _).mul_right _

theorem iterate_derivative_nodalLeft_eval_left (n p o : ℕ) {a b : ℝ} (hab : a ≠ b) (ho : o < n) :
    (derivative^[o] (nodalLeft n p a b)).eval (a : ℂ) = if o = p then 1 else 0 := by
  have hba : ((b : ℂ) - a) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  unfold nodalLeft
  rw [iterate_derivative_C_mul, iterate_derivative_comp_linear _ _ (((b - a)⁻¹ : ℝ) : ℂ) (by simp),
    eval_mul, eval_C, eval_mul, eval_C, eval_comp]
  simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero]
  rw [iterate_derivative_jetUnit_eval_zero n p o ho]
  split_ifs with h
  · subst h
    push_cast
    rw [inv_pow, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hba)]
  · simp

theorem iterate_derivative_nodalLeft_eval_right (n p o : ℕ) {a b : ℝ} (hab : a ≠ b) (ho : o < n) :
    (derivative^[o] (nodalLeft n p a b)).eval (b : ℂ) = 0 := by
  have hba : ((b : ℂ) - a) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  unfold nodalLeft
  rw [iterate_derivative_C_mul, iterate_derivative_comp_linear _ _ (((b - a)⁻¹ : ℝ) : ℂ) (by simp),
    eval_mul, eval_C, eval_mul, eval_C, eval_comp]
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  push_cast
  rw [inv_mul_cancel₀ hba, iterate_derivative_jetUnit_eval_one n p o ho]
  simp

theorem iterate_derivative_nodalRight_eval_right (n p o : ℕ) {a b : ℝ} (hab : a ≠ b) (ho : o < n) :
    (derivative^[o] (nodalRight n p a b)).eval (b : ℂ) = if o = p then 1 else 0 := by
  have hba : ((b : ℂ) - a) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  unfold nodalRight
  rw [iterate_derivative_C_mul, iterate_derivative_comp_linear _ _ (-(((b - a)⁻¹ : ℝ) : ℂ)) (by simp),
    eval_mul, eval_C, eval_mul, eval_C, eval_comp]
  simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero]
  rw [iterate_derivative_jetUnit_eval_zero n p o ho]
  split_ifs with h
  · subst h
    push_cast
    rw [mul_one, ← mul_pow, show ((a : ℂ) - b) * -((b : ℂ) - a)⁻¹ = 1 by field_simp; ring, one_pow]
  · simp

theorem iterate_derivative_nodalRight_eval_left (n p o : ℕ) {a b : ℝ} (hab : a ≠ b) (ho : o < n) :
    (derivative^[o] (nodalRight n p a b)).eval (a : ℂ) = 0 := by
  have hba : ((b : ℂ) - a) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  unfold nodalRight
  rw [iterate_derivative_C_mul, iterate_derivative_comp_linear _ _ (-(((b - a)⁻¹ : ℝ) : ℂ)) (by simp),
    eval_mul, eval_C, eval_mul, eval_C, eval_comp]
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  push_cast
  rw [inv_mul_cancel₀ hba, iterate_derivative_jetUnit_eval_one n p o ho]
  simp

theorem iterate_derivative_bubblePoly_eval_left (n s o : ℕ) (a b : ℝ) (ho : o < n) :
    (derivative^[o] (bubblePoly n s a b)).eval (a : ℂ) = 0 := by
  apply eval_iterate_derivative_eq_zero_of_dvd _ ho
  unfold bubblePoly
  rw [mul_pow]
  exact Dvd.dvd.mul_right (dvd_mul_right ((X - C (a : ℂ)) ^ n) ((C (b : ℂ) - X) ^ n)) _

theorem iterate_derivative_bubblePoly_eval_right (n s o : ℕ) (a b : ℝ) (ho : o < n) :
    (derivative^[o] (bubblePoly n s a b)).eval (b : ℂ) = 0 := by
  apply eval_iterate_derivative_eq_zero_of_dvd _ ho
  have h1 : (X - C (b : ℂ)) ∣ (C (b : ℂ) - X) := ⟨-1, by ring⟩
  unfold bubblePoly
  rw [mul_pow]
  exact ((pow_dvd_pow_of_dvd h1 n).mul_left _).mul_right _

end GivenShape

end CertCell

end Breakdown
