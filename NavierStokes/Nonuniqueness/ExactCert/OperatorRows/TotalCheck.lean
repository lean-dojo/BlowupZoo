/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowsAll
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorWeightPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Weights

/-!
# The sum over the mesh rows of the stored forms of the operator family

## Motivation

The energy of the operator part of a residual of (4.77) of arXiv:2509.25116v3 (p. 43) less
its stored table is `4π 22³` times a sum over the 1411 rows of the mesh `1410`. The kernel has
checked the three forms of every row and field against stored integers. What is the sum of
these stored integers with the coefficients of the polarized bound of a row, for each of the
18 fields?

## The idea

`opTotalAt j` is the program `opTotal` of `Exact/InverseResidual/OperatorTotal.lean` on the
stored rows `opRowStored`, with the integer coefficients of
`Exact/InverseResidual/OperatorWeightPrograms.lean` for the mesh `1410`: the stored sine
weights and the cosine words of the certificate of (4.65), and `π` between its first twenty
decimals. The kernel evaluates it for the 18 fields and compares: over its denominator it is
at most `1.25 · 10⁻¹⁵`. The limit that the uniform bound `1.5 · 10⁻⁵` of the operator parts
allows is `(1.5 · 10⁻⁵)² / (4π 22³) = 1.6815 · 10⁻¹⁵`.

## Main results

One example (the November data).

* `opWeights`: the record of the integer weights of the mesh `1410`.
* `opTotalD1`, `opTotalD2`, `opTotalD3`, `opTotalAt`: the denominators and the total of a field.
* `opTotal_checks`: the kernel check for the 18 fields.
* `opTotalAt_le`: `opTotalAt j / (D₁ D₂ D₃) ≤ 125 / 10¹⁷` for `j < 18`.

## Relations

`opTotal` (`Exact/InverseResidual/OperatorTotal.lean`), `WeightKernel`
(`OperatorWeightPrograms.lean`), `opRowStored`, `opRow_check` (`RowsAll.lean`),
`Residual.weightRow`, `Residual.trigTableLiteral1410` (`ExactCert/Residual/`). `opTotalAt_le`
is the hypothesis `hT` of `integral_sq_fieldOperator_sub_le_sq_of_opTotal` with the bound
`opTotalAt j`, in the form that its last hypothesis needs.

## What stays open

Nothing for this check. It is a statement about stored integers and integer weights. That the
integer weights bound the coefficients of the three forms is `opWeights_coef_mem`
(`WeightBounds.lean`), and that the stored integers bound the forms of the exact rows (the
hypothesis `hrow` of `integral_sq_fieldOperator_sub_le_sq_of_opTotal`) follows from
`November.opRowsNear` (`EvenResidualBound.lean`) through `RowBound.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (cosWord)

/-- The integer weights of the mesh `1410`: the stored sine weights over `1410 · 2^100` and the
cosine words of the certificate of (4.65), and `π` between its first twenty decimals. -/
def opWeights : WeightKernel where
  N := 1410
  q := 100
  W := Residual.weightRow
  cw := cosWord 1410 Residual.trigTableLiteral1410
  pl := 314159265358979323846
  ph := 314159265358979323847
  pd := Nat.pow 10 20

/-- The denominator of the terms of the form `V`: that of the coefficient times `2^150 · 22⁴`,
the denominator of a stored form `V` of the rows `22² x`. -/
def opTotalD1 : ℕ := Nat.mul opWeights.dV (Nat.mul (Nat.pow 2 150) (Nat.pow 22 4))

/-- The denominator of the terms of the form `G`: that of the coefficient times `2^150 · 22²`. -/
def opTotalD2 : ℕ := Nat.mul opWeights.dG (Nat.mul (Nat.pow 2 150) (Nat.pow 22 2))

/-- The denominator of the terms of the form `C`: that of the coefficient times `2^150 · 22³`. -/
def opTotalD3 : ℕ := Nat.mul opWeights.dC (Nat.mul (Nat.pow 2 150) (Nat.pow 22 3))

/-- The total of the field `j`: the program `opTotal` on the stored rows of the mesh `1410`
with the integer coefficients of `opWeights`, a numerator over `opTotalD1 opTotalD2 opTotalD3`. -/
def opTotalAt (j : ℕ) : ℤ :=
  opTotal 1410 j opTotalD1 opTotalD2 opTotalD3 opWeights.coefV opWeights.coefG opWeights.coefCH
    opWeights.coefCL opRowStored

/-- The check of the field `j`: the total over its denominator is at most `125 / 10¹⁷`. The
total enters by its positive part, which is the total when the check passes with a positive
total and an upper bound of it in every case. -/
def opTotalCheck (j : ℕ) : Bool :=
  Nat.ble (Nat.mul (Int.toNat (opTotalAt j)) (Nat.pow 10 17))
    (Nat.mul 125 (Nat.mul opTotalD1 (Nat.mul opTotalD2 opTotalD3)))

/-- The totals of the 18 fields pass the check: a kernel check. -/
theorem opTotal_checks : natAll 18 opTotalCheck = true := by
  cega

/-- The product of the three denominators is positive: a kernel check. -/
theorem opTotalD_pos : 0 < Nat.mul opTotalD1 (Nat.mul opTotalD2 opTotalD3) := by
  cega

-- The elaborator must not evaluate the total while it compares two statements about it: a
-- comparison of `Nat.ble` terms tries to reduce their arguments to numerals, which unfolds
-- the sum over the 1411 rows. The kernel checks above are not affected.
attribute [local irreducible] opTotalAt opTotalD1 opTotalD2 opTotalD3

/-- **The total of the stored rows of a field is at most `1.25 · 10⁻¹⁵`**, for the 18 fields:
`opTotalAt j` over the product of its three denominators is at most `125 / 10¹⁷`. -/
theorem opTotalAt_le {j : ℕ} (hj : j < 18) :
    (opTotalAt j : ℝ) / ((opTotalD1 : ℝ) * (opTotalD2 : ℝ) * (opTotalD3 : ℝ)) ≤
      125 / 10 ^ 17 := by
  have h : Nat.mul (Int.toNat (opTotalAt j)) (Nat.pow 10 17) ≤
      Nat.mul 125 (Nat.mul opTotalD1 (Nat.mul opTotalD2 opTotalD3)) :=
    Nat.le_of_ble_eq_true (natAll_spec opTotal_checks hj)
  have hD : (0 : ℝ) < (opTotalD1 : ℝ) * (opTotalD2 : ℝ) * (opTotalD3 : ℝ) := by
    have h0 : (0 : ℝ) < ((Nat.mul opTotalD1 (Nat.mul opTotalD2 opTotalD3) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr opTotalD_pos
    rw [Nat.mul_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_mul, ← mul_assoc] at h0
    exact h0
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.mul_eq, Nat.mul_eq, Nat.mul_eq, Nat.mul_eq, Nat.pow_eq, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, ← mul_assoc ((opTotalD1 : ℕ) : ℝ)] at h'
  have hx : (opTotalAt j : ℝ) ≤ ((Int.toNat (opTotalAt j) : ℕ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat (opTotalAt j)
  rw [div_le_div_iff₀ hD (by positivity)]
  have h10 : (0 : ℝ) ≤ 10 ^ 17 := by positivity
  have hx' := mul_le_mul_of_nonneg_right hx h10
  have h'' : ((Int.toNat (opTotalAt j) : ℕ) : ℝ) * 10 ^ 17 ≤
      125 * ((opTotalD1 : ℝ) * (opTotalD2 : ℝ) * (opTotalD3 : ℝ)) := by
    exact_mod_cast h'
  exact hx'.trans h''

end NavierStokes.Nonuniqueness.Exact.November
