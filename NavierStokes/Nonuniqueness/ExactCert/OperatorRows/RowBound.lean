/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Final
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorTotalErr
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowProgram

/-!
# (4.77) from the distances of the rows of the program from the exact rows

## Motivation

`November.even_residual_le_of_rows` gives the bound (4.77) of arXiv:2509.25116v3 (p. 43) from
`OpRowBound`, a bound of the term of the exact rows at every mesh row with an error. Which
statement about the integer rows of the program gives `OpRowBound`, and how far from the exact
rows may the rows of the program be?

## The idea

`polar_program_row_le` for the record of the November data: if the three velocity rows and
the two pressure rows of the program at a mesh row are packed rows of integers with the
parities of the exact rows, with sums of absolute values at most `2^235`, and within `ex` and
`ey` of the exact rows in the sum of absolute values (`OpRowsNear`), then the term of the exact
rows has the bound of `OpRowBound` with the error `opRowErr ex ey` of the polarized bound. The
moments of the record are rounded moments (`opKernel_momentSpec`), and the sizes fit:
`2^235 · 2^235 · 2^80 < 2^639`. The sum of the errors over the 1411 rows is at most
`1411 polarErrBase + polarErrSlope` (`sum_polarErr_split_le`), and for
`ex = ey = 10⁻¹⁰` this is at most `4 · 10⁻¹⁶`, an inequality between rational numbers.

## Main results

One example (the November data).

* `OpRowsNear j i ex ey`: the statement about the five rows of the program at the mesh row `i`
  of the field `j`.
* `opRowErr`: the error of a mesh row for the distances `ex`, `ey`.
* `opRowBound_of_rowsNear`: `OpRowBound j (opRowErr ex ey)` from `OpRowsNear` at every row.
* `sum_opRowErr_le`: the errors for `ex = ey = 10⁻¹⁰` have a sum of at most `4 · 10⁻¹⁶`.
* `even_residual_le_of_rowsNear`: `EvenResidualLe` from `OpRowsNear j i 10⁻¹⁰ 10⁻¹⁰` for the 18
  fields and the 1411 mesh rows. Conditional: `OpRowsNear` is a hypothesis.

## Relations

`polar_program_row_le`, `polarErr`, `scaledRow` (`Exact/InverseResidual/OperatorRowProgram.lean`),
`sum_polarErr_split_le` (`OperatorTotalErr.lean`), `opKernel_momentSpec` (`InstanceData.lean`),
`OpRowBound`, `even_residual_le_of_rows` (`Final.lean`).

## What stays open

(4.77) is not proved in this module: `OpRowsNear` is a hypothesis of `even_residual_le_of_rowsNear`.
Its parts are proved for a general record (the rows as packed rows, their parity, their sizes
from the guards of the check, their distances from the first stages on) and put together for
the November record in `NodeStages.lean`, `NodeVectors.lean`, `LeafRounded.lean`,
`LeafMoved.lean` and `RowNear.lean`. `November.opRowsNear` and `November.even_residual_le`, with no
hypothesis, are in `EvenResidualBound.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (betaNode splitTau splitPress splitMix)
open NavierStokes.Nonuniqueness.EvenResidual
open PDE.Analysis

/-- **The rows of the program near the exact rows**, at the mesh row `i` of the field `j`:
the three velocity rows and the two pressure rows of the program are packed rows of integers
`cx 0`, `cx 1`, `cx 2`, `cy0`, `cy1` that have the parities of the exact rows, sums of absolute
values at most `2^235`, and, over `22² · 2^222` and `22 · 2^222`, lie within `ex` and `ey` of
the exact velocity and pressure rows in the sum of absolute values. -/
def OpRowsNear (j : Fin 18) (i : Fin (1410 + 1)) (ex ey : ℝ) : Prop :=
  ∃ (cx : Fin 3 → ℕ → ℤ) (cy0 cy1 : ℕ → ℤ),
    opKernel.velRow i j 0 = zPack opKernel.W (2 * (2 * 150 + 2 * 350 + 1) + 1) (cx 0) ∧
    opKernel.velRow i j 1 = zPack opKernel.W (2 * (2 * 150 + 2 * 350 + 1) + 1) (cx 1) ∧
    opKernel.velRow i j 2 = zPack opKernel.W (2 * (2 * 150 + 2 * 350 + 1) + 1) (cx 2) ∧
    opKernel.pressRow i j 0 = zPack opKernel.W (2 * (2 * 150) + 1) cy0 ∧
    opKernel.pressRow i j 1 = zPack opKernel.W (2 * (2 * 150) + 1) cy1 ∧
    (∀ k, HasLaurentParity (evParity k) fun q ↦ (cx k q : ℝ)) ∧
    HasLaurentParity 0 (fun q ↦ (cy0 q : ℝ)) ∧
    HasLaurentParity 0 (fun q ↦ (cy1 q : ℝ)) ∧
    (∀ k, ∑ q ∈ range (2 * (2 * 150 + 2 * 350 + 1) + 1), |cx k q| ≤ 2 ^ 235) ∧
    ∑ q ∈ range (2 * (2 * 150) + 1), |cy0 q| ≤ 2 ^ 235 ∧
    ∑ q ∈ range (2 * (2 * 150) + 1), |cy1 q| ≤ 2 ^ 235 ∧
    (∀ k, ∑ q ∈ range (2 * (2 * 150 + 2 * 350 + 1) + 1),
      |scaledRow (22 ^ 2) 222 (cx k) q - evVelRow (operatorEven j) profile
        (tableLaurentRow (tableCoeffs inverseTableLayout inverseTableRow j)) k
        (betaNode 1410 i) q| ≤ ex) ∧
    ∑ q ∈ range (2 * (2 * 150) + 1),
      |scaledRow 22 222 cy0 q - evPressRow0 (operatorEven j) (betaNode 1410 i) q| ≤ ey ∧
    ∑ q ∈ range (2 * (2 * 150) + 1),
      |scaledRow 22 222 cy1 q - evPressRow1 (operatorEven j) (betaNode 1410 i) q| ≤ ey

/-- The error of the bound of the mesh row `i` for the distances `ex`, `ey` of the rows of the
program: `polarErr` at the three weights of the split rule, for the parameter `1`, with the
errors of the rounded moments for rows of sums of absolute values at most `2^235`. -/
def opRowErr (ex ey : ℝ) (i : Fin (1410 + 1)) : ℝ :=
  polarErr (splitTau 1410 i) (splitPress 1 1410 i) (splitMix 1 1410 i) 1 ex ey
    (3 * (1 / 2 ^ 81 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222))) /
      (22 ^ 2) ^ 2)
    (2 * (1 / 2 ^ 81 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222))) /
      22 ^ 2)
    (2 * (1 / 2 ^ 81 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222))) /
      (22 ^ 2 * 22))

/-- **The bound of the mesh rows from the distances of the rows of the program.** If at every
row of the mesh `1410` the rows of the program of the field `j` are near the exact rows in the
sense of `OpRowsNear j i ex ey`, then `OpRowBound j (opRowErr ex ey)` holds:
`polar_program_row_le` for the record of the November data, with the parameter `1`. -/
theorem opRowBound_of_rowsNear (j : Fin 18) {ex ey : ℝ}
    (h : ∀ i : Fin (1410 + 1), OpRowsNear j i ex ey) : OpRowBound j (opRowErr ex ey) := by
  intro i
  obtain ⟨cx, cy0, cy1, hv0, hv1, hv2, hp0, hp1, hpx, hpy0, hpy1, hSx, hSy0, hSy1, hx, hy0,
    hy1⟩ := h i
  have hF : opKernel.forms i j =
      opKernel.formsOf (zPack opKernel.W (2 * (2 * 150 + 2 * 350 + 1) + 1) (cx 0))
        (zPack opKernel.W (2 * (2 * 150 + 2 * 350 + 1) + 1) (cx 1))
        (zPack opKernel.W (2 * (2 * 150 + 2 * 350 + 1) + 1) (cx 2))
        (zPack opKernel.W (2 * (2 * 150) + 1) cy0) (zPack opKernel.W (2 * (2 * 150) + 1) cy1) := by
    rw [← hv0, ← hv1, ← hv2, ← hp0, ← hp1]
    rfl
  have hfit : (2 ^ 235 : ℤ) * 2 ^ 235 * 2 ^ 80 < 2 ^ (opKernel.W - 1) := by
    rw [show opKernel.W - 1 = 639 from rfl, ← pow_add, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
  exact polar_program_row_le (operatorEven j) profile opKernel (operatorEven_scale_pos j).ne'
    (tableRows_inverseTable j) (P := 1001) (by norm_num) 1410 i rfl rfl (by decide) (by decide)
    (r₀ := 80) (g := 222) (η := 1 / 2 ^ 81) (a := 22 ^ 2) (b := 22) (by norm_num) (by norm_num)
    opKernel_momentSpec hpx hpy0 hpy1 hSx hSy0 hSy1 hfit hfit hfit hx hy0 hy1 hF
    (splitTau_nonneg 1410 i) (splitPress_one_nonneg 1410 i) one_pos

/-- **The sum of the errors of the 1411 mesh rows** for rows of the program within `10⁻¹⁰` of
the exact rows is at most `4 · 10⁻¹⁶`: the sum is at most `1411 polarErrBase + polarErrSlope`
for the bound `1.12 · 10⁻³` of the first weight, and the rest is an inequality between rational
numbers. -/
theorem sum_opRowErr_le : ∑ i, opRowErr (1 / 10 ^ 10) (1 / 10 ^ 10) i ≤ 4 / 10 ^ 16 := by
  have hτb : Real.pi * 2 / (4 * ((1410 : ℕ) : ℝ)) ≤ 112 / 100000 := by
    have hπ := Real.pi_lt_d2
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have h := sum_polarErr_split_le (Nn := 1410) (by norm_num) (c := 1) (ex := 1 / 10 ^ 10)
    (ey := 1 / 10 ^ 10)
    (εV := 3 * (1 / 2 ^ 81 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222))) /
      (22 ^ 2) ^ 2)
    (εG := 2 * (1 / 2 ^ 81 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222))) /
      22 ^ 2)
    (εC := 2 * (1 / 2 ^ 81 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222 * (((2 ^ 235 : ℤ) : ℝ) / 2 ^ 222))) /
      (22 ^ 2 * 22))
    (τb := 112 / 100000) one_pos hτb (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity)
  refine h.trans ?_
  unfold polarErrBase polarErrSlope
  norm_num

/-- **(4.77) from the distances of the rows of the program**: if for each of the 18 fields and
each of the 1411 rows of the mesh `1410` the rows of the program are near the exact rows in the
sense of `OpRowsNear` with the distances `10⁻¹⁰`, then `EvenResidualLe` holds. Conditional:
`OpRowsNear` is a hypothesis. -/
theorem even_residual_le_of_rowsNear
    (h : ∀ (j : Fin 18) (i : Fin (1410 + 1)), OpRowsNear j i (1 / 10 ^ 10) (1 / 10 ^ 10)) :
    EvenResidualLe :=
  even_residual_le_of_rows (fun j ↦ opRowBound_of_rowsNear j (h j)) fun _ ↦ sum_opRowErr_le

end NavierStokes.Nonuniqueness.Exact.November
