/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LeafRounded
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LeafMoved
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The bound (4.77) for the November data

## Motivation

(4.77) of arXiv:2509.25116v3 (p. 43) bounds the residual term of the finite rank approximation
on the even class: `Θ_r^U ≤ 4.54 · 10⁻⁴` (`EvenResidualLe`), for the 18 even fields of the authors'
data of November 2026. `November.even_residual_le_of_rowsNear` proves it from the statement
`OpRowsNear j i 10⁻¹⁰ 10⁻¹⁰` about the five integer rows of the row program at each of the
1411 rows of the mesh and each field. Does that statement hold?

## The idea

Yes. The 27 leaves of a mesh row have their records `OpLeafNear` with the distances
`opLeafEps` and the sizes `opLeafSize` (`opLeafNear_series`, `opLeafNear_moved`), and the two
pressure rows their records `OpPressNear` with the distance `2⁻⁴⁵`. What is left are two
inequalities between rational numbers. The distance of a velocity row from the exact row is
`RowExpr.err1` of its expression at these numbers, over `22²`: for each of the three
expressions it is at most `484 · 10⁻¹⁰`, so the rows are within `10⁻¹⁰`. The leaves have two
distances because a leaf moved up enters a row alone, with a factor `1` or `-1`, where `2⁻³⁶`
is enough, and a rounded series enters in a product, where its distance is multiplied by the
size of the other factors: it has `2⁻⁴³`. The crude bound of the entries, `2^222` times
`RowExpr.size`, is at most `2^244`, far less than the `2^300` that the check of the sizes asks
for. So `opRowsNear_of_leafRecords` gives `OpRowsNear` at every row, and
`even_residual_le_of_rowsNear` gives (4.77).

Why `10⁻¹⁰` is enough is proved in four earlier modules. Rows within `10⁻¹⁰` add at most
`4 · 10⁻¹⁶` to the sum over the mesh (`sum_opRowErr_le`, `RowBound.lean`). For each of the 18
fields the total of its stored values with the integer coefficients is at most
`1.25 · 10⁻¹⁵` (`opTotalAt_le`, `TotalCheck.lean`), and
`3.15 · 4 · 22³ · (1.25 · 10⁻¹⁵ + 4 · 10⁻¹⁶) ≤ (1.5 · 10⁻⁵)²` (`Final.lean`): the operator
part of each of the 18 residuals less the field of its stored table has norm at most
`1.5 · 10⁻⁵` over `ℝ³`. With that norm,
`3 · 86.733 · (1.5 · 10⁻⁵)² + 1.5 · 9.6397 · 10⁻⁸ = 2.03140275 · 10⁻⁷` is at most
`(4.54 · 10⁻⁴)² = 2.06116 · 10⁻⁷` (`even_residual_le_of_operator_le`,
`ExactCert/InverseResidualOutside/FinalUniform.lean`).

## Main results

One example (the November data). No hypothesis.

* `opLeafNear`: the record of each of the 27 leaves of every mesh row of every field.
* `err1_velExprOf_le`, `size_velExprOf_le`: the two inequalities between the numbers.
* `opRowsNear`: `OpRowsNear j i 10⁻¹⁰ 10⁻¹⁰` for the 18 fields and the 1411 mesh rows.
* `even_residual_le`: **the bound (4.77)**, `EvenResidualLe`.

## Relations

`opLeafNear_series` (`LeafRounded.lean`), `opLeafNear_moved`, `opPressNear_zero`,
`opPressNear_one` (`LeafMoved.lean`), `opLeafRow_of_le`, `opLeafEps_nonneg`,
`opLeafSize_nonneg` (`LeafFacts.lean`), `opRowsNear_of_leafRecords` (`RowNear.lean`),
`even_residual_le_of_rowsNear` (`RowBound.lean`), `err1_velExpr0`, `err1_velExpr1`, `err1_velExpr2`
(`Exact/InverseResidual/OperatorRowNear.lean`), `opLeafEps`, `opLeafSize` (`NodeDefs.lean`),
`EvenResidualLe` (`Exact/Candidates/FiniteRank.lean`). The kernel checks behind it: the 1411 rows of
the program (`RowsAll.lean`), the stored angular rows and their sizes (`LamRows.lean`,
`LamSizes.lean`), the weighted sums of the data (`StageSums.lean`, `StageSumsProfile.lean`),
the sum over the mesh (`TotalCheck.lean`), the weights (`WeightBounds.lean`).

## What stays open

Nothing for (4.77). The bound is for the mesh `1410` and the program of this family; it says
nothing about other data.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (betaNode)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The 27 leaves -/

/-- **The record of every leaf**: for each of the 27 leaves of the field `j` at the mesh row
`i`, the integers `opLeafRow i j l` are the leaf of the program, have its parity, lie within
`opLeafEps l` of the exact leaf, and have a sum of absolute values of at most `opLeafSize l`,
both over the grid of the leaf. -/
theorem opLeafNear (j : Fin 18) (i : Fin (1410 + 1)) {l : ℕ} (hl : l < 27) :
    OpLeafNear j i l (opLeafRow i j l) (opLeafEps l) (opLeafSize l) := by
  by_cases h : 3 ≤ l ∧ l ≤ 22
  · exact opLeafNear_series j i h.1 h.2
  · exact opLeafNear_moved j i (by omega)

/-! ### The two inequalities between the numbers -/

/-- **The distance of the three velocity rows**: `RowExpr.err1` of each of the three row
expressions at the distances `opLeafEps` and the sizes `opLeafSize` of the leaves is at most
`484 · 10⁻¹⁰`, so over `22²` it is at most `10⁻¹⁰`. An inequality between rational numbers. -/
theorem err1_velExprOf_le (k : Fin 3) :
    RowExpr.err1 opLeafEps opLeafSize opScalarErr opScalarSize (velExprOf 350 k) ≤
      484 / 10 ^ 10 := by
  fin_cases k
  · change RowExpr.err1 opLeafEps opLeafSize opScalarErr opScalarSize (velExpr0 350) ≤ _
    rw [err1_velExpr0]
    simp only [opSmulErr, opProdErr]
    norm_num [opLeafEps, opLeafSize, opLeafCap, opLeafScale, opScalarErr, opScalarSize]
  · change RowExpr.err1 opLeafEps opLeafSize opScalarErr opScalarSize (velExpr1 350) ≤ _
    rw [err1_velExpr1]
    simp only [opSmulErr, opProdErr, opProdCosErr]
    norm_num [opLeafEps, opLeafSize, opLeafCap, opLeafScale, opScalarErr, opScalarSize]
  · change RowExpr.err1 opLeafEps opLeafSize opScalarErr opScalarSize (velExpr2 350) ≤ _
    rw [err1_velExpr2]
    simp only [opSmulErr, opProdErr, opProdCosErr]
    norm_num [opLeafEps, opLeafSize, opLeafCap, opLeafScale, opScalarErr, opScalarSize]

/-- **The crude bound of the entries of the three velocity rows**: `2^222` times
`RowExpr.size` of each of the three row expressions at the sizes `opLeafSize` is at most
`2^300` (it is at most `2^244`). An inequality between rational numbers. -/
theorem size_velExprOf_le (k : Fin 3) :
    2 ^ 222 * RowExpr.size opLeafSize opScalarSize (velExprOf 350 k) ≤ ((2 ^ 300 : ℤ) : ℝ) := by
  have h300 : (2 : ℝ) ^ 244 ≤ ((2 ^ 300 : ℤ) : ℝ) := by
    rw [Int.cast_pow, Int.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  refine le_trans ?_ h300
  fin_cases k
  · change 2 ^ 222 * RowExpr.size opLeafSize opScalarSize (velExpr0 350) ≤ _
    simp only [velExpr0, prodE, widenE, RowExpr.size]
    norm_num [opLeafSize, opLeafCap, opLeafScale, opScalarSize]
  · change 2 ^ 222 * RowExpr.size opLeafSize opScalarSize (velExpr1 350) ≤ _
    simp only [velExpr1, prodE, prodCosE, widenE, RowExpr.size]
    norm_num [opLeafSize, opLeafCap, opLeafScale, opScalarSize]
  · change 2 ^ 222 * RowExpr.size opLeafSize opScalarSize (velExpr2 350) ≤ _
    simp only [velExpr2, prodE, prodCosE, widenE, RowExpr.size]
    norm_num [opLeafSize, opLeafCap, opLeafScale, opScalarSize]

/-! ### The rows, and (4.77) -/

/-- **The rows of the program are within `10⁻¹⁰` of the exact rows**, at every row of the mesh
`1410` and for every field: `OpRowsNear j i 10⁻¹⁰ 10⁻¹⁰`. The distance is the sum of absolute
values over the slots, for the integers over `22² · 2^222` (velocity rows) and `22 · 2^222`
(pressure rows). It comes from the records of the 27 leaves and of the two pressure rows and
the two inequalities between their numbers. -/
theorem opRowsNear (j : Fin 18) (i : Fin (1410 + 1)) :
    OpRowsNear j i (1 / 10 ^ 10) (1 / 10 ^ 10) :=
  opRowsNear_of_leafRecords j i (fun _ hl ↦ opLeafNear j i hl)
    (fun _ hl q ↦ opLeafRow_of_le i j hl q) (fun l _ ↦ opLeafEps_nonneg l)
    (fun l _ ↦ opLeafSize_nonneg l) err1_velExprOf_le (by norm_num) size_velExprOf_le
    (opPressNear_zero j i) (opPressNear_one j i) (by norm_num)

/-- **The bound (4.77)** of arXiv:2509.25116v3 (p. 43) for the November data, with no
hypothesis: `Θ_r^U ≤ 4.54 · 10⁻⁴`. In words: for every divergence-free `f ∈ L²(ℝ³)` in the
even axisymmetric class,
`|∑_j (λ̄_j^U)⁻¹ ⟨f, Q ψ̄_j^U⟩_Ω ⟨r_j^U, f⟩| ≤ 4.54 · 10⁻⁴ ‖f‖²`, where `r_j^U` are the 18
residuals of the solves (4.13) of the finite rank approximation (`EvenResidualLe`). It matters
because Lemma 3 (p. 33) takes the bound of `Θ_r` in this form
(`FiniteRank.Setting.abs_capture_sub_residual_le`). The step that this family proves is the
hypothesis of `even_residual_le_of_operator_le`: the operator part of each of the 18 residuals less
the field of its stored table has norm at most `1.5 · 10⁻⁵` over `ℝ³`. The proof: the row program of
the family evaluates the split form of that norm at 1411 mesh rows with integers (kernel checks),
and every integer row lies within `10⁻¹⁰` of the exact row (`opRowsNear`). -/
theorem even_residual_le : EvenResidualLe :=
  even_residual_le_of_rowsNear opRowsNear

end NavierStokes.Nonuniqueness.Exact.November
