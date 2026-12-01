/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.RemainderWeights
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRowsChecks

/-!
# The tests of the remainder of the ball rule for the columns, on stored numbers

## Motivation

The remainder of the radial rule of the ball family of (4.78) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is bounded through five facts about the sum over the 25 columns
of the band lists of their tables (`OddBall.columnBandSum`): its masses are not negative, two
tests of the part "table times table" at the orders `1` and `64` (`OddBall.tableTableOk`),
and two tests of the band sums against the weights of the modes (`OddBall.mixedSumOk`). The
band lists are rational programs on the stored masses, and as tests of the kernel on these
programs the facts did not end. Do the five facts hold, and how does a kernel decide them?

## The idea

They hold. The band list of the residual table of an inverse field is equal to the list of
the quotients of two stored rows, its numerators and its denominators
(`TableBandRows‹j›.lean`: the kernel walked each list once). The band list of the weighted
velocity table of the eigenfunction is read from a stored row already. So the list of a
column and the sum over the columns are equal to lists of stored numbers
(`columnBandList_eq`, `columnBandSum_eq`), with no rounding, and after this rewriting each of
the five facts is a closed comparison of rational numbers that the kernel evaluates on
stored numbers.

## Main results

For the November data (one example: the 25 columns of the odd residual).

* `residualTableCaps_eq_slotQuotients`: the band list of the residual table of the inverse
  field `j`, component `k`, is the list of the quotients of the stored rows `tableBandNums j`,
  `tableBandDens j`.
* `columnBandRowList`, `columnBandRowSum`, `columnBandList_eq`, `columnBandSum_eq`: the band
  list of a column and the sum over the columns, as lists of stored numbers.
* `columnBandSum_nonneg`: every mass of `columnBandSum i` is nonnegative.
* `tableTableOk_one`, `tableTableOk_high`: `tableTableOk 1 (144251 · 10^5)` and
  `tableTableOk 64 (328749 · 10^122)` hold.
* `mixedSumOk_one`, `mixedSumOk_high`: `mixedSumOk weightBoundsOne 11868865` and
  `mixedSumOk weightBoundsHigh (7 · 10^122)` hold.

## Relations

`OddBall.columnBandList`, `columnBandSum` (`ExactCert/OddBall/ColumnBudgets.lean`),
`tableTableOk`, `mixedSumOk`, `bandBoundSum` (`ExactCert/OddBall/RemainderNumbers.lean`),
`weightBoundsOne`, `weightBoundsHigh` (`ExactCert/OddBall/RemainderWeights.lean`): the five
facts are the hypotheses `hT`, `hL`, `hK` of `OddBall.columnRadialBound_one_le` and
`columnRadialBound_64_le`. Of the other hypotheses, `hW` is `weightsOk_one`, `weightsOk_high`,
and `hlen` follows from `length_columnBandSum_le` (`RemainderWeights.lean`), since both lists
of bounds have 34 entries; `hK0` is `0 ≤ K` for the two numbers. `tableBandRows_check`
(`TableBandRowsChecks.lean`), `eq_slotQuotients_of_slotQuotientsCheck`, `slotQuotients`
(`Upstream/SymLean/Numerics/SlotQuotients.lean`), `seriesCaps`
(`Exact/OddPrograms/BandMass.lean`), `residualTableCaps` (`TableBudgetRows.lean`).

The definitions that the five facts are about are in the namespace `OddBall`, in the folder
of the ball family; this module is in the folder and the namespace of the row program,
`OddPrograms`, because the stored rows are there. So a module of the ball family names the
facts `OddPrograms.tableTableOk_one` and so on.

## What stays open

The remainder itself (`hη`) and the bound (4.78) are not stated here and not proved by this
module. The remainder is a statement of the ball family: it follows from these facts with
`columnRadialBound_one_le` and `columnRadialBound_64_le`
(`OddBall.panelRemainder_columnRadialBound_le_ruleRemainder`,
`ExactCert/OddBall/RemainderBound.lean`). (4.78), which needs in addition the kernel checks of
the nodes of the family and of the mesh `2008`, is `OddMatrix.residual_le`
(`ExactCert/OddMatrix/OddFamilyBounds.lean`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.OddBall (columnBandList columnBandSum tableTableOk
  mixedSumOk weightBoundsOne weightBoundsHigh)

/-! ### The lists of the columns as lists of stored numbers -/

/-- **The band list of the residual table of the inverse field `j` is a list of stored
numbers**: for every component `k`, `residualTableCaps 191 (seriesMasses j) k` is the list of
the quotients of the slots `34 k` to `34 k + 33` of the rows `tableBandNums j` and
`tableBandDens j`. -/
theorem residualTableCaps_eq_slotQuotients (j : Fin 25) (k : Fin 3) :
    residualTableCaps 191 (seriesMasses j) k =
      slotQuotients 512 (tableBandNums j) (tableBandDens j) (34 * (k : ℕ)) 34 :=
  eq_slotQuotients_of_slotQuotientsCheck (tableBandRows_check j j.isLt) k.isLt

/-- The band list of the component `i` of the table of the column `j`, from stored numbers:
the quotients of the stored rows of the residual table of the inverse field `j` plus `21`
times the stored list of the weighted velocity table of the eigenfunction. -/
def columnBandRowList (j : Fin 25) (i : Fin 3) : List ℚ :=
  bandAdd (slotQuotients 512 (tableBandNums j) (tableBandDens j) (34 * (i : ℕ)) 34)
    ((seriesCaps 11 207 eigenSeriesMasses (21 + (i : ℕ))).map fun b ↦ 21 * b)

/-- The band list of a column is its list of stored numbers. -/
theorem columnBandList_eq (j : Fin 25) (i : Fin 3) :
    columnBandList j i = columnBandRowList j i := by
  rw [columnBandList, columnBandRowList, residualTableCaps_eq_slotQuotients]

/-- The entrywise sum over the 25 columns of their lists of stored numbers. -/
def columnBandRowSum (i : Fin 3) : List ℚ :=
  (List.finRange 25).foldr (fun c acc ↦ bandAdd (columnBandRowList c i) acc) []

/-- **The sum of the band lists of the columns is a list of stored numbers**:
`columnBandSum i = columnBandRowSum i` for every component. -/
theorem columnBandSum_eq (i : Fin 3) : columnBandSum i = columnBandRowSum i := by
  unfold columnBandSum columnBandRowSum
  simp only [columnBandList_eq]

/-! ### The five facts -/

/-- Every mass of the three lists of stored numbers is nonnegative, as a test that returns
`true`: a kernel check. -/
theorem columnBandRowSum_all_nonneg :
    ((List.finRange 3).all fun i ↦ (columnBandRowSum i).all fun a ↦ decide (0 ≤ a)) = true := by
  cega

/-- **The masses of the sum of the band lists of the columns are nonnegative**: the hypothesis
`hL` of the bounds of the remainder. -/
theorem columnBandSum_nonneg : ∀ i, ∀ a ∈ columnBandSum i, 0 ≤ a := by
  intro i a ha
  rw [columnBandSum_eq] at ha
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp columnBandRowSum_all_nonneg i (List.mem_finRange i)) a ha)

/-- **The test of the part "table times table" at the order `1`**: the sum over the three
components of the moments of order `1` of the products of `columnBandSum` with itself is at
most `144251 · 10^5`. A kernel evaluation on the stored numbers. -/
theorem tableTableOk_one : tableTableOk 1 (144251 * 10 ^ 5) = true := by
  refine decide_eq_true ?_
  simp only [columnBandSum_eq]
  rw [Fin.sum_univ_three]
  cega

/-- **The test of the part "table times table" at the order `64`**: the sum over the three
components of the moments of order `64` of the products of `columnBandSum` with itself is at
most `328749 · 10^122`. A kernel evaluation on the stored numbers. -/
theorem tableTableOk_high : tableTableOk 64 (328749 * 10 ^ 122) = true := by
  refine decide_eq_true ?_
  simp only [columnBandSum_eq]
  rw [Fin.sum_univ_three]
  cega

/-- **The test of the band sums against the weights of the modes at the order `1`**: the sum
over the three components of `bandBoundSum (columnBandSum i) weightBoundsOne` is at most
`11868865`. A kernel evaluation on the stored numbers. -/
theorem mixedSumOk_one : mixedSumOk weightBoundsOne 11868865 = true := by
  refine decide_eq_true ?_
  simp only [columnBandSum_eq]
  rw [Fin.sum_univ_three]
  cega

/-- **The test of the band sums against the weights of the modes at the order `64`**: the sum
over the three components of `bandBoundSum (columnBandSum i) weightBoundsHigh` is at most
`7 · 10^122`. A kernel evaluation on the stored numbers. -/
theorem mixedSumOk_high : mixedSumOk weightBoundsHigh (7 * 10 ^ 122) = true := by
  refine decide_eq_true ?_
  simp only [columnBandSum_eq]
  rw [Fin.sum_univ_three]
  cega

end NavierStokes.Nonuniqueness.Exact.OddPrograms
