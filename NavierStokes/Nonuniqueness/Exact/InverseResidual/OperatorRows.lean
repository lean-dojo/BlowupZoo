/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.EvenResidual.TableRows
public import NavierStokes.Nonuniqueness.EvenResidual.SplitNodes

/-!
# The node values of the operator of an even field less a table as values of rows

## Motivation

The certificate of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the energy of
the operator part of a residual less a table field, which level 8 writes as a split form of
values at the nodes `β_i = iπ/(2 Nn)`, `θ_n = nπ/(2P)`. Of which coefficient rows in `θ` are
these node values the values, for every profile, every even field and every table of level 8's
intermediate class?

## The idea

At a fixed `β` every table of the operator is a finite trigonometric series in `θ`: a cosine
series for the radial component and sine series for the polar and the azimuthal component.
Level 8 writes the series of the velocity tables with the coefficient rows `evResidualRow0`,
`evResidualRow1`, `evResidualRow2` on the window `2L + 2K + 1`, and the series of the quotient
pressure tables with the rows `evPressRow0`, `evPressRow1` on the window `2L`. A table of the
intermediate class is a sum of products `cos (2mβ) Θ_{k,l}(θ)`, so at a fixed `β` it is the
series of the row `∑_l (∑_m c_{k m l} cos (2mβ)) Θ_{k,l}` on the window `2L`
(`tableLaurentRow`). Level 8 has the row of the operator less a table whose rows are given
(`EvenResidual.evVelRow`): the operator row less the table row moved to the window
`2L + 2K + 1`. So the node values of the split form are the values of these rows at `θ_n`.

## Main results

* `eval_intermediateTable_eq_laurentEval`, with `eval_intermediateTable_zero_eq`,
  `eval_intermediateTable_one_eq`, `eval_intermediateTable_two_eq` (scope: all coefficient arrays
  of the intermediate class, all `β`, `θ`): the component `k` of the table is the series of
  `tableLaurentRow c k β` on the window `2L`.
* `tableLaurentRow_shape`, `tableLaurentRow_parity`, `tableRows_of_eval_intermediateTable`
  (scope: all coefficient arrays whose angular length is the angular length `L` of the field,
  all tables at the degrees of the operator with the values of the intermediate table): the rows
  are level 8's `EvenResidual.TableRows` of the table.
* `evVelNodeVal_eq_laurentEval`, with `evVelNodeVal_zero_eq`, `evVelNodeVal_one_eq`,
  `evVelNodeVal_two_eq` (scope: all profiles, all even fields with a nonzero scale, all tables
  with rows, all grids): the velocity node values are the values of the rows
  `EvenResidual.evVelRow`.
* `evPressNodeVal_zero_eq`, `evPressNodeVal_one_eq`, `evPressNodeVal_two_eq` (scope: all even
  fields, all grids): the pressure node values are the values of `evPressRow0`, `evPressRow1`,
  and zero for the azimuthal component.
* `tabRow_eq_neg` (scope: all coefficient arrays): level 8's row of the negated table is minus
  the row of the table.

## Relations

Uses `FiniteRank.intermediateTable`, `eval_intermediateTable`
(`Profile/FiniteRank/IntermediateTable.lean`); `EvenResidual.tabTheta`, `laurentEval_tabTheta`
(`EvenResidual/TableRows.lean`); `EvenResidual.TableRows`, `evVelRow`,
`eval_fieldOperatorTrig_sub_eq` (`EvenResidual/NodeSums.lean`); `evVelNodeVal`,
`evPressNodeVal` (`EvenResidual/SplitNodes.lean`); `eval_fieldPressureQuotientTrig_zero_eq`,
`eval_fieldPressureQuotientTrig_one_eq`, `eval_fieldPressureQuotientTrig_two`
(`EvenResidual/PressureLaurent.lean`). Level 8's `EvenResidual.evExactX_eq`
(`EvenResidual/GramRows.lean`) is `evVelNodeVal_eq_laurentEval` for its own fields, profile and
negated table. `Exact/InverseResidual/OperatorRowForms.lean` uses the statements of this module.

## What stays open

The rows are real numbers. That a kernel program encloses them is not here. A table whose
angular length is larger than the angular length of the field is not covered: level 8's
`TableRows` asks for rows on the window `2L` of the field.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination
  intermediateTable eval_intermediateTable LaurentShape)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval
  laurentEval_rowCombination)
open NavierStokes.Nonuniqueness.Determinant (betaNode thetaNode)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The kind of the three components -/

/-- The radial component is a cosine series. -/
theorem evIsCos_zero : evIsCos 0 = true := rfl

/-- The polar component is a sine series. -/
theorem evIsCos_one : evIsCos 1 = false := rfl

/-- The azimuthal component is a sine series. -/
theorem evIsCos_two : evIsCos 2 = false := rfl

/-! ### The rows of a table of the intermediate class -/

section Table

variable {Kt L : ℕ} (c : Fin 3 → Fin (Kt + 1) → Fin L → ℝ)

/-- The coefficient row in `θ` of the component `k` of the table with the coefficients `c` at
`β`, on the window `2L`: the combination of the angular rows of `cos (2lθ)`, `sin (2lθ)`,
`sin ((2l+1)θ)` (for `k = 0, 1, 2`) with the first stage `∑_m c k m l cos (2mβ)`. -/
def tableLaurentRow (k : Fin 3) (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ ∑ m : Fin (Kt + 1), c k m l * Real.cos (2 * m * β)) (tabTheta L k)

/-- **A table of the intermediate class at a fixed `β` is the series of its row.** For every
component `k`, the value of `intermediateTable c k` at `(β, θ)` is the series of
`tableLaurentRow c k β` on the window `2L` at `θ`: a cosine series for `k = 0`, a sine series
for `k = 1, 2`. -/
theorem eval_intermediateTable_eq_laurentEval (k : Fin 3) (β θ : ℝ) :
    (intermediateTable c k).eval β θ =
      laurentEval (evIsCos k) (2 * L) (tableLaurentRow c k β) θ := by
  rw [eval_intermediateTable, tableLaurentRow, laurentEval_rowCombination, sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [laurentEval_tabTheta, sum_mul]

/-- The radial component of a table of the intermediate class at `(β, θ)` is the cosine series
of its row at `β`. -/
theorem eval_intermediateTable_zero_eq (β θ : ℝ) :
    (intermediateTable c 0).eval β θ = laurentCos (2 * L) (tableLaurentRow c 0 β) θ := by
  rw [eval_intermediateTable_eq_laurentEval c 0 β θ]
  simp only [evIsCos_zero, laurentEval, Bool.cond_true]

/-- The polar component of a table of the intermediate class at `(β, θ)` is the sine series of
its row at `β`. -/
theorem eval_intermediateTable_one_eq (β θ : ℝ) :
    (intermediateTable c 1).eval β θ = laurentSin (2 * L) (tableLaurentRow c 1 β) θ := by
  rw [eval_intermediateTable_eq_laurentEval c 1 β θ]
  simp only [evIsCos_one, laurentEval, Bool.cond_false]

/-- The azimuthal component of a table of the intermediate class at `(β, θ)` is the sine series
of its row at `β`. -/
theorem eval_intermediateTable_two_eq (β θ : ℝ) :
    (intermediateTable c 2).eval β θ = laurentSin (2 * L) (tableLaurentRow c 2 β) θ := by
  rw [eval_intermediateTable_eq_laurentEval c 2 β θ]
  simp only [evIsCos_two, laurentEval, Bool.cond_false]

/-- The row of a table is symmetric about the slot `2L` for the radial component and
antisymmetric for the polar and the azimuthal component. -/
theorem tableLaurentRow_shape (k : Fin 3) (β : ℝ) :
    LaurentShape (evIsCos k) (2 * L) (tableLaurentRow c k β) := by
  fin_cases k
  · exact FiniteRank.IsLaurentSymm.rowCombination (fun _ ↦ isLaurentSymm_cosLaurent _ _ _) _
  · exact FiniteRank.IsLaurentAnti.rowCombination (fun _ ↦ isLaurentAnti_sinLaurent _ _ _) _
  · exact FiniteRank.IsLaurentAnti.rowCombination (fun _ ↦ isLaurentAnti_sinLaurent _ _ _) _

/-- The row of a table has entries only at the slots of one parity: even slots for the radial
and the polar component, odd slots for the azimuthal component. -/
theorem tableLaurentRow_parity (k : Fin 3) (β : ℝ) :
    HasLaurentParity (tabParity k) (tableLaurentRow c k β) := by
  fin_cases k
  · exact FiniteRank.HasLaurentParity.rowCombination
      (fun _ ↦ hasLaurentParity_cosLaurent_of (by simp [tabParity]) _) _
  · exact FiniteRank.HasLaurentParity.rowCombination
      (fun _ ↦ hasLaurentParity_sinLaurent_of (by simp [tabParity]) _) _
  · exact FiniteRank.HasLaurentParity.rowCombination
      (fun _ ↦ hasLaurentParity_sinLaurent_of (by simp [tabParity]) _) _

/-- Level 8's row `EvenResidual.tabRow` of the negated table is minus the row of the table. -/
theorem tabRow_eq_neg (k : Fin 3) (β : ℝ) : tabRow c k β = -tableLaurentRow c k β := by
  funext i
  simp only [tabRow, tableLaurentRow, rowCombination, Pi.neg_apply, neg_mul, sum_neg_distrib]

/-- **The rows of a table with the values of a table of the intermediate class.** If a table
`p` at the degrees of the operator of a field of angular length `L` has, at every point, the
values of `intermediateTable c`, then the rows `tableLaurentRow c` are rows of `p` in the sense
of level 8: series on the window `2L` with the symmetries and the parities of the velocity
tables. -/
theorem tableRows_of_eval_intermediateTable {N M K : ℕ}
    {p : Fin 3 → TrigPoly2 (2 * N + 2 * M + 6) (2 * K + 2 * L + 1) ℝ}
    (hp : ∀ k β θ, (p k).eval β θ = (intermediateTable c k).eval β θ) :
    TableRows (N := N) (M := M) (K := K) (L := L) p (tableLaurentRow c) where
  eval_eq k β θ := by rw [hp, eval_intermediateTable_eq_laurentEval]
  shape k β := tableLaurentRow_shape c k β
  parity k β := tableLaurentRow_parity c k β

end Table

/-! ### The node values -/

section Nodes

variable {M L N K : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)
  {p : Fin 3 → TrigPoly2 (2 * N + 2 * M + 6) (2 * K + 2 * L + 1) ℝ}
  {pr : Fin 3 → ℝ → ℕ → ℝ}

/-- **The velocity node values are the values of the rows.** For a field with a nonzero scale
and a table `p` with the rows `pr`, the value at the node `(β_i, θ_n)` of the component `k` of
the velocity tables of the operator less `p` is the series at `θ_n` of the row
`evVelRow B A pr k β_i` on the window `2L + 2K + 1`: a cosine series for `k = 0`, a sine series
for `k = 1, 2`. -/
theorem evVelNodeVal_eq_laurentEval (hs : B.scale ≠ 0) (hp : TableRows p pr) (Nn P : ℕ)
    (n : Fin (P + 1)) (i : Fin (Nn + 1)) (k : Fin 3) :
    evVelNodeVal B A p Nn P n i k =
      laurentEval (evIsCos k) (2 * L + 2 * K + 1) (evVelRow B A pr k (betaNode Nn i))
        (thetaNode P n) := by
  unfold evVelNodeVal
  exact eval_fieldOperatorTrig_sub_eq B A hs hp k _ _

/-- The radial velocity node value is the cosine series of the radial row at the node. -/
theorem evVelNodeVal_zero_eq (hs : B.scale ≠ 0) (hp : TableRows p pr) (Nn P : ℕ)
    (n : Fin (P + 1)) (i : Fin (Nn + 1)) :
    evVelNodeVal B A p Nn P n i 0 =
      laurentCos (2 * L + 2 * K + 1) (evVelRow B A pr 0 (betaNode Nn i)) (thetaNode P n) := by
  rw [evVelNodeVal_eq_laurentEval B A hs hp Nn P n i 0]
  simp only [evIsCos_zero, laurentEval, Bool.cond_true]

/-- The polar velocity node value is the sine series of the polar row at the node. -/
theorem evVelNodeVal_one_eq (hs : B.scale ≠ 0) (hp : TableRows p pr) (Nn P : ℕ)
    (n : Fin (P + 1)) (i : Fin (Nn + 1)) :
    evVelNodeVal B A p Nn P n i 1 =
      laurentSin (2 * L + 2 * K + 1) (evVelRow B A pr 1 (betaNode Nn i)) (thetaNode P n) := by
  rw [evVelNodeVal_eq_laurentEval B A hs hp Nn P n i 1]
  simp only [evIsCos_one, laurentEval, Bool.cond_false]

/-- The azimuthal velocity node value is the sine series of the azimuthal row at the node. -/
theorem evVelNodeVal_two_eq (hs : B.scale ≠ 0) (hp : TableRows p pr) (Nn P : ℕ)
    (n : Fin (P + 1)) (i : Fin (Nn + 1)) :
    evVelNodeVal B A p Nn P n i 2 =
      laurentSin (2 * L + 2 * K + 1) (evVelRow B A pr 2 (betaNode Nn i)) (thetaNode P n) := by
  rw [evVelNodeVal_eq_laurentEval B A hs hp Nn P n i 2]
  simp only [evIsCos_two, laurentEval, Bool.cond_false]

/-- The radial pressure node value is the cosine series of `evPressRow0` at the node, on the
window `2L`. -/
theorem evPressNodeVal_zero_eq (Nn P : ℕ) (n : Fin (P + 1)) (i : Fin (Nn + 1)) :
    evPressNodeVal B Nn P n i 0 =
      laurentCos (2 * L) (evPressRow0 B (betaNode Nn i)) (thetaNode P n) := by
  unfold evPressNodeVal
  exact eval_fieldPressureQuotientTrig_zero_eq B le_rfl le_rfl _ _

/-- The polar pressure node value is the sine series of `evPressRow1` at the node, on the
window `2L`. -/
theorem evPressNodeVal_one_eq (Nn P : ℕ) (n : Fin (P + 1)) (i : Fin (Nn + 1)) :
    evPressNodeVal B Nn P n i 1 =
      laurentSin (2 * L) (evPressRow1 B (betaNode Nn i)) (thetaNode P n) := by
  unfold evPressNodeVal
  exact eval_fieldPressureQuotientTrig_one_eq B (Nat.le_add_right _ _) le_rfl _ _

/-- The azimuthal pressure node value is zero: the pressure does not depend on the azimuth. -/
theorem evPressNodeVal_two_eq (Nn P : ℕ) (n : Fin (P + 1)) (i : Fin (Nn + 1)) :
    evPressNodeVal B Nn P n i 2 = 0 := by
  unfold evPressNodeVal
  exact eval_fieldPressureQuotientTrig_two B _ _

end Nodes

end NavierStokes.Nonuniqueness.Exact.InverseResidual
