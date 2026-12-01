/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.PeriodNodeCheck

/-!
# What a passing test of a node of a period says

## Motivation

The test `periodNodeCheck` of a node is one Boolean made of eleven. A kernel proves that it is
`true`. Which statements about the two records and the forms of the rows does that give?

## The idea

The Boolean is a conjunction, and each part is a decision of a statement: the checks of the
leaves and of the derivative stages of both records, the caps of the three triples of rows,
and the four comparisons of forms. The lower bound of the form of the sum rows sits behind a
disjunction with `0 ≤ U`, so it comes out as an implication from `U < 0`.

## Main results

* `periodNodeCheck_spec` (scope: all records, windows, caps, integers and nodes): the eleven
  parts of a passing test.

## Relations

`periodNodeCheck`, `sumRow`, `rowCaps` (`PeriodNodeCheck.lean`). The checks of the leaves give
the rows near the rows of the tables (`SolveRowsSound.lean`), and the bounds of the forms are
the hypothesis `hf` of `integral_norm_sq_le_sum_nodeUpper` (`PeriodNorm.lean`).

## What stays open

Nothing is said here about what the checks of the leaves give.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.OddPrograms
open NavierStokes.Nonuniqueness.Exact.RowPairing

/-- **The parts of a passing test of a node.** If `periodNodeCheck` is `true` at the node `a`,
then both records pass the check of their leaves and the guards of their derivative stages, the
three triples of rows pass their caps, the form of the sum rows is at most `thi`, and at least
`tlo` if `U < 0`, and the forms of the adjoint rows and of the Laplacian rows are at most `ahi`
and `lhi`. -/
theorem periodNodeCheck_spec {KE KW : RowKernel} {Mo : OperatorKernel}
    {T gD capD capM capA capL capB : ℕ} {U tlo thi ahi lhi : ℤ} {a : ℕ}
    (h : periodNodeCheck KE KW Mo T gD capD capM capA capL capB U tlo thi ahi lhi a = true) :
    (KE.solveLeafCheck capD capM a = true ∧ KE.derivGuards gD a = true) ∧
      (KW.solveLeafCheck capD capM a = true ∧ KW.derivGuards gD a = true) ∧
      (rowCaps KE (KE.adjointRow a 0) capA = true ∧ rowCaps KE (KE.laplaceRow a 0) capL = true ∧
        rowCaps KW (KW.stokesRow a 0) capB = true) ∧
      ((U < 0 → tlo ≤ pairForm Mo T T (sumRow KE KW a) (sumRow KE KW a)) ∧
        pairForm Mo T T (sumRow KE KW a) (sumRow KE KW a) ≤ thi) ∧
      pairForm Mo T T (KE.adjointRow a 0) (KE.adjointRow a 0) ≤ ahi ∧
      pairForm Mo T T (KE.laplaceRow a 0) (KE.laplaceRow a 0) ≤ lhi := by
  simp only [periodNodeCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hE, hEd⟩, hW⟩, hWd⟩, hA⟩, hL⟩, hB⟩, hlo⟩, hhi⟩, ha⟩, hl⟩ := h
  exact ⟨⟨hE, hEd⟩, ⟨hW, hWd⟩, ⟨hA, hL, hB⟩,
    ⟨fun hU ↦ hlo.resolve_left (not_le.mpr hU), hhi⟩, ha, hl⟩

end NavierStokes.Nonuniqueness.Exact.AuxSolve
