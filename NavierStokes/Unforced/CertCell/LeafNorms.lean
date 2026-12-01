/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowProfileDefs
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# The norms of the label modes are the norms of their arrays of frame components

The coercive estimate is written with the modes `labelVel`, `labelGrad` and `labelHess`, while the
cell calculus works with arrays of frame components and its own curl.
`Breakdown.CertCell.CellCalculus.leafNorms_holds` shows that the squared norms agree at every point
with `r > 0`, for instance `cnormSq (labelGrad m ι G p) = sumSq (gradArray m ι G p)`. This is the
proposition `LeafNormsStatement`: five such identities, for the velocity, the gradient and its curl,
and the second derivative and its curl, valid for all fields.
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeaf` uses it.

## Motivation

The coercive estimate is written with the modes `labelVel`, `labelGrad`, `labelHess` of the
general theory, indexed by pairs and triples. The cell calculus works with the arrays
`velAt`, `gradAt`, `slopeAt`, with the indices of the second derivative in another order,
and with its own curl. The module checks that the squared norms agree, the proposition
`LeafNormsStatement`. It serves the potential stage of the assembly of the cell layer
(question `unforced`).

## The idea

The arrays are the same numbers with the indices arranged differently, so the sums of the
squares agree after reindexing. For the curl the two definitions use the sign of a
permutation and the alternating symbol, which are equal.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.leafNorms_holds`: the proposition
  `LeafNormsStatement`. For every `m`, label `ι`, fields `v`, `G`, `H` and point `p` with
  `p.1 > 0`: `cnormSq (labelVel m ι v p) = vecSq (velArray m ι v p)`,
  `cnormSq (labelGrad m ι G p) = sumSq (gradArray m ι G p)`,
  `cnormSq (curlOfGrad (labelGrad m ι G p)) = curlSq (gradArray m ι G p)`,
  `cnormSq (labelHess m ι H p) = slopeSq m ι H p` and
  `cnormSq (curlGradOfSecondDeriv (labelHess m ι H p)) = curlSlopeSq m ι H p`.

## Relations

The statement and the arrays are defined in
`NavierStokes.Unforced.CertCell.CellCalculusStatements`; the module imports
`NavierStokes.Unforced.CertCell.RowProfileDefs`. The theorem is used in
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeaf`.

The module uses the shared lemma `Breakdown.CellCert.permSign_eq_alternatingSymbol` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

Nothing: the identities hold for all fields.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

/-- The proposition `LeafNormsStatement`. For every `m`, label `ι`, fields `v`, `G`, `H` and point
`p` with `p.1 > 0`: `cnormSq (labelVel m ι v p) = vecSq (velArray m ι v p)`,
`cnormSq (labelGrad m ι G p) = sumSq (gradArray m ι G p)`, `cnormSq (curlOfGrad (labelGrad m ι G p))
= curlSq (gradArray m ι G p)`, `cnormSq (labelHess m ι H p) = slopeSq m ι H p` and `cnormSq
(curlGradOfSecondDeriv (labelHess m ι H p)) = curlSlopeSq m ι H p`. -/
theorem leafNorms_holds : LeafNormsStatement := by
  intro m ι v G H p _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [cnormSq, vecSq, velArray, velAt]
  · simp only [cnormSq, sumSq, gradArray, gradAt, Fintype.sum_prod_type]
  · simp only [cnormSq, curlSq, curlOfGrad, curlComp, gradArray, gradAt,
      CellCert.permSign_eq_alternatingSymbol]
  · simp only [cnormSq, slopeSq, slopeAt, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · simp only [cnormSq, curlSlopeSq, curlGradOfSecondDeriv, curlComp, slopeAt, Fintype.sum_prod_type,
      CellCert.permSign_eq_alternatingSymbol]

end CellCalculus

end CertCell

end Breakdown
