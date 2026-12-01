/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CertTerminalTest
public import NavierStokes.Unforced.CertCell.CertTreeLowerBound
public import NavierStokes.Unforced.CertCell.CertPivotCount
public import NavierStokes.Unforced.CertCell.CertSlackBound
public import NavierStokes.Unforced.CertCell.CertComplexSlackBound
public import NavierStokes.Unforced.CertCell.CertRealRestriction
public import NavierStokes.Unforced.CertCell.CertCoordinateSlack

/-!
# The tree certificate: composition of the lemmas on signed trees

The lemmas on signed trees are proved in separate modules, and here we compose them into the two
statements that the cell layer uses. `Breakdown.CertCell.Certificate.signedCertificateTerminal`
says: if `IsSignedTree T`, `PassesPivotCount T`, `Q v₀ ≤ 0` and `IsState Q v₀ z₀ L T.totalForm`,
then `0 ≤ Q x` for every `x`. `Breakdown.CertCell.Certificate.complexNodeRealBound` is the slack
bound of a Hermitian node, stated in the real variables of a coordinate realification.
`Breakdown.CertCell.stateEnclosureCertificateNonneg_holds` uses both.

## Motivation

The lemmas on signed trees are proved one per module. This module composes them into the two
statements that the cell layer uses: a signed tree that passes the pivot count certifies that
a function is nonnegative, and a complex node gives a real node inequality. It serves the
tree certificate of the cell layer (question `unforced`).

## The idea

For a signed tree the root form lies below the sum of the leaf forms. The pivot count gives a
subspace of dimension at least the number of slaved variables on which the root form is
positive. The terminal test then gives `Q ≥ 0` for every function `Q` that is at most zero at
the base point and has a state for the sum of the leaf forms. For a complex node, the
Hermitian slack bound is applied to `z = E y`, and the three identities on real restrictions,
columns and coordinate slacks rewrite each term in the real variables `y`.

## Main results

* **general lemma** `Breakdown.CertCell.Certificate.signedCertificateTerminal`: the proposition
  `SignedCertificateTerminal`: if `IsSignedTree T`, `PassesPivotCount T`, `Q v₀ ≤ 0` and
  `IsState Q v₀ z₀ L T.totalForm`, then `0 ≤ Q x` for every `x`.
* **general lemma** `Breakdown.CertCell.Certificate.complexNodeRealBound`: the proposition
  `ComplexNodeRealBound`: the slack bound of a Hermitian node, stated for the real matrices
  `t • realRestriction R.matrix M` and the real columns of a coordinate realification `R`.

A third theorem composes these two with the real slack bound; it is not listed.

## Relations

The proofs are `Breakdown.CertCell.Certificate.signedCertificateTerminal_of_parts` and
`Breakdown.CertCell.Certificate.complexNodeRealBound_of_parts`
(`NavierStokes.Unforced.CertCell.CertificateStatements`), applied to
`Breakdown.CertCell.Certificate.stateTerminalTest`,
`Breakdown.CertCell.Certificate.signedTreeLowerBound`,
`Breakdown.CertCell.Certificate.pivotCountPositive`,
`Breakdown.CertCell.Certificate.complexSignedSlackBound`,
`Breakdown.CertCell.Certificate.realRestrictionValue`,
`Breakdown.CertCell.Certificate.complexColumnSplit` and
`Breakdown.CertCell.Certificate.coordinateSlack`.
`Breakdown.CertCell.stateEnclosureCertificateNonneg_holds`
(`NavierStokes.Unforced.CertCell.CellLayerConclusion`) uses both results.

## What stays open

Nothing: the statements are proved for all trees and matrices. No tree of a certificate is in
the library.
-/

@[expose] public section

namespace Breakdown.CertCell.Certificate

/-- A signed tree that passes the pivot count certifies that a function is nonnegative. This is
`SignedCertificateTerminal`: if `IsSignedTree T`, `PassesPivotCount T`, `Q v₀ ≤ 0` and
`IsState Q v₀ z₀ L T.totalForm`, then `0 ≤ Q x` for every `x`. The proof is
`signedCertificateTerminal_of_parts` applied to `stateTerminalTest`, `signedTreeLowerBound` and
`pivotCountPositive`. -/
theorem signedCertificateTerminal : SignedCertificateTerminal :=
  signedCertificateTerminal_of_parts stateTerminalTest signedTreeLowerBound pivotCountPositive

/-- The slack bound of a Hermitian node holds in the real variables of a coordinate realification.
This is `ComplexNodeRealBound`: for Hermitian `M`, `S`, a factor `t ≥ 0`, positive weights and
`IsCoordinateOn R pivot`, the weighted row sums of `complexSlackRemainder` give the node inequality
for the real matrices `t • realRestriction R.matrix M` and the real columns
`realColumns R.matrix t Fm`. The proof is `complexNodeRealBound_of_parts` applied to
`complexSignedSlackBound`, `realRestrictionValue`, `complexColumnSplit` and `coordinateSlack`. -/
theorem complexNodeRealBound : ComplexNodeRealBound :=
  complexNodeRealBound_of_parts complexSignedSlackBound realRestrictionValue complexColumnSplit
    coordinateSlack

end Breakdown.CertCell.Certificate
