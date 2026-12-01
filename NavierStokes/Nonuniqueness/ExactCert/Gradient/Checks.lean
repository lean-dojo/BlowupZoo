/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Data
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.ThetaWide
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientTraceChecks

/-!
# The node test of the gradient of a November even inverse field on one row

## Motivation

(4.86) of arXiv:2509.25116v3 (p. 43) bounds the gradients of the 18 fields `φ_j^U` in the
supremum norm. Which finite test does the kernel run on a row of the grid?

## The idea

Level 8 has the test for fields of this layout: at the nodes of one row in `β` it forms the ten
factor rows of the gradient matrix from the data rows of the field, assembles the `3 × 3` node
matrices in integers and compares the sum of their nine squared entries with a target. Here the
test runs on the data rows of the November fields, which the certificate of (4.85) has checked
against the stored words. The row is `β = a π / 2820`, read from the trigonometric table of
mesh `1410`, and the nodes are all `θ = b π / 1224`, `b ≤ 612`.

## Main results

Definitions only (one example, the November data), so that the modules that run the tests do
not depend on any proof.

* `rowCheck j σ a`: the test of field `j` on the row `a` with the target `σ`.
* `fieldRowCheck j a`: the test of the `a`-th tested row of field `j`, the row `stride j * a`,
  with the target `sigma j`.

## Relations

The test is `FiniteRank.gradientTraceNodesCheck` for one field, with the factor rows
`FiniteRank.gradientFactorRow`, the data rows `Interaction.rad`, `pol`, `sw` of
`ExactCert/Interaction`, the wide angular rows `FiniteRank.EvenSup.thetaWideStored` of level 8
and the table `Residual.trigTableLiteral1410` of `ExactCert/Residual`. Level 8 runs the same
test on its 19 combined fields at once (`FiniteRank.EvenGrad.traceRowCheck`); here each field
is tested alone, because (4.86) adds the suprema of the fields. `Sound.lean` says what a
passing test proves.

## What stays open

Nothing is proved in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Gradient

open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.EvenSup
open NavierStokes.SpectralProfile (trigTableLiteral612)

/-- The node tests of the even inverse field `j` on the row `β = a π / 2820`, at the 613 nodes
`θ = b π / 1224`: the sum of the nine squared entries of each node matrix is at most `σ ^ 2`.
The slots have 186 and 300 bits, the data are on the grid `2^-103`, and the factor values are
read with the shift `187 = 103 + 82 + 2`. -/
def rowCheck (j σ a : ℕ) : Bool :=
  gradientTraceNodesCheck 300 187 0 trigTableLiteral612
    (fun _ ↦ gradientFactorRow 1410 300 150 Residual.trigTableLiteral1410 a 186 300 612
      (Interaction.rad j) (Interaction.pol j) (Interaction.sw j) thetaWideStored) 1 1 613 σ

/-- The node tests of the `a`-th tested row of field `j`: the row `stride j * a` of the mesh
`1410`, with the target `sigma j`. -/
def fieldRowCheck (j a : ℕ) : Bool := rowCheck j (sigma j) (stride j * a)

end NavierStokes.Nonuniqueness.Exact.Gradient
