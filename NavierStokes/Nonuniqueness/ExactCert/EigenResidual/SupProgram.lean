/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Instance
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.ProgramCheck
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenRadRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPolRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenSwRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPrRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenA0Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenB0Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008Data
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Instance
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RadRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PolRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SwRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PrRows

/-!
# The node test of the size of the stored eigenfunction

## Motivation

(4.68) of arXiv:2509.25116v3 (p. 42) bounds the eigenfunction at every point. The certificate
bounds the stored field at the 2009 by 1411 nodes of the grid of the (4.66) certificate. Which
test on the variables of the row program bounds the squared size of the field at the nodes of a
row?

## The idea

At the point `r = 22 tan β` the squared size of the field is the sum of the squares of
`cos β (f cos θ + V₀)`, `cos β (g sin θ + V₁)` and `cos β V₂`, where `V₀`, `V₁`, `V₂` are the
tables of the columns `l ≥ 1` and of the swirl and `f`, `g` the numbers of column 0. The mass
rule of the (4.66) certificate squares `sin β ((f / cos β) cos θ + V₀ / cos β)` and its two
companions on pairs (`massSq`). The first expression is the second one with other node
variables: `cos β` for `sin β`, `f` for `f / cos β`, `V₀` for `V₀ / cos β`, and so on. So the
test reads the program variables through the index map `supIndex` and uses `massSq` as it is.
The variables of a pair have the same scales before and after the map, so the integer is the
squared size at the scale `2^612`. The test compares it with one threshold at every node of a
row.

## Main results

* `supIndex` (definition): the index map `0 ↦ 1`, `48 ↦ 40`, `37 ↦ 14`, `49 ↦ 43`, `38 ↦ 22`,
  `39 ↦ 29`, the identity elsewhere.
* `supSq`, `supRowCheck` (definitions, for all node variables and every number of panels): the
  integer squared size at a node and the test of a row against a threshold.
* `supThreshold`, `supRowCheckAt` (one example, the November eigenfunction): the threshold
  `⌊9 · 2^612 / 10^4⌋`, which stands for `|v|² ≤ 9 / 10^4`, and the test of the row `j ≤ 2008`.

## Relations

`massSq` and `eigenNodeVars` are those of `EigenResidual.RowCheck`, `eigenFactorRows` that of
`EigenResidual.ProgramCheck`, and the arguments of `supRowCheckAt` are those of
`eigenRowCheckAt` (`EigenResidual.RowBounds`). The modules `SupRows*` run the test in the
kernel, and `EigenResidual.SupNode` proves what a passing test gives. Level 8 has a test of
this kind for its even fields (`Profile/FiniteRank/EvenSup/RowCheck.lean`).

## What stays open

Nothing is proved here. The module has definitions only, so that a change of a proof about the
test does not rebuild the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The index map from the variables of the weighted velocity of the mass rule to those of
`cos β` times the velocity: the word of `sin β` (`0`) becomes the word of `cos β` (`1`), the
numbers `f / cos β`, `g / cos β` of column 0 (`48`, `49`) become `f`, `g` (`40`, `43`), and the
three quotients by `cos β` of the later tables (`37`, `38`, `39`) become the tables (`14`, `22`,
`29`). Every other index stays. -/
def supIndex (v : ℕ) : ℕ :=
  cond (Nat.beq v 0) 1 (cond (Nat.beq v 48) 40 (cond (Nat.beq v 37) 14
    (cond (Nat.beq v 49) 43 (cond (Nat.beq v 38) 22 (cond (Nat.beq v 39) 29 v)))))

/-- The squared size of the field at a node on pairs: `massSq` on the node variables read
through `supIndex`, the sum of the squares of `cos β (f cos θ + V₀)`, `cos β (g sin θ + V₁)`
and `cos β V₂` at the scale `2^612`. -/
def supSq (x : ℕ → ℕ × ℕ) : ℕ := massSq false fun v ↦ x (supIndex v)

/-- The test of a row: at each of the nodes `n ≤ P` the integer squared size `supSq (x n)` is at
most `G`. -/
def supRowCheck (P : ℕ) (x : ℕ → ℕ → ℕ × ℕ) (G : ℕ) : Bool :=
  natAll (P + 1) fun n ↦ Nat.ble (supSq (x n)) G

/-- The threshold of the node test of the November eigenfunction: `⌊9 · 2^612 / 10^4⌋`, so that
a passing test says `|v|² ≤ 9 / 10^4` for the program values. -/
def supThreshold : ℕ := Nat.div (Nat.mul 9 (Nat.pow 2 612)) (Nat.pow 10 4)

/-- The node test of the stored November eigenfunction at the row `j`: the squared size of the
program values is at most `supThreshold` at the 1411 nodes of the row. The node variables are
those of `eigenRowCheckAt j`. -/
def supRowCheckAt (j : ℕ) : Bool :=
  supRowCheck 1410
    (eigenNodeVars (betaWord 2008 trigTableLiteral2008 1 1 j)
      (betaWord 2008 trigTableLiteral2008 0 1 j) (betaWord 1410 tables.lit 1 1)
      (betaWord 1410 tables.lit 0 1)
      (eigenFactorRows tables oddTables 2008 700 300 trigTableLiteral2008 profileRad
        profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr j)
      (firstScalar 2008 300 trigTableLiteral2008 eigenA0 eigenB0 j))
    supThreshold

end NavierStokes.Nonuniqueness.Exact.EigenResidual
