/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Instance
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Program
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Chain
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RadRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PolRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SwRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PrRows

/-!
# The node variables and the hints of the tests of the frame matrix of `∇Ū`

## Motivation

Which numbers do the tests of the outer bound of (4.71) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 42) read at a row of the mesh, and against which bounds?

## The idea

The node variables of the row `j` are those of the residual certificate of the November
profile: the words of `sin β_j`, `cos β_j`, `sin θ_n`, `cos θ_n` and the slots `n` of the factor
rows of its program, at `β_j = j π / 2820` and `θ_n = n π / 2820`. The test of a row compares the
second differences of the six entries across the rows `j - 1`, `j`, `j + 1` and along the row
with stored bounds. For `j ≥ 869`, where the radius `22 tan β_j` is at least
`31.97`, it also runs Sylvester's criterion for `E + T I` at every node. All numbers are on the
scale `2 s 2^430 = 44 · 2^430`. The bounds come from a float model of the entries and are
not trusted: the kernel runs every test.

## Main results

Definitions, and two lemmas that give `rowTest j` from a test on stored numbers (one example,
the November profile).

* `rowVars`, `rowPack`: the node variables of a row and its six rows of entries in one number.
* `secondBetaBound`, `secondThetaBound`, `lowerShift`: the hints.
* `innerTest`, `outerTest`, `rowTest`: the tests of a row with its two neighbours.
* `rowTest_of_inner`, `rowTest_of_outer`: `rowTest j` from a test on stored numbers.

## Relations

The tests are `rowGuard`, `rowSecondBeta`, `rowSecondTheta` and `rowLower` of
`Exact/Compensation/GradientPrograms.lean`, on the rows of `entryPack`. The node variables are
`ThetaTables.chainNodeVars` of the tables `Residual.tables` with the data rows of the profile
(`ExactCert/Residual/`). The `Entries` modules of this folder store the numbers `rowPack j`, the
`Tests` modules run the tests on them, `Outer.lean` says what passing tests prove, and
`Final.lean` applies it.

## What stays open

Nothing about the profile is proved here.

Written by `Computation/Exact/generate-strain-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Residual CAS.Numerics

/-- The node variables of the row `j` of the mesh: for the node `n` and the index `v`, the pair of
the residual program of the November profile. -/
def rowVars (j : ℕ) : ℕ → ℕ → ℕ × ℕ :=
  tables.chainNodeVars 1410 700 trigTableLiteral1410 profileRad profilePol profileSw profilePr j

/-- The bounds of the second differences across the rows of the six entries, on the scale
`44 · 2^430`: multiples of `2^366`. -/
def secondBetaBound (e : ℕ) : ℕ :=
  Nat.mul (cond (Nat.blt e 3)
    (cond (Nat.blt e 1) 6225549715831868193
      (cond (Nat.blt e 2) 2646426189333571055
        210396966651575957))
    (cond (Nat.blt e 4) 6267480313202172600
      (cond (Nat.blt e 5) 210813363116780573
        330012263558941083))) (Nat.pow 2 366)

/-- The bounds of the second differences along a row of the six entries, on the scale
`44 · 2^430`: multiples of `2^366`. -/
def secondThetaBound (e : ℕ) : ℕ :=
  Nat.mul (cond (Nat.blt e 3)
    (cond (Nat.blt e 1) 1691383551586566857
      (cond (Nat.blt e 2) 2421402593485670182
        126878522317211497))
    (cond (Nat.blt e 4) 1578718261164640146
      (cond (Nat.blt e 5) 929165630686339981
        229488469331904448))) (Nat.pow 2 366)

/-- The shift of the lower test: `173 / 1000` on the scale `44 · 2^430`,
rounded down. -/
def lowerShift : ℕ :=
  Nat.div (Nat.mul 7612 (Nat.pow 2 430)) 1000

/-- The six rows of entries of the row `j` of the mesh, side by side in one number: the entry
`e` at the 1411 nodes of the row is the slot `e` of width `512 · 1411`. -/
def rowPack (j : ℕ) : ℕ := entryPack 1410 (rowVars j)

/-- The guard of a row and the tests of its second differences, on the numbers `J` of the row
and `A`, `C` of its two neighbours. -/
def innerTest (A J C : ℕ) : Bool :=
  rowGuard 1410 (packRow 1410 J) &&
    rowSecondBeta 1410 secondBetaBound (packRow 1410 A) (packRow 1410 J) (packRow 1410 C) &&
    rowSecondTheta 1410 secondThetaBound evenAtAxis evenAtEquator (packRow 1410 J)

/-- The guard, the tests of the second differences and the lower tests of a row, on the numbers
`J` of the row and `A`, `C` of its two neighbours. -/
def outerTest (A J C : ℕ) : Bool :=
  innerTest A J C && rowLower 1410 lowerShift (packRow 1410 J)

/-- The neighbour below the row `j`: the row `j - 1`, and the row `1` for `j = 0`, by the
reflection at `β = 0`. -/
def prevRow (j : ℕ) : ℕ := cond (Nat.beq j 0) 1 (Nat.sub j 1)

/-- The neighbour above the row `j`: the row `j + 1`, and the row `1409` for `j = 1410`, by the
reflection at `β = π/2`. -/
def nextRow (j : ℕ) : ℕ := cond (Nat.beq j 1410) 1409 (Nat.add j 1)

/-- The test of the row `j`: the guard and the second differences, and for `j ≥ 869`
the lower tests. -/
def rowTest (j : ℕ) : Bool :=
  cond (Nat.ble 869 j)
    (outerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)))
    (innerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)))

/-- The test of a row `j < 869` from the test on stored numbers `A`, `J`, `C` that are
the numbers of the rows `a = prevRow j`, `j`, `c = nextRow j`. -/
theorem rowTest_of_inner {j a c A J C : ℕ} (hj : Nat.ble 869 j = false)
    (ha : prevRow j = a) (hc : nextRow j = c) (hA : rowPack a = A) (hJ : rowPack j = J)
    (hC : rowPack c = C) (h : innerTest A J C = true) : rowTest j = true := by
  subst hA hJ hC ha hc
  exact ((congrArg (fun b ↦ cond b
    (outerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)))
    (innerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)))) hj).trans
      Bool.cond_false).trans h

/-- The test of a row `j ≥ 869` from the test on stored numbers `A`, `J`, `C` that are
the numbers of the rows `a = prevRow j`, `j`, `c = nextRow j`. -/
theorem rowTest_of_outer {j a c A J C : ℕ} (hj : Nat.ble 869 j = true)
    (ha : prevRow j = a) (hc : nextRow j = c) (hA : rowPack a = A) (hJ : rowPack j = J)
    (hC : rowPack c = C) (h : outerTest A J C = true) : rowTest j = true := by
  subst hA hJ hC ha hc
  exact ((congrArg (fun b ↦ cond b
    (outerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)))
    (innerTest (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j)))) hj).trans
      Bool.cond_true).trans h

end NavierStokes.Nonuniqueness.Exact.November.Strain
