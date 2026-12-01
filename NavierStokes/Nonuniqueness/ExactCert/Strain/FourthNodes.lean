/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientFourth

/-!
# The tests of the fourth differences of the rows of the mesh

## Motivation

The bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) inside the ball uses the
second differences of the six entries of the symmetric part of the frame matrix of `∇Ū` at the
corners of a cell as their second derivatives on the cell. The error holds fourth derivatives.
Which tests on the stored rows bound the fourth differences at every node?

## The idea

For the row `j` the kernel reads the stored numbers of the rows `j - 2, …, j + 2` and compares,
at every node and for every entry, the fourth difference across the five rows, the fourth
difference along the row `j`, and the mixed difference on the rows `j - 1`, `j`, `j + 1` with a
bound. Beyond the first and the last row of the mesh the row is the reflected one: all six
entries are even in `β` about `0` and `π/2`. The bounds are multiples of `2^366` on the scale
`44 · 2^430` of the slots, from a float model of the entries with a slack; the kernel checks
them.

## Main results

Definitions and one transfer lemma (one example, the November profile).

* `fourthBetaBound`, `fourthThetaBound`, `mixedBound`: the bounds for the six entries.
* `prevRow2`, `nextRow2`: the rows two below and two above, with the reflections.
* `fourthInner`, `fourthTest`: the three tests of a row on five numbers, and on the rows of the
  mesh.
* `fourthTest_of`: the test of a row from the test on the stored numbers.

## Relations

`rowFourthBeta`, `rowFourthTheta`, `rowMixed` of `Compensation/GradientFourth.lean`; `rowPack`,
`prevRow`, `nextRow` of `Strain/Nodes.lean`. The modules `Fourth000`, … run the tests,
`FourthRows.lean` joins them, `Strain/Fourth.lean` says what they prove at the nodes and
`Strain/Model.lean` on the plane.

## What stays open

Nothing here: the tests are run in the modules `Fourth000`, ….

Written by `Computation/Exact/generate-strain-inner.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open NavierStokes.SpectralProfile CAS.Numerics

/-- The bounds of the fourth differences across the rows of the six entries, on the scale
`44 · 2^430`: multiples of `2^366`. -/
def fourthBetaBound (e : ℕ) : ℕ :=
  Nat.mul (cond (Nat.blt e 3)
    (cond (Nat.blt e 1) 45086084986254099
      (cond (Nat.blt e 2) 37232021009594975
        5195072839953456))
    (cond (Nat.blt e 4) 45474732073337587
      (cond (Nat.blt e 5) 1322438932006684
        1020918144490448))) (Nat.pow 2 366)

/-- The bounds of the fourth differences along a row of the six entries, on the scale
`44 · 2^430`: multiples of `2^366`. -/
def fourthThetaBound (e : ℕ) : ℕ :=
  Nat.mul (cond (Nat.blt e 3)
    (cond (Nat.blt e 1) 1908336044047565
      (cond (Nat.blt e 2) 6088169713314628
        523528075916649))
    (cond (Nat.blt e 4) 1809840826350400
      (cond (Nat.blt e 5) 3551033907062285
        298243209918842))) (Nat.pow 2 366)

/-- The bounds of the mixed differences of the six entries, on the scale `44 · 2^430`:
multiples of `2^366`. -/
def mixedBound (e : ℕ) : ℕ :=
  Nat.mul (cond (Nat.blt e 3)
    (cond (Nat.blt e 1) 5037591253621114
      (cond (Nat.blt e 2) 1941180827407369
        163726265355945))
    (cond (Nat.blt e 4) 5048359041982235
      (cond (Nat.blt e 5) 400556771347384
        152222004667897))) (Nat.pow 2 366)

/-- The row two below the row `j`: the row `j - 2`, and the rows `2`, `1` for `j = 0`, `1`, by
the reflection at `β = 0`. -/
def prevRow2 (j : ℕ) : ℕ := cond (Nat.blt j 2) (Nat.sub 2 j) (Nat.sub j 2)

/-- The row two above the row `j`: the row `j + 2`, and the rows `1409`, `1408` for
`j = 1409`, `1410`, by the reflection at `β = π/2`. -/
def nextRow2 (j : ℕ) : ℕ :=
  cond (Nat.blt 1408 j) (Nat.sub 2820 (Nat.add j 2)) (Nat.add j 2)

/-- The tests of the fourth differences of a row, on the numbers `J` of the row, `A₁`, `C₁` of
its two neighbours and `A₂`, `C₂` of the rows two below and two above. -/
def fourthInner (A₂ A₁ J C₁ C₂ : ℕ) : Bool :=
  rowFourthBeta 1410 fourthBetaBound (packRow 1410 A₂) (packRow 1410 A₁) (packRow 1410 J)
      (packRow 1410 C₁) (packRow 1410 C₂) &&
    rowFourthTheta 1410 fourthThetaBound evenAtAxis evenAtEquator (packRow 1410 J) &&
    rowMixed 1410 mixedBound evenAtAxis evenAtEquator (packRow 1410 A₁) (packRow 1410 J)
      (packRow 1410 C₁)

/-- The test of the fourth differences of the row `j` of the mesh. -/
def fourthTest (j : ℕ) : Bool :=
  fourthInner (rowPack (prevRow2 j)) (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j))
    (rowPack (nextRow2 j))

/-- The test of a row from the test on stored numbers that are the numbers of the five rows. -/
theorem fourthTest_of {j a₂ a₁ c₁ c₂ A₂ A₁ J C₁ C₂ : ℕ} (ha₂ : prevRow2 j = a₂)
    (ha₁ : prevRow j = a₁) (hc₁ : nextRow j = c₁) (hc₂ : nextRow2 j = c₂)
    (hA₂ : rowPack a₂ = A₂) (hA₁ : rowPack a₁ = A₁) (hJ : rowPack j = J)
    (hC₁ : rowPack c₁ = C₁) (hC₂ : rowPack c₂ = C₂) (h : fourthInner A₂ A₁ J C₁ C₂ = true) :
    fourthTest j = true := by
  subst hA₂ hA₁ hJ hC₁ hC₂ ha₂ ha₁ hc₁ hc₂
  exact h

end NavierStokes.Nonuniqueness.Exact.November.Strain
