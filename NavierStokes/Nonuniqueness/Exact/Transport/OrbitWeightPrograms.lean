/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights

/-!
# The kernel test of the weights of the rows of the period rule in orbit form

## Motivation

The Gram form of the fields `F_j^U` of (4.83) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
is a sum over the rows `β_j` of the period rule, each row with the two weights of its orbit
(`Exact/Transport/RawForcing.lean`). The bound from the rows needs numbers `a_j`, `b_j` above
`w⁺_j + 2 max(w⁻_j, 0)` and `8 max(w⁻_j, 0)`. Which program does the kernel run to test stored
numbers `a_j`, `b_j`?

## The idea

The four weights of an orbit add up to `π / N`, so `w⁺ + 2 max(w⁻, 0) = π / N + |w⁻|`: only the
weight `w⁻` of the two nodes `π + β`, `2π - β` has to be enclosed. Each of its two weights has
an enclosure by natural numbers from the words of the table of the mesh
(`periodWeightUpper`, `periodWeightLower`: pairs over `N 2^(63 + g)`, before the term of `π`).
The test adds the two pairs and compares, on natural numbers, with stored numerators `A`, `B`
over a denominator `E`, with `π` enclosed in its 20 decimals.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
test.

## Main results

Definitions only (scope: all meshes `NB`, all words `lit`, all guard bits `g`, all rows `j`).

* `orbitUpPos`, `orbitUpNeg`, `orbitLowPos`, `orbitLowNeg`: the two parts of the upper and of
  the lower end of the weight `w⁻` of the row `j`.
* `orbitWeightCheck NB lit g E j A B`: the test of the stored numerators `A`, `B`.
* `orbitWeightA`, `orbitWeightB`: the smallest numerators that pass, for compiled code.

## Relations

`periodWeightUpper`, `periodWeightLower` and their soundness `quarterPeriodWeight_mem_enclosure`
are those of `ExactCert/EigenResidual/PeriodWeights.lean` (every mesh). What a passed test
proves is `orbitWeights_le_of_check` (`Exact/Transport/OrbitWeights.lean`). The tests of the
rows `β_j = (j + 1) π / 2424` are `ExactCert/ForcingGram/Weights*.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Transport

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- The first node of the minus orbit of the row `j` of the rule with `N = 2 NB`: `N + (j + 1)`. -/
def orbitNodeOne (NB j : ℕ) : ℕ := Nat.add (Nat.mul 2 NB) (Nat.add j 1)

/-- The second node of the minus orbit of the row `j`: `2N - (j + 1)`. -/
def orbitNodeTwo (NB j : ℕ) : ℕ := Nat.sub (Nat.mul 4 NB) (Nat.add j 1)

/-- The positive part of the upper end of the weight `w⁻` of the row `j`, over `N 2^(63 + g)`,
before the terms of `π`. -/
def orbitUpPos (NB lit g j : ℕ) : ℕ :=
  Nat.add (periodWeightUpper NB lit g (orbitNodeOne NB j)).1
    (periodWeightUpper NB lit g (orbitNodeTwo NB j)).1

/-- The negative part of the upper end of the weight `w⁻` of the row `j`. -/
def orbitUpNeg (NB lit g j : ℕ) : ℕ :=
  Nat.add (periodWeightUpper NB lit g (orbitNodeOne NB j)).2
    (periodWeightUpper NB lit g (orbitNodeTwo NB j)).2

/-- The positive part of the lower end of the weight `w⁻` of the row `j`. -/
def orbitLowPos (NB lit g j : ℕ) : ℕ :=
  Nat.add (periodWeightLower NB lit g (orbitNodeOne NB j)).1
    (periodWeightLower NB lit g (orbitNodeTwo NB j)).1

/-- The negative part of the lower end of the weight `w⁻` of the row `j`. -/
def orbitLowNeg (NB lit g j : ℕ) : ℕ :=
  Nat.add (periodWeightLower NB lit g (orbitNodeOne NB j)).2
    (periodWeightLower NB lit g (orbitNodeTwo NB j)).2

/-- The denominator `D = N 2^(63 + g)` of the enclosures, `N = 2 NB`. -/
def orbitDen (NB g : ℕ) : ℕ := Nat.mul (Nat.mul 2 NB) (Nat.pow 2 (Nat.add 63 g))

/-- The denominator `K = 10²⁰ · 4N` of the terms of `π`, `N = 2 NB`. -/
def orbitPiDen (NB : ℕ) : ℕ := Nat.mul (Nat.pow 10 20) (Nat.mul 4 (Nat.mul 2 NB))

/-- `π` rounded up in its 20 decimals, times `10²⁰`. -/
def piUp20 : ℕ := 314159265358979323847

/-- `π` rounded down in its 20 decimals, times `10²⁰`. -/
def piLow20 : ℕ := 314159265358979323846

/-- **The test of the stored weights of the row `j`.** With `U = (uP - uN)/D + 2 π⁺/(4N)` and
`L = (lP - lN)/D + 2 π⁻/(4N)` the ends of the enclosure of `w⁻`, it tests on natural numbers
that `π⁺/N + U ≤ A/E`, `π⁺/N - L ≤ A/E` and `8 U ≤ B/E`. -/
def orbitWeightCheck (NB lit g E j A B : ℕ) : Bool :=
  Nat.ble (Nat.mul E (Nat.add (Nat.mul (Nat.mul 6 piUp20) (orbitDen NB g))
        (Nat.mul (orbitUpPos NB lit g j) (orbitPiDen NB))))
      (Nat.add (Nat.mul A (Nat.mul (orbitDen NB g) (orbitPiDen NB)))
        (Nat.mul E (Nat.mul (orbitUpNeg NB lit g j) (orbitPiDen NB)))) &&
    (Nat.ble (Nat.mul E (Nat.add (Nat.mul (Nat.mul 4 piUp20) (orbitDen NB g))
          (Nat.mul (orbitLowNeg NB lit g j) (orbitPiDen NB))))
        (Nat.add (Nat.mul A (Nat.mul (orbitDen NB g) (orbitPiDen NB)))
          (Nat.mul E (Nat.add (Nat.mul (Nat.mul 2 piLow20) (orbitDen NB g))
            (Nat.mul (orbitLowPos NB lit g j) (orbitPiDen NB))))) &&
      Nat.ble (Nat.mul (Nat.mul 8 E) (Nat.add (Nat.mul (orbitUpPos NB lit g j) (orbitPiDen NB))
          (Nat.mul (Nat.mul 2 piUp20) (orbitDen NB g))))
        (Nat.add (Nat.mul B (Nat.mul (orbitDen NB g) (orbitPiDen NB)))
          (Nat.mul (Nat.mul 8 E) (Nat.mul (orbitUpNeg NB lit g j) (orbitPiDen NB)))))

/-- The quotient of `x - y` (truncated at zero) by `d`, rounded up. -/
def ceilSubDiv (x y d : ℕ) : ℕ := (x - y + (d - 1)) / d

/-- The smallest numerator `A` over `E` that passes the first two parts of the test of the row
`j`. Compiled code computes it; it proves nothing. -/
def orbitWeightA (NB lit g E j : ℕ) : ℕ :=
  max (ceilSubDiv (E * (6 * piUp20 * orbitDen NB g + orbitUpPos NB lit g j * orbitPiDen NB))
      (E * (orbitUpNeg NB lit g j * orbitPiDen NB)) (orbitDen NB g * orbitPiDen NB))
    (ceilSubDiv (E * (4 * piUp20 * orbitDen NB g + orbitLowNeg NB lit g j * orbitPiDen NB))
      (E * (2 * piLow20 * orbitDen NB g + orbitLowPos NB lit g j * orbitPiDen NB))
      (orbitDen NB g * orbitPiDen NB))

/-- The smallest numerator `B` over `E` that passes the third part of the test of the row `j`.
Compiled code computes it; it proves nothing. -/
def orbitWeightB (NB lit g E j : ℕ) : ℕ :=
  ceilSubDiv (8 * E * (orbitUpPos NB lit g j * orbitPiDen NB + 2 * piUp20 * orbitDen NB g))
    (8 * E * (orbitUpNeg NB lit g j * orbitPiDen NB)) (orbitDen NB g * orbitPiDen NB)

end NavierStokes.Nonuniqueness.Exact.Transport
