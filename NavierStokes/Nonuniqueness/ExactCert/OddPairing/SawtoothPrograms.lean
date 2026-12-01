/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualBetaCoefficients
public import CAS.Numerics.SinWeightBounds

/-!
# The sawtooth word sum of a point of the mesh, as a program

## Motivation

The weights of the rule on the period for an interval between two nodes are differences of
truncated sawtooth sums at points of the mesh (`intervalPeriodWeight_nodes`). A kernel has to
evaluate such a sum from the stored words of the sines of the mesh, and a stored row of these
sums has to be tested against it. Which natural-number program is the sum, and what is the test
of a stored number?

## The idea

With `N = 2 NB`, the word `betaWord NB lit 1 k m` holds `sin (k m π / N)` with the offset `2^63`
at the scale `2^62`. The program adds up the quotients `2 h_k w_k 2^g / k`, `1 ≤ k ≤ N`, each
rounded down, with `2 h_k = trapezoidDouble N k` and `g` guard bits. It is written with the
operations that a kernel evaluates on literals. The test of a stored number compares it with
the program.

## Main results

For every mesh `NB`, every table `lit`, every number `g` of guard bits and every point `m`
(scope: all).

* `sawtoothWordSum`: the program.
* `sawtoothTest`, `sawtoothWordSum_eq_of_test`: the test of a stored number, and what a passed
  test says.

## Relations

`NavierStokes.SpectralProfile.betaWord` (`Profile/ResidualBetaCoefficients.lean`),
`CAS.Numerics.trapezoidDouble`, `natSum` (SymLean). `SawtoothWeights.lean` proves what the
program computes (`abs_sawtoothWordSum_sub_sub_le`, `intervalPeriodWeight_nodes_mem`). The
modules of the stored row of the mesh `2008` (`SawtoothRows0.lean` and the others) import this
module and not the proofs, so that a change of a proof does not make the kernel test the row
again.

## What stays open

Nothing is proved here about the value of the program.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics NavierStokes.SpectralProfile

/-! ### The program -/

/-- The word sum of the point `m π / N` of the period, `N = 2 NB`: the sum over `1 ≤ k ≤ N` of
`2 h_k w_k 2^g / k`, each quotient rounded down, where `w_k = betaWord NB lit 1 k m` is the
stored word of `sin (k m π / N)` (offset `2^63`, scale `2^62`) and `2 h_k` is
`trapezoidDouble N k`. It is a natural number, written with the operations that a kernel
evaluates on literals. -/
def sawtoothWordSum (NB lit g m : ℕ) : ℕ :=
  natSum (2 * NB) fun i ↦
    Nat.div (Nat.shiftLeft
      (Nat.mul (trapezoidDouble (2 * NB) (Nat.succ i)) (betaWord NB lit 1 (Nat.succ i) m)) g)
      (Nat.succ i)

variable {NB lit : ℕ}

/-! ### The test of a stored word sum -/

/-- The test of the point `m`: the word sum of the point, computed from the table `lit` of mesh
`NB` with `g` guard bits, is the stored number `row m`. -/
def sawtoothTest (NB lit g : ℕ) (row : ℕ → ℕ) (m : ℕ) : Bool :=
  Nat.beq (sawtoothWordSum NB lit g m) (row m)

/-- A point that passes the test has the stored number as its word sum, for every mesh, every
table, every `g`, every row and every `m`. -/
theorem sawtoothWordSum_eq_of_test {g : ℕ} {row : ℕ → ℕ} {m : ℕ}
    (h : sawtoothTest NB lit g row m = true) : sawtoothWordSum NB lit g m = row m :=
  Nat.eq_of_beq_eq_true h

end NavierStokes.Nonuniqueness.Exact.OddPairing
