/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddTableRows

/-!
# The finite tests of the rows of the odd conversion tables

## Motivation

The stored rows of the odd layout are literals. Which tests, in natural-number operations that
the kernel can evaluate, does a stored conversion row or quotient row have to pass?

## The idea

* `oddConvRowBound` tests that every conversion numerator of a row is below a power of two.
  Then the biased row `oddConvRowOf` has the numerators in its slots.
* `oddQuotRowCheck` tests a stored quotient row by the recurrence of its suffix sums. With
  `S(s) = ∑_{j ≥ s} (2j+1) c_j`, slot `s ≥ 1` holds `2 S(s)` and slot `0` holds `S(0)`, each
  plus the bias. So the slot `s ≥ 1` is the slot `s + 1` plus `2 (2s+1) c_s`, where the bias
  alone stands for the slot `L`, and twice the slot `0` is the slot `1` plus the bias plus
  `2 c_0`. The test costs one conversion numerator for each slot. It also tests that the row
  fits its slots and that every entry is below a bound `qb`.

## Main results

Both for every `L`, every row index and every width (scope: all).

* `oddConvRowBound`: the size test of a conversion row.
* `oddQuotRowCheck`: the recurrence test of a stored quotient row.

## Relations

These are the twins of `convRowBound` and `quotRowCheck` of `Residual.TableRows`.
`EigenResidual.OddTableSound` proves what a passing test gives, and `EigenResidual.OddChecks`
runs the tests on the stored rows. This module has only the definitions, so that the checks of
the stored rows do not depend on the proofs.

## What stays open

Nothing is proved here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics

/-- The finite test that every conversion numerator of the row `l` of the odd layout is below
`2^w`. -/
def oddConvRowBound (wb lit w L l : ℕ) : Bool :=
  natAll L fun j ↦ Nat.blt (oddConversionNumeratorOf wb lit L l j) (2 ^ w)

/-- The finite test of a stored quotient row `row` of the index `l` of the odd layout: it fits
its `L` slots of width `wq`, its slots satisfy the suffix recurrence, and its entries are below
`qb`. -/
def oddQuotRowCheck (wb lit wq qb L l row : ℕ) : Bool :=
  Nat.blt row (2 ^ (wq * L)) &&
    natAll L fun s ↦
      Nat.beq (Nat.mul (cond (Nat.beq s 0) 2 1) (slot wq s row))
          (Nat.add
            (Nat.add (cond (Nat.blt (s + 1) L) (slot wq (s + 1) row) (slotBias wq))
              (cond (Nat.beq s 0) (slotBias wq) 0))
            (Nat.mul 2 (Nat.mul (2 * s + 1) (oddConversionNumeratorOf wb lit L l s)))) &&
        Nat.blt (slot wq s row) (Nat.add (slotBias wq) qb)

end NavierStokes.Nonuniqueness.Exact.EigenResidual
