/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightStore
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008Data
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightStore -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008Data -- shake: keep

/-!
# The stored enclosures of the weights of the period rule, nodes 2761 to 3011

## Motivation

Which numbers does the certificate of the November eigenpair read as the enclosures of the weights
of the nodes 2761 to 3011 of the period rule?

## The idea

For each node the two ends `periodWeightUpper` and `periodWeightLower` of its enclosure, with 40
guard bits, are two pairs of natural numbers below `2^128`. The block holds the four numbers of each
of its 251 nodes in slots of 128 bits. It is one literal, computed from the definitions by compiled
code when this module is elaborated (`nat_literal%`). The literal proves nothing: the kernel
evaluates the two ends of every node again in the modules `PeriodWeights*`. One cheap kernel
statement is here: the 1004 stored numbers add up to the sum that the integer mirror of the
generator has for them, so the block and the mirror, which computed the two final sums, agree in
this sum.

## Main results

* `periodWeightLit11` (one example, the rule with 8032 nodes): the block.
* `periodWeightLit11_sum` (one example): the sum of its 1004 stored numbers.

## Relations

The enclosure is `quarterPeriodWeight_mem_enclosure` (`EigenResidual.PeriodWeights`); the stored
form, the test of a node and what a passing test gives are in `EigenResidual.PeriodWeightStore`. The
(4.65) certificate stores its sine weights the same way (`Residual.weightLit`, checked in
`Residual.WeightChecks`). `EigenResidual.PeriodWeightRows` selects the block of a node.

## What stays open

The stored numbers are not shown here to be the enclosures; that is the test of the modules
`PeriodWeights*`.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile

/-- The stored enclosures of the weights of the nodes `2761` to `3011`: for the node `i`, the slots
`4 (i - 2761)` to `4 (i - 2761) + 3` of 128 bits are the two entries of
`periodWeightUpper 2008 trigTableLiteral2008 40 i` and the two of
`periodWeightLower 2008 trigTableLiteral2008 40 i`. -/
def periodWeightLit11 : ℕ :=
  nat_literal% (packSlots 256 (2 * 251) (periodWeightSlot 2008 trigTableLiteral2008 40 2761))

/-- The 1004 stored numbers of the block add up to the number that the integer mirror of the
generator gives for the nodes `2761` to `3011` (kernel). -/
theorem periodWeightLit11_sum :
    natSum (4 * 251) (fun s ↦ slot 128 s periodWeightLit11) =
      242587307440526492867732238904290620 := by
  cega

end NavierStokes.Nonuniqueness.Exact.EigenResidual
