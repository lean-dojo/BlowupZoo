/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradColumnPrograms
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.Trial.GradColumnPrograms
public meta import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals

/-!
# The stored row of the upper sine weights of the rule in `θ`

## Motivation

The tests of the stored columns of the gradient rows (`GradColCheck00.lean` to
`GradColCheck10.lean`) multiply every node by its integer weight. From which number do they read
the `613` weights?

## The idea

A weight `sinWeightUpper 612 100` is a sum of `612` terms, each with a word of the table of the
rule `612`. The kernel keeps every word it reads until the end of a declaration, about 7 GB for
the `613` weights, so a test that computed the weights would pay that in every declaration. The
weights are therefore stored once, in slots of `128` bits, computed by compiled code when this
module is elaborated. `GradSinWeightsCheck.lean` lets the kernel compare the stored row with the
weights.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
test of the columns.

## Main results

Definitions only (one example, the rule `612` with level 8's words).

* `trialGradSinWeights`: the `613` upper sine weights in slots of `128` bits.
* `trialGradWeight m b`: the weight of the node `b` for the stored matrix `m`, read from it.

## Relations

`gradStoredWeight` is that of `Exact/Trial/GradColumnPrograms.lean`; `sinWeightUpper` is
SymLean's, `cosWord` level 8's. `slot_trialGradSinWeights` and `trialGradWeight_eq`
(`GradSinWeightsCheck.lean`) say that the stored weights are `gradAngularWeight`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral612)

/-- The upper sine weights `sinWeightUpper 612 100` of the `613` nodes of the rule in `θ`, in
slots of `128` bits. Computed during elaboration; it proves nothing. -/
def trialGradSinWeights : ℕ :=
  computed_nat% (packSlots 128 613 fun b ↦
    sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b)

/-- The integer weight of the node `b` for the stored matrix `m`, read from the stored row of
the upper sine weights. -/
def trialGradWeight : ℕ → ℕ → ℕ := gradStoredWeight trialGradSinWeights trigTableLiteral612

end NavierStokes.Nonuniqueness.Exact.November
