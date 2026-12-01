/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.TableRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410Data
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.TableRows -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410Data -- shake: keep
meta import CAS.Numerics.SinWeightBounds -- shake: keep

/-!
# Upper bounds of the sine weights of the rule with 1410 panels

## Motivation

The exact rule in `θ` has the weights `quarterSinWeight 1410 n`, which involve cosines. Which
natural numbers does the row check use in their place?

## The idea

`weightLit` holds, for every node `n ≤ 1410`, the number `sinWeightUpper 1410 100` of the stored
cosine words, in slots of 128 bits. Over `1410 · 2^100` it is an upper bound of the weight, once the
kernel has compared the slots with the definition (`Residual.WeightChecks`).

## Main results

* `weightLit`, `weightRow` (one example, the rule with 1410 panels).

## Relations

Level 8 has `thetaWeightLiteral` for 612 panels (`Profile/ResidualWeights.lean`). The bound is
`quarterSinWeight_le_sinWeightUpper_cosWord` of `Residual.TableRows`.

## What stays open

Nothing is proved here; this module only stores the bounds.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The numerators of the sine-weight bounds at the nodes `n ≤ 1410`, over `1410 · 2 ^ 100`. -/
def weightLit : ℕ :=
  nat_literal% (packSlots 128 1411
    (sinWeightUpper 1410 100 (cosWord 1410 trigTableLiteral1410)))

/-- The stored bound at the node `n`. -/
def weightRow (n : ℕ) : ℕ := slot 128 n weightLit

end NavierStokes.Nonuniqueness.Exact.Residual
