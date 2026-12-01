/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.PairingSpec
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating the stored row.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.PairingSpec -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The moment row of the rows of the Gram matrix of the fields `F_j^U`

## Motivation

The form of a row of the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is an integral over `θ` with the weight `sin θ` of products of cosine
series. Which stored numbers give the moments of `sin θ` to the row programs?

## The idea

The moment of the frequency `d` is `1 / (1 - d²)` for even `d` and is not needed for odd `d`.
The row stores, for the window `604`, the numbers `⌊2⁵⁰ / (d² - 1)⌋` at the slots `1208 ± d` of
width `160`, `d` even and nonzero, and `0` elsewhere: level 8's `laurentMoment 50 1209`, in
narrower slots than level 8's own row. It is computed by compiled code when this module is
elaborated; `MomentCheck.lean` lets the kernel compare.

## Main results

Definitions only (one example, the window `604`).

* `forcingMomentLit`: the packed row of 2,417 slots.

## Relations

`laurentMoment` is level 8's (`Profile/FiniteRank/Laurent/PairingSpec.lean`); level 8's row in
slots of 344 bits is `EvenInteraction.evenMomentLit`. The programs read the row through
`zMoment` (`Exact/Transport/RowPrograms.lean`).

## What stays open

Nothing is proved here; this module only stores the row.
Written by `Computation/Exact/generate-forcing-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent

/-- The negated moments of `sin θ` away from the centre, on the grid `2⁻⁵⁰`, for the window
`604`: 2,417 slots of width `160`. -/
def forcingMomentLit : ℕ := nat_literal% (packSlots 160 2417 (laurentMoment 50 1209))

end NavierStokes.Nonuniqueness.Exact.November
