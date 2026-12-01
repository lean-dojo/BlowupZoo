/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.NovemberPrograms
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating the stored tables.
meta import NavierStokes.Nonuniqueness.Exact.Transport.NovemberPrograms -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The coefficient rows of the odd class for the forcing rows

## Motivation

The columns `l ≥ 1` and the swirl of the raw eigenfunction are run through level 8's stages at
every row of the Gram matrix of the fields `F_j^U` of (4.83). The second stage needs, for each of
the six groups and each of the 150 angular modes, the row of the rounded Laurent coefficients of
the kinds of the group. Which stored numbers hold them?

## The idea

For each group one number holds its 150 rows `oddLamRowSpec g l`: the coefficients, scaled by
`2⁵⁶`, of the cosine kinds of the odd class on the window `300`, in slots of 160 bits, read from
the stored conversion rows of 150 odd angular modes. The numbers are computed by compiled code
when this module is elaborated; `OddLamCheck*.lean` let the kernel compare every row.

## Main results

Definitions only (one example, 150 odd angular modes).

* `forcingLamLit0` to `forcingLamLit5`: the rows of the six groups.
* `forcingLamLit g`: the literal of the group `g`, the argument of `eigenKernel`.

## Relations

`oddLamRowSpec` is that of `Exact/Transport/NovemberPrograms.lean`, for `oddLamRowOf` of
`Exact/Transport/RowPrograms.lean`. Level 8's twins for the even class are
`EvenInteraction.evenLamLit0` to `evenLamLit5`.

## What stays open

Nothing is proved here; this module only stores the rows.
Written by `Computation/Exact/generate-forcing-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent

/-- The 150 coefficient rows of the group `0` of the odd class, 1202 slots of width
`160` each. -/
def forcingLamLit0 : ℕ :=
  nat_literal% (packSlots (160 * 1202) 150 (oddLamRowSpec 0))

/-- The 150 coefficient rows of the group `1` of the odd class, 1202 slots of width
`160` each. -/
def forcingLamLit1 : ℕ :=
  nat_literal% (packSlots (160 * 1202) 150 (oddLamRowSpec 1))

/-- The 150 coefficient rows of the group `2` of the odd class, 1202 slots of width
`160` each. -/
def forcingLamLit2 : ℕ :=
  nat_literal% (packSlots (160 * 1202) 150 (oddLamRowSpec 2))

/-- The 150 coefficient rows of the group `3` of the odd class, 601 slots of width
`160` each. -/
def forcingLamLit3 : ℕ :=
  nat_literal% (packSlots (160 * 601) 150 (oddLamRowSpec 3))

/-- The 150 coefficient rows of the group `4` of the odd class, 601 slots of width
`160` each. -/
def forcingLamLit4 : ℕ :=
  nat_literal% (packSlots (160 * 601) 150 (oddLamRowSpec 4))

/-- The 150 coefficient rows of the group `5` of the odd class, 601 slots of width
`160` each. -/
def forcingLamLit5 : ℕ :=
  nat_literal% (packSlots (160 * 601) 150 (oddLamRowSpec 5))

/-- The literal of the coefficient rows of the group `g`. -/
def forcingLamLit (g : ℕ) : ℕ :=
  cond (Nat.beq g 0) forcingLamLit0 <| cond (Nat.beq g 1) forcingLamLit1 <|
    cond (Nat.beq g 2) forcingLamLit2 <| cond (Nat.beq g 3) forcingLamLit3 <|
      cond (Nat.beq g 4) forcingLamLit4 forcingLamLit5

end NavierStokes.Nonuniqueness.Exact.November
