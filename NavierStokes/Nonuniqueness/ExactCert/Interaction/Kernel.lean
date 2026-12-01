/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.KernelRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Kernel
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating the stored tables.
meta import NavierStokes.Nonuniqueness.ExactCert.Interaction.KernelRows -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The interaction program of the November even inverse fields

## Motivation

Level 8 bounds the aggregate `∑ᵢⱼ ‖φᵢ · ∇φⱼ‖²` of its own 19 fields with a program that the
kernel runs. Which program does the same for the 18 fields of the November data?

## The idea

The same one, with other data. A `LaurentKernel` of level 8 is a record of sizes, slot widths,
shifts and three kinds of literals: the data rows of the fields, the rounded Laurent coefficients
of the angular basis, and the moments of the weight `sin θ`. The last two do not depend on the
fields, so `kernel` takes them from level 8's `evenKernel`. The data rows are the rows `cat` of
the November fields. Their coefficients are exact binary64 numbers on the grid `2^-103`, where
level 8 has short numerators on the grid `2^-36`, so the first slot width is 186 bits where
level 8 has 127, and the first shift is 113 where level 8 has 46. After that shift both programs
work at the same scale, and every later width is level 8's.

## Main results

* `catLit0`, `catLit1`, `catLit2`, `catLit` (one example, the November data): the data rows of
  the three arrays as literals.
* `kernel`: the program.

## Relations

`kernel` is a `FiniteRank.Laurent.LaurentKernel`, and `kernel.lam`, `kernel.moment` are those of
`FiniteRank.EvenInteraction.evenKernel`. `KernelChecks.lean` checks the data literals against
`cat`.

## What stays open

The literals prove nothing until `KernelChecks.lean` has compared them with their definitions.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.Laurent

/-- The radial data rows. -/
def catLit0 : ℕ := nat_literal% (packSlots (186 * 2700) 300 (cat 0))

/-- The polar data rows. -/
def catLit1 : ℕ := nat_literal% (packSlots (186 * 2700) 301 (cat 1))

/-- The swirl data rows. -/
def catLit2 : ℕ := nat_literal% (packSlots (186 * 2700) 300 (cat 2))

/-- The data literal of the array `A`. -/
def catLit (A : ℕ) : ℕ :=
  cond (Nat.beq A 0) catLit0 (cond (Nat.beq A 1) catLit1 catLit2)

/-- The interaction program of the 18 even inverse fields of the November data: level 8's
program `evenKernel` with the data rows of these fields, the first slot width 186 and the first
shift 113. -/
def kernel : LaurentKernel where
  N := 606
  lit := trigTableLiteral606
  F := 18
  M := 300
  L := 150
  T := 300
  Tp := 604
  w₁ := 186
  W := 160
  Wp := 344
  r₁ := 113
  r₂ := 68
  c := 2 ^ 48
  cG := 2 ^ 106
  d := 2 ^ 218
  c0 := 2 ^ 100
  data := fun A m ↦ slotLookup (186 * 2700) 0 9 (catLit A) m
  lam := EvenInteraction.evenKernel.lam
  moment := EvenInteraction.evenKernel.moment

end NavierStokes.Nonuniqueness.Exact.Interaction
