/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.DataSpec
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelRows
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.DataSpec -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelRows -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The literals of the even interaction program

The data rows of the three arrays (`evenCatLit`), the coefficient rows of the six groups
(`evenLamLit`) and the moment row (`evenMomentLit`), each the literal of its defining packing,
and the program `evenKernel` that reads them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

/-- The radial data rows. -/
def evenCatLit0 : ℕ := nat_literal% (packSlots (127 * 2850) 300 (evenCat 0))

/-- The polar data rows. -/
def evenCatLit1 : ℕ := nat_literal% (packSlots (127 * 2850) 301 (evenCat 1))

/-- The swirl data rows. -/
def evenCatLit2 : ℕ := nat_literal% (packSlots (127 * 2850) 300 (evenCat 2))

/-- The coefficient rows of the group `0`. -/
def evenLamLit0 : ℕ := nat_literal% (packSlots (160 * 1202) 150 (lamRowSpec 0))

/-- The coefficient rows of the group `1`. -/
def evenLamLit1 : ℕ := nat_literal% (packSlots (160 * 1202) 150 (lamRowSpec 1))

/-- The coefficient rows of the group `2`. -/
def evenLamLit2 : ℕ := nat_literal% (packSlots (160 * 1202) 150 (lamRowSpec 2))

/-- The coefficient rows of the group `3`. -/
def evenLamLit3 : ℕ := nat_literal% (packSlots (160 * 601) 150 (lamRowSpec 3))

/-- The coefficient rows of the group `4`. -/
def evenLamLit4 : ℕ := nat_literal% (packSlots (160 * 601) 150 (lamRowSpec 4))

/-- The coefficient rows of the group `5`. -/
def evenLamLit5 : ℕ := nat_literal% (packSlots (160 * 601) 150 (lamRowSpec 5))

/-- The moment row. -/
def evenMomentLit : ℕ := nat_literal% (packSlots 344 2417 (laurentMoment 100 1209))

/-- The data literal of the array `A`. -/
def evenCatLit (A : ℕ) : ℕ :=
  cond (Nat.beq A 0) evenCatLit0 (cond (Nat.beq A 1) evenCatLit1 evenCatLit2)

/-- The coefficient literal of the group `g`. -/
def evenLamLit (g : ℕ) : ℕ :=
  cond (Nat.beq g 0) evenLamLit0 <| cond (Nat.beq g 1) evenLamLit1 <|
    cond (Nat.beq g 2) evenLamLit2 <| cond (Nat.beq g 3) evenLamLit3 <|
      cond (Nat.beq g 4) evenLamLit4 evenLamLit5

/-- The interaction program of the nineteen stored even fields. -/
def evenKernel : LaurentKernel where
  N := 606
  lit := trigTableLiteral606
  F := 19
  M := 300
  L := 150
  T := 300
  Tp := 604
  w₁ := 127
  W := 160
  Wp := 344
  r₁ := 46
  r₂ := 68
  c := 2 ^ 48
  cG := 2 ^ 106
  d := 2 ^ 218
  c0 := 2 ^ 100
  data := fun A m ↦ slotLookup (127 * 2850) 0 9 (evenCatLit A) m
  lam := fun g l ↦ slotLookup (160 * 601 * groupSize g) 0 8 (evenLamLit g) l
  moment := evenMomentLit

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
