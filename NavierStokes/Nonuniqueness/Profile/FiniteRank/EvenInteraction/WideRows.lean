/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.WideRows0
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.WideRows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.WideRows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.WideRows3

/-!
# The wide data rows of the stored even fields

Row `m` of array `A` of field `j` is slot `m % 32` of chunk `m / 32`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The chunks of array `A` of field `j`. -/
def wideChunks (j A : ℕ) : List ℕ :=
  cond (Nat.beq j 0) (wideChunks00 A) <|
  cond (Nat.beq j 1) (wideChunks01 A) <|
  cond (Nat.beq j 2) (wideChunks02 A) <|
  cond (Nat.beq j 3) (wideChunks03 A) <|
  cond (Nat.beq j 4) (wideChunks04 A) <|
  cond (Nat.beq j 5) (wideChunks05 A) <|
  cond (Nat.beq j 6) (wideChunks06 A) <|
  cond (Nat.beq j 7) (wideChunks07 A) <|
  cond (Nat.beq j 8) (wideChunks08 A) <|
  cond (Nat.beq j 9) (wideChunks09 A) <|
  cond (Nat.beq j 10) (wideChunks10 A) <|
  cond (Nat.beq j 11) (wideChunks11 A) <|
  cond (Nat.beq j 12) (wideChunks12 A) <|
  cond (Nat.beq j 13) (wideChunks13 A) <|
  cond (Nat.beq j 14) (wideChunks14 A) <|
  cond (Nat.beq j 15) (wideChunks15 A) <|
  cond (Nat.beq j 16) (wideChunks16 A) <|
  cond (Nat.beq j 17) (wideChunks17 A) <|
  wideChunks18 A

/-- Row `m` of array `A` of field `j`. -/
def wideRow (j A m : ℕ) : ℕ := slot (127 * 150) (m % 32) ((wideChunks j A).getD (m / 32) 0)

/-- The radial rows. -/
def evenRad (j m : ℕ) : ℕ := wideRow j 0 m

/-- The polar rows. -/
def evenPol (j m : ℕ) : ℕ := wideRow j 1 m

/-- The swirl rows. -/
def evenSw (j m : ℕ) : ℕ := wideRow j 2 m

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
