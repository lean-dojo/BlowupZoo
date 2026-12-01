/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaRows0
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaRows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaRows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaRows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaRows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaRows5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaRows6

/-!
# The angular rows at the nodes of the residual rule in `θ`

The angular row of kind `κ` and index `l` is slot `l % 8` of chunk `l / 8`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The chunks of kind `κ`. -/
def thetaChunks (κ : ℕ) : List ℕ :=
  cond (Nat.beq κ 0) thetaChunks0 <|
  cond (Nat.beq κ 1) thetaChunks1 <|
  cond (Nat.beq κ 2) thetaChunks2 <|
  cond (Nat.beq κ 3) thetaChunks3 <|
  cond (Nat.beq κ 4) thetaChunks4 <|
  cond (Nat.beq κ 5) thetaChunks5 <|
  thetaChunks6

/-- The angular row of kind `κ` and index `l`. -/
def thetaRow (κ l : ℕ) : ℕ := slot (233 * 613) (l % 8) ((thetaChunks κ).getD (l / 8) 0)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
