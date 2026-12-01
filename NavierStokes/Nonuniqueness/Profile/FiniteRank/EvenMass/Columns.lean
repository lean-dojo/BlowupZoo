/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Columns0
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Columns1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Columns2

/-!
# The stored columns of the integer Gram matrices

Column `l'` of component `c` is slot `l' % 8` of chunk `l' / 8`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open CAS.Numerics

/-- The chunks of component `c`. -/
def massChunks (c : ℕ) : List ℕ :=
  cond (Nat.beq c 0) massChunks0 <| cond (Nat.beq c 1) massChunks1 massChunks2

/-- The stored column `l'` of component `c`. -/
def massCol (c l' : ℕ) : ℕ :=
  slot (368 * 150) (l' % 8) ((massChunks c).getD (l' / 8) 0)

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass
