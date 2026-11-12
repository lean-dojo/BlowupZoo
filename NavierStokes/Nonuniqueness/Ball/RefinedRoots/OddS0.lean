/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RefinedRoots
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RefinedRoots

/-!
# Refined roots of the odd modes `0` to `159`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- The refinement checks of the odd modes `0 + i`, `i < 160`. -/
theorem oddRefinedRootCheckS0 : ∀ i : Fin 160,
    refinedRootCheck (oddRadialMode (0 + i)) (oddMode ⟨0 + i, by omega⟩) = true := by
  cega [fast, batch := 20]

end NavierStokes.Nonuniqueness.Ball
