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
# Refined roots of the odd modes `1120` to `1259`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- The refinement checks of the odd modes `1120 + i`, `i < 140`. -/
theorem oddRefinedRootCheckS7 : ∀ i : Fin 140,
    refinedRootCheck (oddRadialMode (1120 + i)) (oddMode ⟨1120 + i, by omega⟩) = true := by
  cega [fast, batch := 20]

end NavierStokes.Nonuniqueness.Ball
