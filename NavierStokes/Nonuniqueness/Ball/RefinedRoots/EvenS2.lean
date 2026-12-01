/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RefinedRoots
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RefinedRoots

/-!
# Refined roots of the even modes `320` to `479`

One of the eight shards of the same form, one range of modes per file. The check
`evenRefinedRootCheckS2` is a computation that the kernel runs (`cega`). `evenRefinedRootCheck` in
`NavierStokes.Nonuniqueness.Ball.RefinedRootChecks` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- The refinement checks of the even modes `320 + i`, `i < 160`. -/
theorem evenRefinedRootCheckS2 : ∀ i : Fin 160,
    refinedRootCheck (evenRadialMode (320 + i)) (evenMode ⟨320 + i, by omega⟩) = true := by
  cega [fast, batch := 20]

end NavierStokes.Nonuniqueness.Ball
