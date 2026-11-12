/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngularPairs
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngularPairs

/-!
# Angular rows of the odd blocks, pairs `700` to `1109`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- For flattened group-pair indices `700 ≤ q < 1110` among the `95` odd groups,
`oddAngularAt q` holds: every pair with a stored block passes `blockAngularCheck`, while
pairs without a block are accepted by the implication. -/
theorem oddAngularCheck2 : ∀ q : Fin 410, oddAngularAt (700 + q) = true := by
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Ball
