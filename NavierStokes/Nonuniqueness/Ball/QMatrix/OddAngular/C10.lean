/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngularPairs
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddAngularPairs

/-!
# Angular rows of the odd blocks, pairs `7543` to `9024`

One of the eleven shards of the same form, one range of pairs per file. The check
`oddAngularCheck10` is a computation that the kernel runs (`cega`). `oddAngular_all` in
`NavierStokes.Nonuniqueness.Ball.QMatrix.Odd` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- For flattened group-pair indices `7543 ≤ q < 9025` among the `95` odd groups,
`oddAngularAt q` holds: every pair with a stored block passes `blockAngularCheck`, while
pairs without a block are accepted by the implication. -/
theorem oddAngularCheck10 : ∀ q : Fin 1482, oddAngularAt (7543 + q) = true := by
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Ball
