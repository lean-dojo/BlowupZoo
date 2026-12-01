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
# Angular rows of the odd blocks, pairs `2803` to `4130`

One of the eleven shards of the same form, one range of pairs per file. The check `oddAngularCheck6`
is a computation that the kernel runs (`cega`). `oddAngular_all` in
`NavierStokes.Nonuniqueness.Ball.QMatrix.Odd` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- For flattened group-pair indices `2803 ≤ q < 4131` among the `95` odd groups,
`oddAngularAt q` holds: every pair with a stored block passes `blockAngularCheck`, while
pairs without a block are accepted by the implication. -/
theorem oddAngularCheck6 : ∀ q : Fin 1328, oddAngularAt (2803 + q) = true := by
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Ball
