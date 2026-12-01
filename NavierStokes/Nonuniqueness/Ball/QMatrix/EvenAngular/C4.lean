/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngularPairs
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenAngularPairs

/-!
# Angular rows of the even blocks, pairs `1579` to `2144`

One of the eleven shards of the same form, one range of pairs per file. The check
`evenAngularCheck4` is a computation that the kernel runs (`cega`). `evenAngular_all` in
`NavierStokes.Nonuniqueness.Ball.QMatrix.Even` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- For flattened group-pair indices `1579 ≤ q < 2145` among the `96` even groups,
`evenAngularAt q` holds: every pair with a stored block passes `blockAngularCheck`, while
pairs without a block are accepted by the implication. -/
theorem evenAngularCheck4 : ∀ q : Fin 566, evenAngularAt (1579 + q) = true := by
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Ball
