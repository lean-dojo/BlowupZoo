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
# Angular rows of the even blocks, pairs `6162` to `7434`

One of the eleven shards of the same form, one range of pairs per file. The check
`evenAngularCheck9` is a computation that the kernel runs (`cega`). `evenAngular_all` in
`NavierStokes.Nonuniqueness.Ball.QMatrix.Even` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- For flattened group-pair indices `6162 ≤ q < 7435` among the `96` even groups,
`evenAngularAt q` holds: every pair with a stored block passes `blockAngularCheck`, while
pairs without a block are accepted by the implication. -/
theorem evenAngularCheck9 : ∀ q : Fin 1273, evenAngularAt (6162 + q) = true := by
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Ball
