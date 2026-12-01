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
# Angular rows of the even blocks, pairs `2831` to `4172`

One of the eleven shards of the same form, one range of pairs per file. The check
`evenAngularCheck6` is a computation that the kernel runs (`cega`). `evenAngular_all` in
`NavierStokes.Nonuniqueness.Ball.QMatrix.Even` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- For flattened group-pair indices `2831 ≤ q < 4173` among the `96` even groups,
`evenAngularAt q` holds: every pair with a stored block passes `blockAngularCheck`, while
pairs without a block are accepted by the implication. -/
theorem evenAngularCheck6 : ∀ q : Fin 1342, evenAngularAt (2831 + q) = true := by
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Ball
