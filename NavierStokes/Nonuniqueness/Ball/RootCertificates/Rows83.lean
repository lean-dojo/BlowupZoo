/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Check
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RootCertificates.Check
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Root certificates of the degrees `83, …, 99`

One of the 18 shards of the same form, one range of degrees per file. The check
`ballRootRowCheck_rows83` is a computation that the kernel runs (`cega`). `ballRootRowCheck_of_lt`
in `NavierStokes.Nonuniqueness.Ball.RootEnclosures` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- The root checks of the degrees `83, …, 99`. -/
theorem ballRootRowCheck_rows83 : ∀ i : Fin 17, ballRootRowCheck (83 + i) = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Ball
