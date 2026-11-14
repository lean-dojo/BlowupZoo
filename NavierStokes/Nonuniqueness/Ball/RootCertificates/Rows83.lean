/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Check
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RootCertificates.Check
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Root certificates of the degrees `83, …, 99`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- The root checks of the degrees `83, …, 99`. -/
theorem ballRootRowCheck_rows83 : ∀ i : Fin 17, ballRootRowCheck (83 + i) = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Ball
