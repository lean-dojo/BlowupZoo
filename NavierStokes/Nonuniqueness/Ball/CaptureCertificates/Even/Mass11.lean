/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.MassDefs
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.MassDefs

/-!
# Squared norms of the even modes `209` to `227`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The even mass check holds at each global mode `209 + a`, with local index
`a < 19`. It compares the squared-norm enclosure with the tabulated bounds on
the grid `2^(-40)`; the root numerator is rounded from 64 to 32 fractional bits. -/
theorem evenCapMass_11 : ∀ a : Fin 19, evenCapMassOk (209 + a.val) = true := by
  cega [fast, batch := 19]

end NavierStokes.Nonuniqueness.Ball
