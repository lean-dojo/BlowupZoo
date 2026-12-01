/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.MassDefs
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.MassDefs

/-!
# Squared norms of the even modes `1212` to `1256`

One of the 46 shards of the same form, one range of modes per file. The check `evenCapMass_45` is a
computation that the kernel runs (`cega`). `evenCapMass_all` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.MassAll` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The even mass check holds at each global mode `1212 + a`, with local index
`a < 45`. It compares the squared-norm enclosure with the tabulated bounds on
the grid `2^(-40)`; the root numerator is rounded from 64 to 32 fractional bits. -/
theorem evenCapMass_45 : ∀ a : Fin 45, evenCapMassOk (1212 + a.val) = true := by
  cega [fast, batch := 45]

end NavierStokes.Nonuniqueness.Ball
