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
# Squared norms of the even modes `967` to `1015`

One of the 46 shards of the same form, one range of modes per file. The check `evenCapMass_40` is a
computation that the kernel runs (`cega`). `evenCapMass_all` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.MassAll` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The even mass check holds at each global mode `967 + a`, with local index
`a < 49`. It compares the squared-norm enclosure with the tabulated bounds on
the grid `2^(-40)`; the root numerator is rounded from 64 to 32 fractional bits. -/
theorem evenCapMass_40 : ∀ a : Fin 49, evenCapMassOk (967 + a.val) = true := by
  cega [fast, batch := 49]

end NavierStokes.Nonuniqueness.Ball
