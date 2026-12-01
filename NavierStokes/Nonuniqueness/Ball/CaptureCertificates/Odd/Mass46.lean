/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.MassDefs
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.MassDefs

/-!
# Squared norms of the odd modes `1235` to `1259`

One of the 47 shards of the same form, one range of modes per file. The check `oddCapMass_46` is a
computation that the kernel runs (`cega`). `oddCapMass_all` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.MassAll` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd mass check holds at each global mode `1235 + a`, with local index
`a < 25`. It compares the squared-norm enclosure with the tabulated bounds on
the grid `2^(-40)`; the root numerator is rounded from 64 to 32 fractional bits. -/
theorem oddCapMass_46 : ∀ a : Fin 25, oddCapMassOk (1235 + a.val) = true := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Ball
