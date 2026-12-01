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
# Squared norms of the odd modes `628` to `646`

One of the 47 shards of the same form, one range of modes per file. The check `oddCapMass_33` is a
computation that the kernel runs (`cega`). `oddCapMass_all` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.MassAll` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd mass check holds at each global mode `628 + a`, with local index
`a < 19`. It compares the squared-norm enclosure with the tabulated bounds on
the grid `2^(-40)`; the root numerator is rounded from 64 to 32 fractional bits. -/
theorem oddCapMass_33 : ∀ a : Fin 19, oddCapMassOk (628 + a.val) = true := by
  cega [fast, batch := 19]

end NavierStokes.Nonuniqueness.Ball
