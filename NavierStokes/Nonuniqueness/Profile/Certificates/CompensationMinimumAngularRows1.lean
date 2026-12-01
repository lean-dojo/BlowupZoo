/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCheck
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCheck -- shake: keep

/-!
# Stored angular rows of the compensation lower bound: EvenSin

Every stored row of the even sines `sin ((2 l + 2) θ)` equals
`compensationMinimumAngularRow`, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `150` stored angular rows of the even sines `sin ((2 l + 2) θ)`
agree with their packed definitions. Each has `2051` biased `116`-bit slots at scale `2^28`,
on the nodes `θ = (κ - 1) π / 4096`, `κ < 2051`. These include one node beyond either endpoint. -/
theorem compensationMinimumAngularRows_eq1 : ∀ l : Fin 150,
    compensationMinimumAngularRowAt 1 l.val = compensationMinimumAngularRow 1 l.val := by
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
