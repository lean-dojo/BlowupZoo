/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationCheck
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.FluidCompensationCheck -- shake: keep

/-!
# Inner radial nodes i = 1998 to 2014 of the fluid compensation inequality

Every inner radial node `i = 2 (9 · 111 + n)`, `n < 9`, passes its guard and the
vertex tests of the blocks that contain it (`fluidInnerNodeCheck`), checked with
`cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- At inner radial nodes `i = 2 (9 * 111 + n)`, `n < 9` (indices
`1998` through `2014`, step `2`), the node has `tan β = i / 1408`.
Its scaled `H` entries are within `2^61` of biases `2^93` (`2^92` for swirl row `4`), and its
scaled `Y` entries are within `2^60` of `2^79`. At the selected angular vertices of all
containing bands, Sylvester's test checks `22 Q + G` with diagonal shift
`22 τ * 2^72`, using `128`-bit gradient rows and `116`-bit compensation rows.
Positive band-boundary nodes check the preceding band. -/
theorem fluidInnerNodeCheck_range111 : ∀ n : Fin 9,
    fluidInnerNodeCheck (2 * (9 * 111 + n.val)) = true := by
  cega [fast, batch := 9]

end NavierStokes.SpectralProfile
