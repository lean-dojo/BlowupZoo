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
# Outer radial nodes k = 528 to 572 of the fluid compensation inequality

Every outer radial node `k = 4 (12 · 11 + n)`, `n < 12`, passes its guard and the
vertex tests of the blocks that contain it (`fluidOuterNodeCheck`), checked with
`cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- At outer radial nodes `k = 4 (12 * 11 + n)`, `n < 12` (indices
`528` through `572`, step `4`), the node has `cot β = k / 1024`.
Its scaled `H` entries are within `2^61` of biases `2^93` (`2^92` for swirl row `4`), and its
scaled `Y` entries are within `2^60` of `2^79`. At the selected angular vertices of all
containing bands, Sylvester's test checks `G` with diagonal shift
`22 τ * 2^72`, using `128`-bit gradient rows.
Positive band-boundary nodes check the preceding band. -/
theorem fluidOuterNodeCheck_range11 : ∀ n : Fin 12,
    fluidOuterNodeCheck (4 * (12 * 11 + n.val)) = true := by
  cega [fast, batch := 12]

end NavierStokes.SpectralProfile
