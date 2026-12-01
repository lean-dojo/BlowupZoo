/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationVertexCheck
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.CompensationVertexCheck -- shake: keep

/-!
# Vertex checks of the compensation matrix, radial nodes 440 to 479

At every vertex of these radial nodes the matrix `(287 / 64) 2 ^ 80 I - V` of the packed vertex
values is positive definite, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- At radial nodes `440 ≤ i < 480`, `ρ = i / 512`, all `1056` tested
`98`-bit slots pass Sylvester's test of `(287 / 64) * 2^80 I - V` for the six packed entries.
These include every angular vertex `θ = j π / 2048`, `j ≤ 1024`; the `1056` tested slots
come from `33` chunks of `32`. The binder `i : Fin 40` is relative to node `440`. -/
theorem compensationVertexNodeCheck_range11 : ∀ i : Fin 40,
    compensationVertexNodeCheck (440 + i.val) = true := by
  cega [fast, batch := 2]

end NavierStokes.SpectralProfile
