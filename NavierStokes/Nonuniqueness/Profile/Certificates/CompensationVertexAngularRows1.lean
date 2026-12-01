/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationVertexTables
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.CompensationVertexTables -- shake: keep

/-!
# Stored angular rows of the compensation vertex cover: even sines

Every stored row equals `compensationVertexAngularRow`, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `150` stored rows of the even sines `sin((2l+2)θ)` equal their packed definitions.
Each row has `1025` biased `98`-bit slots at scale `2^24`, on the angular vertices
`θ_j = j π / 2048`, `j ≤ 1024`, read from the stored trigonometric table. -/
theorem compensationVertexAngularRows_eq1 : ∀ l : Fin 150,
    compensationVertexAngularRowAt 1 l.val = compensationVertexAngularRow 1 l.val := by
  cega [fast, batch := 2]

end NavierStokes.SpectralProfile
