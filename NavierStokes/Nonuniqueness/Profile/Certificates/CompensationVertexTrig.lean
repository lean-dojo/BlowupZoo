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
# The stored table of the compensation vertex cover

Every entry of the stored table equals `trigPi 1024 24`, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `4096` table entries equal `trigPi 1024 24`: cosine in signed `32`-bit slot `2k`
and sine in slot `2k+1`, at phase `k π / 2048` and scale `2^24`. The trigonometric soundness
theorem supplies the approximation to real sine and cosine from this integer identity. -/
theorem compensationVertexTrigTable_eq : ∀ k : Fin 4096,
    signedSlot 32 (2 * k.val) compensationVertexTrigTable = (trigPi 1024 24 k.val).1 ∧
      signedSlot 32 (2 * k.val + 1) compensationVertexTrigTable = (trigPi 1024 24 k.val).2 := by
  cega [fast, batch := 128]

end NavierStokes.SpectralProfile
