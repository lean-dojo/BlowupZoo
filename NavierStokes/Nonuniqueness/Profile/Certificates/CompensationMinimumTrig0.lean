/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumTrig
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.CompensationMinimumTrig -- shake: keep

/-!
# The cosine table of the compensation lower bound, entries 0 to 4095

Every stored entry equals the cosine of `trigPi 2048 28`, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Cosine-table entries `0 ≤ j < 4096` decode from signed `32`-bit slots to
`(trigPi 2048 28 j).1`, the integer cosine approximation at scale `2^28` and phase `j π / 4096`.
The binder `k < 4096` is relative to table index `0`. -/
theorem compensationMinimumCosTable_eq0 : ∀ k : Fin 4096,
    signedSlot 32 (0 + k.val) compensationMinimumCosTable =
      (trigPi 2048 28 (0 + k.val)).1 := by
  cega [fast, batch := 128]

end NavierStokes.SpectralProfile
