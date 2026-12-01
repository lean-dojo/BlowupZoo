/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RefinedResidualData
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.RefinedResidualData -- shake: keep

/-!
# Rows 0 to 399 of the refined pressure data rows

Each stored row holds the truncated numerators of its words, at most `2 ^ 125` (`cega [fast]`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Refined pressure rows `0 ≤ m < 400` contain the `150` binary64
coefficients truncated toward zero on the grid `2^-120`, in signed `224`-bit slots.
Every integer numerator has absolute value at most `2^125`; the local range index is relative
to row `0`. -/
theorem refinedPressureRows_range0 : RangeAll (fun m : Fin 1200 ↦
    dataRowCheck (refinedPressureRow m) (refinedPressureWordRows.getNat m) = true) 0 400 := by
  unfold RangeAll
  cega [fast, batch := 20]

end NavierStokes.SpectralProfile
