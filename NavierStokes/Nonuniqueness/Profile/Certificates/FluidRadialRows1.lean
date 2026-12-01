/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationTables
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.FluidCompensationTables -- shake: keep

/-!
# Radial data rows 400 to 799 of the gradient certificate

Every stored radial row holds the grid numerators of the words of its refined
coefficients, each at most `2 ^ 140` (`fluidDataRowCheck`), checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Refined radial rows `400 ≤ m ≤ 799` agree exactly with their stored grid numerators
at scale `2^136`. Each row has `150` signed `232`-bit slots satisfying the `141`-bit guard,
so every numerator has absolute value at most `2^140`. The binder is relative to row `400`. -/
theorem fluidRadialRowCheck_range1 : ∀ m : Fin 400,
    fluidDataRowCheck (fluidRadialRowAt (400 * 1 + m.val))
      (refinedRadialWordRows.getNat (400 * 1 + m.val)) = true := by
  cega [fast, batch := 50]

end NavierStokes.SpectralProfile
