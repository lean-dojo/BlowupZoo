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
# Rows 30 to 39 of the stored conversion tables of the gradient certificate

The six stored conversion tables are their definitions and every entry is at most
`2 ^ 89` (`fluidConversionCheck`), checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For angular indices `30 ≤ l < 40`, all six stored conversion rows equal their
definitions at scale `2^80` in `160`-bit slots, with absolute entries at most `2^89`.
The `Y`, `DY`, `Pol`, `DPol` and `CPolS` rows have `151` slots; `SwD` has `150`.
The binder is relative to angular index `30`. -/
theorem fluidConversionCheck_range3 : ∀ l : Fin 10,
    fluidConversionCheck (30 + l.val) = true := by
  cega [fast, batch := 5]

end NavierStokes.SpectralProfile
