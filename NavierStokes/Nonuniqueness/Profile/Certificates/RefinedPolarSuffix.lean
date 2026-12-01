/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientData
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.GradientData -- shake: keep

/-!
# Stored polar stencil columns of the refined candidate

The kernel compares every slot of the stored polar columns with three slots of the radial column
of the same mode (`refinedPolarSuffixBlockCheck`, one block of `64` slots per check, and
`refinedPolarSuffixPaddingCheck` for the slots `0` and `1208`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `19` blocks check polar slots `1 ≤ r < 1208` in every one of the `150` columns.
Their signed `1216`-bit values obey `p_r = 4 a_r + (r-3)(a_(r-1) - a_(r+1))` for radial
`768`-bit slots `a`, with natural subtraction in `r-3`. Slots from `1208` on are omitted. -/
theorem refinedPolarSuffixBlockCheck_all (b : Fin 19) : refinedPolarSuffixBlockCheck b = true := by
  revert b
  cega [fast, batch := 1]

/-- In every polar suffix column `l < 150`, the `1216`-bit slots `0` and `1` agree,
and slot `1208` is the zero signed value. These fix the boundary slots of the stored stencil. -/
theorem refinedPolarSuffixPaddingCheck_all (l : Fin 150) :
    refinedPolarSuffixPaddingCheck l = true := by
  revert l
  cega [fast, batch := 50]

end NavierStokes.SpectralProfile
