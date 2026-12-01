/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCheck
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCheck -- shake: keep

/-!
# Checks of the compensation lower bound, half bands 101 to 107

Every block of these half bands (half `h % 2` of radial band `h / 2`) passes its vertex tests
and the bounds of its second differences, checked with `cega [fast]`, one half band per kernel
declaration.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Half bands `101 ≤ h < 108` check half `h % 2` of radial band `h / 2`.
For `p = h / 2`, `s = h % 2`, the even nodes `32p + 16s + 2j`, `j ≤ 8`, satisfy the six
entries' radial-step-`2` and angular-step-`1` second-difference bounds and the selected vertex
tests of all `64` angular blocks. Marked bands also test odd nodes `32p + 16s + 2j + 1`, `j < 8`.
The local binder is relative to half band `101`. -/
theorem compensationMinimumRowCheck_range15 : ∀ h : Fin 7,
    compensationMinimumRowCheck (101 + h.val) = true := by
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
