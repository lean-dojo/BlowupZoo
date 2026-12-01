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
# The angular fourth moment of the grid coefficients

For each entry, `∑ m, ∑ l, |c m l| k l ^ 4` of the stored grid coefficients `c` equals
`compensationMinimumAngularFourthMoment`, checked with `cega [fast]` on the packed rows.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For each of the six entries, the stored fourth moment equals
`∑ m < 300, ∑ l < 150, |c_ml| (2l + o)^4`, using the signed `80`-bit coefficient numerators
at scale `2^40` and offsets `o = 0, 2, 1, 0, 2, 0` in source order. -/
theorem compensationMinimumAngularFourthMoment_eq : ∀ s : Fin 6,
    compensationMinimumGridFourthMoment s = compensationMinimumAngularFourthMoment s.val := by
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
