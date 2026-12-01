/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable2406Part0
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable2406Part1
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable2406Part2
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable2406Part3
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable2406Part4
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable2406Part5
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable2406Part6

/-!
# The stored table at the `β` nodes of the residual rule for `M = 1200`

The seven checked ranges cover every index, so every stored entry equals `trigTable 2406 62` and
the stored integers are within `1` of `2 ^ 62 cos (k π / 4812)` and `2 ^ 62 sin (k π / 4812)`.
These are the `β` nodes `j π / 4812` of the exact residual rule with `2 M + 6 = 2406` intervals
for a candidate with `M = 1200` radial modes.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `9625` stored cosine/sine pairs, decoded from `64`-bit words with offset `2^63`,
are exactly `trigTable 2406 62 k`. Their scale is `2^62` and phase is `k π / 4812`;
this equality identifies the integer table used by its trigonometric soundness theorem. -/
theorem trigTableWords2406_eq :
    ∀ k : Fin (4 * 2406 + 1), pairedWordEntry trigTableWords2406 k = trigTable 2406 62 k := by
  have h01 := rangeAll_append trigTableWords2406_range0 trigTableWords2406_range1
  have h02 := rangeAll_append h01 trigTableWords2406_range2
  have h03 := rangeAll_append h02 trigTableWords2406_range3
  have h04 := rangeAll_append h03 trigTableWords2406_range4
  have h05 := rangeAll_append h04 trigTableWords2406_range5
  have h := rangeAll_append h05 trigTableWords2406_range6
  exact forall_of_rangeAll h

end NavierStokes.SpectralProfile
