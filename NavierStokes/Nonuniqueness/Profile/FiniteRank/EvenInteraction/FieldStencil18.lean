/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Bounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.WideRows -- shake: keep

/-!
# The data rows of the stored even field 18

The wide rows pass `fieldRowsCheck`: sizes, slot bounds and the polar rows as the stencil of
the radial rows (`cega [fast]`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The 300 radial and swirl rows and 301 polar rows of stored even field `18` fit 150 signed
127-bit slots, have absolute entries at most `2^44`, and satisfy the polar overwrite stencil of the
radial coefficients. -/
theorem fieldRows_check18 :
    fieldRowsCheck 300 150 127 (2 ^ 44) (evenRad 18) (evenPol 18) (evenSw 18) = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
