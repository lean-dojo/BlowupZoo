/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.WideRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaRows
public import NavierStokes.Nonuniqueness.Profile.ResidualWeights

/-!
# The stored bounds of the stored even fields

The bounds of the angular parts (`angularT`) and of the weighted coefficient sums of the fields
(`coeffBound`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

/-- The bounds of the angular parts. -/
def angularT (κ : ℕ) : ℕ :=
  List.getD [1, 192, 192, 45150, 1, 299, 299] κ 0

/-- The bound of the weighted coefficient sums. -/
def coeffBound : ℕ := 1945122047616800

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
