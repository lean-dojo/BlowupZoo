/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Bounds
public import CAS.Numerics.Tactic

/-!
# The checks of the angular rows 980 to 1049

Every angular row of the index range passes `angularRowCheck` against the stored words of the
rule in `θ` (`cega`, in the kernel).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

/-- For `980 ≤ i < 1050`, angular row `(i / 150, i % 150)` fits its 613 slots and coefficient
budgets, and each value is within two integer units of the truncated angular combination at scale
`2^82`. -/
theorem thetaRows_range14 : RangeAll (fun i : Fin 1050 ↦ angularRowCheck 150 612 352
    400 (2 ^ 230) (angularT (i / 150)) 82 233 (2 ^ 99) (i / 150) (i % 150)
    (thetaRow (i / 150) (i % 150)) thetaNodeRow = true) 980 70 := by
  unfold RangeAll
  cega [batch := 10]

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
