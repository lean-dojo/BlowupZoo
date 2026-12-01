/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.Certificate

/-!
# Positive endpoint distance on the right collar cells

Multiplying a moment numerator by `10 - x` removes its endpoint pole.
`positiveDistance j` encloses this distance on the closed collar cell `j`.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right

/-- Positive distance from the support endpoint. -/
def positiveDistance (j : Fin 64) : RationalInterval := (distance j).neg

/-- Closed-cell range for the positive endpoint distance. -/
theorem positiveDistance_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x) :
    (positiveDistance j).MemReal (10 - x) := by
  simpa only [positiveDistance, neg_sub] using neg_sound (distance_mem j hx)

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right
