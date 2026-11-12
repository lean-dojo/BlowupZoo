/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params

/-!
# Rows `974` to `989` of the even K₆ factor
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The even K₆ row checks hold at global rows `974 + i`, for local `i < 16`.
Each check verifies matrix and factor guards, the triangular zero slots and unit
diagonal weight, and the guarded residual row of the shifted low-rank matrix. -/
theorem evenK6_rows_30 : ∀ i : Fin 16,
    ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat evenK6D (974 + i.val) = true := by
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Ball
