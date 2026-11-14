/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params

/-!
# Rows `1040` to `1054` of the odd K₆ factor
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd K₆ row checks hold at global rows `1040 + i`, for local `i < 15`.
Each check verifies matrix and factor guards, the triangular zero slots and unit
diagonal weight, and the guarded residual row of the shifted low-rank matrix. -/
theorem oddK6_rows_34 : ∀ i : Fin 15,
    ldltRowCheck oddK6Params oddK6Mrow oddK6U.getNat oddK6D (1040 + i.val) = true := by
  cega [fast, batch := 15]

end NavierStokes.Nonuniqueness.Ball
