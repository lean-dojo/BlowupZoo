/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params

/-!
# Rows `1235` to `1247` of the odd K₆ factor

One of the 50 shards of the same form, one range of rows per file. The check `oddK6_rows_48` is a
computation that the kernel runs (`cega`). `oddK6_rows` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd K₆ row checks hold at global rows `1235 + i`, for local `i < 13`.
Each check verifies matrix and factor guards, the triangular zero slots and unit
diagonal weight, and the guarded residual row of the shifted low-rank matrix. -/
theorem oddK6_rows_48 : ∀ i : Fin 13,
    ldltRowCheck oddK6Params oddK6Mrow oddK6U.getNat oddK6D (1235 + i.val) = true := by
  cega [fast, batch := 13]

end NavierStokes.Nonuniqueness.Ball
