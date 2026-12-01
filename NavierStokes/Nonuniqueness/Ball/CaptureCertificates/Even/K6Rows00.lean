/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params

/-!
# Rows `0` to `177` of the even K₆ factor

One of the 50 shards of the same form, one range of rows per file. The check `evenK6_rows_00` is a
computation that the kernel runs (`cega`). `evenK6_rows` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The even K₆ row checks hold at global rows `0 + i`, for local `i < 178`.
Each check verifies matrix and factor guards, the triangular zero slots and unit
diagonal weight, and the guarded residual row of the shifted low-rank matrix. -/
theorem evenK6_rows_00 : ∀ i : Fin 178,
    ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat evenK6D (0 + i.val) = true := by
  cega [fast, batch := 178]

end NavierStokes.Nonuniqueness.Ball
