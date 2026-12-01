/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.AmplificationCheck

/-!
# The sandwich check of the amplification certificate of the frozen odd fields

`g B - B A B ⪰ 0` for `B = E + 25 eE 1` and `A = Q + 25 eQ 1` at `2^-30`, `g = ampG / 2^30`,
checked by `cega [fast]` (`amp_tG_check`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Eigenvalue

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant

set_option maxHeartbeats 1000000 in
-- Dense 25 × 25 integer-matrix checks at about 250 bits exceed the default heartbeat limit.
/-- The amplification certificate. -/
theorem amp_tG_check : sandwichCheck (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ))
    (shiftDiagNumerator ampE ((25 : ℕ) * ampEE)) ampBA ampL ampD ampG 30 30 30 0 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Eigenvalue
