/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6GramZetaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6GramZetaData

/-!
# The norm check of the even capture coefficients

The even capture certificate needs the norm bound `ζ² I - Cᵀ C ⪰ 0` for its 19 scaled coefficient
columns `C`, with `ζ = 4468135 / 1000000`. `evenK6zeta_check` states that the integer matrix of this
inequality, built by `gramBoundMatrix` from the Gram rows `evenK6GzRows`, passes the dense LDLᵀ test
`ldltCheck` at scale `2^198`. The kernel runs the test (`cega [fast]`).
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6`,
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3` and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4` use it for three fields of the
certificate.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The even zeta Gram bound passes the dense LDLᵀ residual test at scale `2^198`.
Its integer matrix is `4468135^2 * 2^(2*(96+3)) * I - 1000000^2 * Gz`; the check
asserts diagonal dominance of the symmetrized factor residual at shift zero. -/
theorem evenK6zeta_check : ∀ _i : Fin 1, ldltCheck (gramBoundMatrix (fun _ ↦ 1)
    (fun i j ↦ signedSlot 246 j.val (evenK6GzRows i.val))
    (4468135 ^ 2) (1000000 ^ 2) (2 * (96 + 3))) evenK6Lzf evenK6Dzf 198 0 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
