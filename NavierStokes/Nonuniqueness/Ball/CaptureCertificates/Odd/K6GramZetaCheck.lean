/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6GramZetaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6GramZetaData

/-!
# The norm check of the odd capture coefficients

The odd capture certificate needs the norm bound `ζ² I - Cᵀ C ⪰ 0` for its 25 scaled coefficient
columns `C`, with `ζ = 4226225 / 1000000`. `oddK6zeta_check` states that the integer matrix of this
inequality, built by `gramBoundMatrix` from the Gram rows `oddK6GzRows`, passes the dense LDLᵀ test
`ldltCheck` at scale `2^192`. The kernel runs the test (`cega [fast]`).
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6`,
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3` and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4` use it for three fields of the
certificate.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd zeta Gram bound passes the dense LDLᵀ residual test at scale `2^192`.
Its integer matrix is `4226225^2 * 2^(2*(96+0)) * I - 1000000^2 * Gz`; the check
asserts diagonal dominance of the symmetrized factor residual at shift zero. -/
theorem oddK6zeta_check : ∀ _i : Fin 1, ldltCheck (gramBoundMatrix (fun _ ↦ 1)
    (fun i j ↦ signedSlot 234 j.val (oddK6GzRows i.val))
    (4226225 ^ 2) (1000000 ^ 2) (2 * (96 + 0))) oddK6Lzf oddK6Dzf 192 0 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
