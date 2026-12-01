/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6GramKappaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6GramKappaData

/-!
# The norm check of the scaled products of the odd K₆ certificate

The odd K₆ certificate needs the norm bound `κ² Λ² - Vᵀ V ⪰ 0` for its 25 product columns `V`, with
`κ = 4510907 / 1000000` and `Λ` the diagonal of the capture eigenvalues. `oddK6kappa_check` states
that the integer matrix of this inequality, built by `gramBoundMatrix` from `oddK6Lam` and the Gram
rows `oddK6GkRows`, passes the dense LDLᵀ test `ldltCheck` at scale `2^264`. The kernel runs the
test (`cega [fast]`), and `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6` uses it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd kappa Gram bound passes the dense LDLᵀ residual test at scale `2^264`.
Its matrix is `4510907^2 * 2^(2*24) * diag(Lam^2) - 1000000^2 * 2^(2*108) * Gk`;
the check asserts symmetrized residual diagonal dominance at shift zero. -/
theorem oddK6kappa_check : ∀ _i : Fin 1, ldltCheck (gramBoundMatrix (fun j ↦ oddK6Lam j ^ 2)
    (fun i j ↦ signedSlot 76 j.val (oddK6GkRows i.val))
    (4510907 ^ 2) (1000000 ^ 2 * 2 ^ (2 * 108)) (2 * 24)) oddK6Lkf oddK6Dkf 264 0 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
