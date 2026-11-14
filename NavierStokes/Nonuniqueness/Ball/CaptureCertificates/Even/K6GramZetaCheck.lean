/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6GramZetaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6GramZetaData

/-!
# The norm check of the even capture coefficients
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
