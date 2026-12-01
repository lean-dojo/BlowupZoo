/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6GramKappaData
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Checks
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6GramKappaData

/-!
# The norm of the weighted products of the odd certificate of (4.75)

## Motivation

Is the norm of `V Λ̄⁻¹` at most `κ = 1269991/1000000`?

## The idea

The matrix `κ² Λ̄² - Vᵀ V` has an `LDLᵀ` factor up to a diagonally dominant residual; the kernel
checks the dense test on the `25 × 25` integers.

## Main results

* `oddK6kappa_check` (one example).

## Relations

`ldltCheck`, `gramBoundMatrix`; the factor is `oddK6Lkf`, `oddK6Dkf`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The dense `LDLᵀ` test of `1269991² 2 ^ (2 · 28) diag(λ²) - 1000000² 2 ^ (2 · 54) G_κ` at
scale `2 ^ 164`. -/
theorem oddK6kappa_check : ∀ _i : Fin 1, ldltCheck (gramBoundMatrix (fun j ↦ oddK6Lam j ^ 2)
    (fun i j ↦ signedSlot 80 j.val (oddK6GkRows i.val))
    (1269991 ^ 2) (1000000 ^ 2 * 2 ^ (2 * 54)) (2 * 28)) oddK6Lkf oddK6Dkf 164 0 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
