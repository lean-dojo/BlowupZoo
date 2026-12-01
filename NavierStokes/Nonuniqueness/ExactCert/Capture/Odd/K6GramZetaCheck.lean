/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6GramZetaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6GramZetaData

/-!
# The norm of the scaled odd eigenvectors

## Motivation

Is the norm of the matrix of the scaled eigenvectors at most `ζ = 1192296/1000000`?

## The idea

The matrix `ζ² I - C̃ᵀ C̃` has an `LDLᵀ` factor up to a diagonally dominant residual; the kernel
checks the dense test on the `25 × 25` integers.

## Main results

* `oddK6zeta_check` (one example).

## Relations

`ldltCheck`, `gramBoundMatrix` (SymLean and PDEAtlas); the factor is `oddK6Lzf`, `oddK6Dzf`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The dense `LDLᵀ` test of `1192296² 2 ^ (2 · 98) I - 1000000² G_ζ` at scale `2 ^ 196`. -/
theorem oddK6zeta_check : ∀ _i : Fin 1, ldltCheck (gramBoundMatrix (fun _ ↦ 1)
    (fun i j ↦ signedSlot 234 j.val (oddK6GzRows i.val))
    (1192296 ^ 2) (1000000 ^ 2) (2 * (98 + 0))) oddK6Lzf oddK6Dzf 196 0 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
