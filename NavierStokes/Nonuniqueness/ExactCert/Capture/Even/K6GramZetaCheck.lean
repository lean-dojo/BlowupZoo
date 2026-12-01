/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramZetaData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramZetaData

/-!
# The norm of the scaled even eigenvectors

## Motivation

Is the norm of the matrix of the scaled eigenvectors at most `ζ = 1260503/1000000`?

## The idea

The matrix `ζ² I - C̃ᵀ C̃` has an `LDLᵀ` factor up to a diagonally dominant residual; the kernel
checks the dense test on the `18 × 18` integers.

## Main results

* `evenK6zeta_check` (one example).

## Relations

`ldltCheck`, `gramBoundMatrix` (SymLean and PDEAtlas); the factor is `evenK6Lzf`, `evenK6Dzf`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The dense `LDLᵀ` test of `1260503² 2 ^ (2 · 100) I - 1000000² G_ζ` at scale `2 ^ 200`. -/
theorem evenK6zeta_check : ∀ _i : Fin 1, ldltCheck (gramBoundMatrix (fun _ ↦ 1)
    (fun i j ↦ signedSlot 244 j.val (evenK6GzRows i.val))
    (1260503 ^ 2) (1000000 ^ 2) (2 * (97 + 3))) evenK6Lzf evenK6Dzf 200 0 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
