/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.TrigTable
public import CAS.Numerics.MatrixPositivity
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params

/-!
# Bounds and guards of the odd certificate of (4.75)

## Motivation

Do the stored tables of the certificate of (4.75) of Hou, Wang and Yang (arXiv:2509.25116v3, p.
43) fit the slots and the bounds that the row checks assume?

## The idea

Six finite tests on the stored integers: the guard of the products, the bounds of the weights, the
rounded eigenvector numerators, the weights against the eigenvalues, and the signs of the
eigenvalues.

## Main results

All for one example.

* `oddK6V_guard`, `oddK6T_le`, `oddK6G_le`, `oddK6Cr_le`, `oddK6T_weight`, `oddK6Lam_pos`.

## Relations

`K6.lean` uses all six as hypotheses of `captureMatrix_nonneg_of_packedChecks`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- All `25` product columns have `1260` signed slots of `107` bits within the guard of `34`
bits. -/
theorem oddK6V_guard :
    ∀ j : Fin 25, signedGuardCheck 107 34 1260 (oddK6V.getNat j.val) = true := by
  cega [fast]

/-- Each weight of the low-rank term is at most `262144`. -/
theorem oddK6T_le : ∀ j : Fin 25, oddK6Tw j.val ≤ 262144 := by
  cega [fast]

/-- Each diagonal weight is at most `4722366482869645213696`. -/
theorem oddK6G_le : ∀ i : Fin 1260, oddK6G i.val ≤ 4722366482869645213696 := by
  cega [fast, batch := 128]

/-- For every row `l` and column `j`, the numerator `Cnum l j 2 ^ p_l` rounded by `48` bits is
at most `1125899906842624` in absolute value. -/
theorem oddK6Cr_le : ∀ l : Fin 1260,
    CAS.Numerics.natAll 25 (fun j ↦ if h : j < 25 then
      Nat.ble (roundShift 48 (oddK6Cnum l ⟨j, h⟩ * 2 ^ oddCapP l)).natAbs 1125899906842624
        else true) = true := by
  cega [fast, batch := 64]

/-- The weights satisfy `t_j λ_j ≤ 2 ^ (16 + 54)` with the numerators `λ_j` of the stored
eigenvalues on the grid `2 ^ (-54)`: `t_j / 2 ^ 16 ≤ 1 / λ̄_j`. -/
theorem oddK6T_weight : ∀ j : Fin 25, (oddK6Tw j.val : ℤ) * oddK6Lam j ≤ 2 ^ (16 + 54) := by
  cega [fast]

/-- The numerators of the stored eigenvalues are positive. -/
theorem oddK6Lam_pos : ∀ j : Fin 25, 0 < oddK6Lam j := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
