/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.NextData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.NextData

/-!
# The kernel checks of the next odd eigenvalue from below

## Motivation

Is the quotient `xᵀ A x / xᵀ B x` of the new odd vector above `7267/16384` with room, and is the
vector nearly `B`-orthogonal to the `25` stored eigenvectors?

## The idea

Finite tests on integers: the two limb rows of the product with the centre; the size of the
numerators; one inequality for the gap `xᵀ (A - δ B) x ≥ 1/10000`, with the envelope of the
pairing matrix and the upper energies; the bound `2` of `xᵀ B x`; the bound `64` of the stored
eigenvalues; and for each stored eigenvector the bound `10⁻⁶` of its `B`-product with the new
vector, with the width of the energies.

## Main results

All for one example.

* `oddNextT_check`, `oddNextXt_le`, `oddNextGap_check`, `oddNextSB_le`, `oddNextLam_le`.
* `oddNextCross_check_00` to `oddNextCross_check_24`.

## Relations

The sums are `oddNextTLit`, `oddNextXt`, `oddNextG0`, `oddNextIM`, `oddNextIA`, `oddNextIL`,
`oddNextSB`, `oddNextBJ`, `oddNextWJ` (`NextData.lean`) and `oddSumLam` (`SumData.lean`).
`Next.lean` uses the checks in `oddNextT_eq`, `oddNext_gap`, `oddNext_bprod_le`,
`oddEigenvalue_le` and `oddNext_cross`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The two limb rows are the exact packed products of the centre with the limbs of the new
vector. -/
theorem oddNextT_check : ∀ r : Fin 2,
    slot (107 * 1260) r.val oddNextTLit = oddNextTRow r.val := by
  cega [fast, batch := 1]

/-- Every scaled numerator of the new vector is at most `2 ^ 98` in absolute value. -/
theorem oddNextXt_le : ∀ k : Fin 1260, (oddNextXt k.val).natAbs ≤ 2 ^ (2 * 49) := by
  cega [fast, batch := 128]

/-- **The gap of the new vector in integers**: the Gram entry of the centre minus the envelope
of the pairing matrix, over `2 ^ 464`, is at least `7267 / 2 ^ 14` times the upper bound of
`xᵀ B x`, plus `1/10000`. -/
theorem oddNextGap_check : ∀ _i : Fin 1,
    ((2 ^ 464 * (10000 * 7267 * oddNextSB + 200 * 2 ^ 202 * 2 ^ (2 * 98 + 14)) : ℕ) : ℤ) ≤
      ((10000 * (200 * 2 ^ 202) * 2 ^ (2 * 98 + 14) : ℕ) : ℤ) *
        (oddNextG0 * ((2 ^ 228 : ℕ) : ℤ) -
          ((955393 * oddNextIM * oddNextIM * 2 ^ 0 +
            2 * oddNextIA * oddNextIA * 2 ^ 42 +
            oddNextIL * oddNextIL * 2 ^ 228 : ℕ) : ℤ)) := by
  cega [fast]

/-- The upper bound of `xᵀ B x` is at most `2`. -/
theorem oddNextSB_le : ∀ _i : Fin 1, oddNextSB ≤ 2 * (200 * 2 ^ 202 * 2 ^ (2 * 98)) := by
  cega [fast]

/-- The stored eigenvalues are at most `64`. -/
theorem oddNextLam_le : ∀ j : Fin 25, oddSumLam j.val ≤ 64 * 2 ^ 54 := by
  cega [fast]

/-- The `B`-product of the stored eigenvector `0` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_00 : ∀ j : Fin 25, 0 ≤ j.val → j.val < 1 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `1` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_01 : ∀ j : Fin 25, 1 ≤ j.val → j.val < 2 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `2` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_02 : ∀ j : Fin 25, 2 ≤ j.val → j.val < 3 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `3` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_03 : ∀ j : Fin 25, 3 ≤ j.val → j.val < 4 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `4` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_04 : ∀ j : Fin 25, 4 ≤ j.val → j.val < 5 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `5` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_05 : ∀ j : Fin 25, 5 ≤ j.val → j.val < 6 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `6` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_06 : ∀ j : Fin 25, 6 ≤ j.val → j.val < 7 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `7` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_07 : ∀ j : Fin 25, 7 ≤ j.val → j.val < 8 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `8` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_08 : ∀ j : Fin 25, 8 ≤ j.val → j.val < 9 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `9` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_09 : ∀ j : Fin 25, 9 ≤ j.val → j.val < 10 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `10` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_10 : ∀ j : Fin 25, 10 ≤ j.val → j.val < 11 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `11` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_11 : ∀ j : Fin 25, 11 ≤ j.val → j.val < 12 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `12` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_12 : ∀ j : Fin 25, 12 ≤ j.val → j.val < 13 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `13` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_13 : ∀ j : Fin 25, 13 ≤ j.val → j.val < 14 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `14` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_14 : ∀ j : Fin 25, 14 ≤ j.val → j.val < 15 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `15` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_15 : ∀ j : Fin 25, 15 ≤ j.val → j.val < 16 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `16` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_16 : ∀ j : Fin 25, 16 ≤ j.val → j.val < 17 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `17` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_17 : ∀ j : Fin 25, 17 ≤ j.val → j.val < 18 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `18` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_18 : ∀ j : Fin 25, 18 ≤ j.val → j.val < 19 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `19` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_19 : ∀ j : Fin 25, 19 ≤ j.val → j.val < 20 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `20` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_20 : ∀ j : Fin 25, 20 ≤ j.val → j.val < 21 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `21` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_21 : ∀ j : Fin 25, 21 ≤ j.val → j.val < 22 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `22` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_22 : ∀ j : Fin 25, 22 ≤ j.val → j.val < 23 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `23` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_23 : ∀ j : Fin 25, 23 ≤ j.val → j.val < 24 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

/-- The `B`-product of the stored eigenvector `24` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem oddNextCross_check_24 : ∀ j : Fin 25, 24 ≤ j.val → j.val < 25 →
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Exact.November
