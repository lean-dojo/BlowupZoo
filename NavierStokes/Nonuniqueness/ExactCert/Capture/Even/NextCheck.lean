/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.NextData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.NextData

/-!
# The kernel checks of the next even eigenvalue from below

## Motivation

Is the quotient `xᵀ A x / xᵀ B x` of the new even vector above `7349/16384` with room, and is the
vector nearly `B`-orthogonal to the `18` stored eigenvectors?

## The idea

Finite tests on integers: the two limb rows of the product with the centre; the size of the
numerators; one inequality for the gap `xᵀ (A - δ B) x ≥ 1/10000`, with the envelope of the
pairing matrix and the upper energies; the bound `2` of `xᵀ B x`; the bound `64` of the stored
eigenvalues; and for each stored eigenvector the bound `10⁻⁶` of its `B`-product with the new
vector, with the width of the energies.

## Main results

All for one example.

* `evenNextT_check`, `evenNextXt_le`, `evenNextGap_check`, `evenNextSB_le`, `evenNextLam_le`.
* `evenNextCross_check_00` to `evenNextCross_check_17`.

## Relations

The sums are `evenNextTLit`, `evenNextXt`, `evenNextG0`, `evenNextIM`, `evenNextIA`, `evenNextIL`,
`evenNextSB`, `evenNextBJ`, `evenNextWJ` (`NextData.lean`) and `evenSumLam` (`SumData.lean`).
`Next.lean` uses the checks in `evenNextT_eq`, `evenNext_gap`, `evenNext_bprod_le`,
`evenEigenvalue_le` and `evenNext_cross`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The two limb rows are the exact packed products of the centre with the limbs of the new
vector. -/
theorem evenNextT_check : ∀ r : Fin 2,
    slot (104 * 1257) r.val evenNextTLit = evenNextTRow r.val := by
  cega [fast, batch := 1]

/-- Every scaled numerator of the new vector is at most `2 ^ 100` in absolute value. -/
theorem evenNextXt_le : ∀ k : Fin 1257, (evenNextXt k.val).natAbs ≤ 2 ^ (2 * 50) := by
  cega [fast, batch := 128]

/-- **The gap of the new vector in integers**: the Gram entry of the centre minus the envelope
of the pairing matrix, over `2 ^ 462`, is at least `7349 / 2 ^ 14` times the upper bound of
`xᵀ B x`, plus `1/10000`. -/
theorem evenNextGap_check : ∀ _i : Fin 1,
    ((2 ^ 462 * (10000 * 7349 * evenNextSB + 200 * 2 ^ 202 * 2 ^ (2 * 97 + 14)) : ℕ) : ℤ) ≤
      ((10000 * (200 * 2 ^ 202) * 2 ^ (2 * 97 + 14) : ℕ) : ℤ) *
        (evenNextG0 * ((2 ^ 222 : ℕ) : ℤ) -
          ((955393 * evenNextIM * evenNextIM * 2 ^ 0 +
            2 * evenNextIA * evenNextIA * 2 ^ 42 +
            evenNextIL * evenNextIL * 2 ^ 222 : ℕ) : ℤ)) := by
  cega [fast]

/-- The upper bound of `xᵀ B x` is at most `2`. -/
theorem evenNextSB_le : ∀ _i : Fin 1, evenNextSB ≤ 2 * (200 * 2 ^ 202 * 2 ^ (2 * 97)) := by
  cega [fast]

/-- The stored eigenvalues are at most `64`. -/
theorem evenNextLam_le : ∀ j : Fin 18, evenSumLam j.val ≤ 64 * 2 ^ 54 := by
  cega [fast]

/-- The `B`-product of the stored eigenvector `0` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_00 : ∀ j : Fin 18, 0 ≤ j.val → j.val < 1 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `1` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_01 : ∀ j : Fin 18, 1 ≤ j.val → j.val < 2 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `2` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_02 : ∀ j : Fin 18, 2 ≤ j.val → j.val < 3 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `3` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_03 : ∀ j : Fin 18, 3 ≤ j.val → j.val < 4 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `4` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_04 : ∀ j : Fin 18, 4 ≤ j.val → j.val < 5 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `5` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_05 : ∀ j : Fin 18, 5 ≤ j.val → j.val < 6 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `6` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_06 : ∀ j : Fin 18, 6 ≤ j.val → j.val < 7 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `7` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_07 : ∀ j : Fin 18, 7 ≤ j.val → j.val < 8 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `8` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_08 : ∀ j : Fin 18, 8 ≤ j.val → j.val < 9 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `9` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_09 : ∀ j : Fin 18, 9 ≤ j.val → j.val < 10 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `10` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_10 : ∀ j : Fin 18, 10 ≤ j.val → j.val < 11 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `11` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_11 : ∀ j : Fin 18, 11 ≤ j.val → j.val < 12 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `12` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_12 : ∀ j : Fin 18, 12 ≤ j.val → j.val < 13 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `13` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_13 : ∀ j : Fin 18, 13 ≤ j.val → j.val < 14 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `14` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_14 : ∀ j : Fin 18, 14 ≤ j.val → j.val < 15 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `15` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_15 : ∀ j : Fin 18, 15 ≤ j.val → j.val < 16 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `16` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_16 : ∀ j : Fin 18, 16 ≤ j.val → j.val < 17 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

/-- The `B`-product of the stored eigenvector `17` with the new vector is at most `10⁻⁶`. One
column for each theorem, inside the default heartbeat limit of a declaration. -/
theorem evenNextCross_check_17 : ∀ j : Fin 18, 17 ≤ j.val → j.val < 18 →
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
