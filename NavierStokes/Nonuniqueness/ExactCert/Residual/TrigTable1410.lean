/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410Data
public import CAS.Numerics.Finite
public import CAS.Numerics.Tactic
public import CAS.Numerics.TrigTableWords
meta import CAS.Numerics.TrigTableWords -- shake: keep
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410Data -- shake: keep

/-!
# Every entry of the stored table at the nodes `k π / 2820` is checked

## Motivation

The row program of the residual trusts nothing about its table. Is every stored word the entry
of `trigTable 1410 62` that it stands for?

## The idea

Yes. The kernel computes each of the 5641 entries of `trigTable 1410 62` and compares it with
the stored pair, in five ranges. The entries of `trigTable` are within `1` of `2^62 cos` and
`2^62 sin` by SymLean's soundness theorem, so the stored integers are too.

## Main results

All for one example, the table `N = 1410`.

* `trigTableWords1410_eq`: every stored pair is the entry of `trigTable 1410 62`.
* `trigTableWords1410_sound`: the stored integers are within `1` of `2^62 cos (k π / 2820)` and
  `2^62 sin (k π / 2820)`.

## Relations

Level 8 has the same two theorems for its tables (`trigTableWords612_eq`,
`trigTableWords612_sound` in `Profile/Certificates/TrigTable612.lean`). The soundness is
`CAS.Numerics.pairedWordEntry_trigTable_sound`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open CAS.Numerics

/-- The stored pairs `0 ≤ k < 1129` are the entries of `trigTable 1410 62`. -/
theorem trigTableWords1410_range0 :
    RangeAll (fun k : Fin (4 * 1410 + 1) ↦ pairedWordEntry trigTableWords1410 k =
      trigTable 1410 62 k) 0 1129 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `1129 ≤ k < 2257` are the entries of `trigTable 1410 62`. -/
theorem trigTableWords1410_range1 :
    RangeAll (fun k : Fin (4 * 1410 + 1) ↦ pairedWordEntry trigTableWords1410 k =
      trigTable 1410 62 k) 1129 1128 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `2257 ≤ k < 3385` are the entries of `trigTable 1410 62`. -/
theorem trigTableWords1410_range2 :
    RangeAll (fun k : Fin (4 * 1410 + 1) ↦ pairedWordEntry trigTableWords1410 k =
      trigTable 1410 62 k) 2257 1128 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `3385 ≤ k < 4513` are the entries of `trigTable 1410 62`. -/
theorem trigTableWords1410_range3 :
    RangeAll (fun k : Fin (4 * 1410 + 1) ↦ pairedWordEntry trigTableWords1410 k =
      trigTable 1410 62 k) 3385 1128 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `4513 ≤ k < 5641` are the entries of `trigTable 1410 62`. -/
theorem trigTableWords1410_range4 :
    RangeAll (fun k : Fin (4 * 1410 + 1) ↦ pairedWordEntry trigTableWords1410 k =
      trigTable 1410 62 k) 4513 1128 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- **Every stored pair is the entry of `trigTable 1410 62`**: all 5641 cosine and sine pairs,
decoded from 64-bit words with offset `2^63`. -/
theorem trigTableWords1410_eq :
    ∀ k : Fin (4 * 1410 + 1), pairedWordEntry trigTableWords1410 k = trigTable 1410 62 k := by
  have h01 := rangeAll_append trigTableWords1410_range0 trigTableWords1410_range1
  have h23 := rangeAll_append trigTableWords1410_range2 trigTableWords1410_range3
  have h03 := rangeAll_append h01 h23
  have h := rangeAll_append h03 trigTableWords1410_range4
  exact forall_of_rangeAll h

/-- The stored cosine and sine integers at index `k` are within `1` of `2^62 cos (k π / 2820)`
and `2^62 sin (k π / 2820)`. -/
theorem trigTableWords1410_sound (k : Fin (4 * 1410 + 1)) :
    |((pairedWordEntry trigTableWords1410 k).1 : ℝ) -
        2 ^ 62 * Real.cos (k * Real.pi / (2 * 1410))| ≤ 1 ∧
      |((pairedWordEntry trigTableWords1410 k).2 : ℝ) -
        2 ^ 62 * Real.sin (k * Real.pi / (2 * 1410))| ≤ 1 :=
  pairedWordEntry_trigTable_sound (by norm_num) trigTableWords1410_eq k

end NavierStokes.Nonuniqueness.Exact.Residual
