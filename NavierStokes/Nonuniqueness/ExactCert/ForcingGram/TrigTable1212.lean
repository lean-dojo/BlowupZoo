/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FactorNodes
public import CAS.Numerics.Finite
public import CAS.Numerics.Tactic
public import CAS.Numerics.TrigTableWords
meta import CAS.Numerics.TrigTableWords -- shake: keep
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212Data -- shake: keep

/-!
# Every entry of the stored table at the nodes `k π / 2424` is checked

## Motivation

The row programs of the Gram matrix of the fields `F_j^U` of (4.83) trust nothing about their
table. Is every stored word the entry of `trigTable 1212 62` that it stands for, and are the
words sound in the sense of level 8's programs?

## The idea

Yes. The kernel computes each of the 4849 entries of `trigTable 1212 62` and compares it with
the stored pair, in five ranges. The entries of `trigTable` are within `1` of `2^62 cos` and
`2^62 sin` by SymLean's soundness theorem, so the stored integers are too; read as signed slots
of the packed literal this is level 8's `WordsSound 1212`.

## Main results

All for one example, the table `N = 1212`.

* `trigTableWords1212_eq`: every stored pair is the entry of `trigTable 1212 62`.
* `trigTableWords1212_sound`: the stored integers are within `1` of `2^62 cos (k π / 2424)` and
  `2^62 sin (k π / 2424)`.
* `wordsSound_trigTableLiteral1212 : WordsSound 1212 trigTableLiteral1212`: the same for the
  signed slots of the packed literal, the hypothesis of level 8's first stages and of the
  factor theorems of `Exact/Trial/`.

## Relations

Twins: `ExactCert/Residual/TrigTable1410.lean` (mesh `1410`), level 8's
`Profile/Certificates/TrigTable606.lean` with `wordsSound_trigTableLiteral606`
(`Profile/FiniteRank/InteractionTables.lean`). The soundness is
`CAS.Numerics.pairedWordEntry_trigTable_sound`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The stored pairs `0 ≤ k < 970` are the entries of `trigTable 1212 62`. -/
theorem trigTableWords1212_range0 :
    RangeAll (fun k : Fin (4 * 1212 + 1) ↦ pairedWordEntry trigTableWords1212 k =
      trigTable 1212 62 k) 0 970 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `970 ≤ k < 1940` are the entries of `trigTable 1212 62`. -/
theorem trigTableWords1212_range1 :
    RangeAll (fun k : Fin (4 * 1212 + 1) ↦ pairedWordEntry trigTableWords1212 k =
      trigTable 1212 62 k) 970 970 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `1940 ≤ k < 2910` are the entries of `trigTable 1212 62`. -/
theorem trigTableWords1212_range2 :
    RangeAll (fun k : Fin (4 * 1212 + 1) ↦ pairedWordEntry trigTableWords1212 k =
      trigTable 1212 62 k) 1940 970 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `2910 ≤ k < 3880` are the entries of `trigTable 1212 62`. -/
theorem trigTableWords1212_range3 :
    RangeAll (fun k : Fin (4 * 1212 + 1) ↦ pairedWordEntry trigTableWords1212 k =
      trigTable 1212 62 k) 2910 970 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `3880 ≤ k < 4849` are the entries of `trigTable 1212 62`. -/
theorem trigTableWords1212_range4 :
    RangeAll (fun k : Fin (4 * 1212 + 1) ↦ pairedWordEntry trigTableWords1212 k =
      trigTable 1212 62 k) 3880 969 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- **Every stored pair is the entry of `trigTable 1212 62`**: all 4849 cosine and sine pairs,
decoded from 64-bit words with offset `2^63`. -/
theorem trigTableWords1212_eq :
    ∀ k : Fin (4 * 1212 + 1), pairedWordEntry trigTableWords1212 k = trigTable 1212 62 k := by
  have h01 := rangeAll_append trigTableWords1212_range0 trigTableWords1212_range1
  have h23 := rangeAll_append trigTableWords1212_range2 trigTableWords1212_range3
  have h03 := rangeAll_append h01 h23
  have h := rangeAll_append h03 trigTableWords1212_range4
  exact forall_of_rangeAll h

/-- The stored cosine and sine integers at index `k` are within `1` of `2^62 cos (k π / 2424)`
and `2^62 sin (k π / 2424)`. -/
theorem trigTableWords1212_sound (k : Fin (4 * 1212 + 1)) :
    |((pairedWordEntry trigTableWords1212 k).1 : ℝ) -
        2 ^ 62 * Real.cos (k * Real.pi / (2 * 1212))| ≤ 1 ∧
      |((pairedWordEntry trigTableWords1212 k).2 : ℝ) -
        2 ^ 62 * Real.sin (k * Real.pi / (2 * 1212))| ≤ 1 :=
  pairedWordEntry_trigTable_sound (by norm_num) trigTableWords1212_eq k

/-- Every entry of the word tree is the pair of signed 64-bit slots at the indices `2k` and
`2k + 1` of the packed literal. -/
theorem pairedWordEntry_trigTableWords1212 (k : Fin (4 * 1212 + 1)) :
    pairedWordEntry trigTableWords1212 k = (signedSlot 64 (2 * k) trigTableLiteral1212,
      signedSlot 64 (2 * k + 1) trigTableLiteral1212) := by
  rw [pairedWordEntry, trigTableWords1212, Binary64WordTree.get_ofPacked,
    Binary64WordTree.get_ofPacked, offsetWordValue_eq_signedSlot, offsetWordValue_eq_signedSlot]

/-- **The stored words of the mesh `1212` are sound**: the signed slots `2k` and `2k + 1` of the
packed literal are within one unit of `2^62 cos (k π / 2424)` and `2^62 sin (k π / 2424)`, for
`k ≤ 4 · 1212`. -/
theorem wordsSound_trigTableLiteral1212 : WordsSound 1212 trigTableLiteral1212 := by
  intro k hk
  have := trigTableWords1212_sound ⟨k, Nat.lt_succ_of_le hk⟩
  rw [pairedWordEntry_trigTableWords1212] at this
  exact this

end NavierStokes.Nonuniqueness.Exact.November
