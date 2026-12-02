/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008Data
public import CAS.Numerics.Finite
public import CAS.Numerics.Tactic
public import CAS.Numerics.TrigTableWords
meta import CAS.Numerics.TrigTableWords -- shake: keep
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008Data -- shake: keep

/-!
# Every entry of the stored table at the nodes `k π / 4016` is checked

## Motivation

The row program of the eigenpair residual and the weights of the period rule read the cosines and
sines of the `β` nodes from the literal `trigTableLiteral2008`, and trust nothing about it. Is every
stored word the entry of `trigTable 2008 62` that it stands for?

## The idea

Yes. The kernel computes each of the 8033 entries of `trigTable 2008 62` and compares it with the
stored pair, in 8 ranges of at most 1005 entries, one declaration for each range. The entries of
`trigTable` are within `1` of `2^62 cos` and `2^62 sin` by SymLean's soundness theorem, so the
stored integers are too.

## Main results

All for one example, the table `N = 2008`.

* `trigTableWords2008_ofPacked`: the lookup tree is the tree of the packed literal (the hypothesis
  `hlit`).
* `trigTableWords2008_eq`: every stored pair is the entry of `trigTable 2008 62` (the hypothesis
  `hwords`).
* `trigTableWords2008_sound`: the stored integers are within `1` of `2^62 cos (k π / 4016)` and
  `2^62 sin (k π / 4016)`.

## Relations

The (4.65) certificate has the same theorems for its table (`trigTableWords1410_eq`,
`trigTableWords1410_sound` in `ExactCert/Residual/TrigTable1410.lean`), and level 8 for its tables
(`Profile/Certificates/TrigTable2406.lean`). The soundness is
`CAS.Numerics.pairedWordEntry_trigTable_sound`. The two first theorems are the hypotheses `hlit`,
`hwords` of `quarterPeriodWeight_mem_enclosure` (`EigenResidual.PeriodWeights`), of
`EigenResidual.FactorRows` and of `EigenResidual.FactorChain`.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics

/-- The stored pairs `0 ≤ k < 1005` are the entries of `trigTable 2008 62`. -/
theorem trigTableWords2008_range0 :
    RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k) 0 1005 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `1005 ≤ k < 2010` are the entries of `trigTable 2008 62`. -/
theorem trigTableWords2008_range1005 :
    RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k) 1005 1005 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `2010 ≤ k < 3015` are the entries of `trigTable 2008 62`. -/
theorem trigTableWords2008_range2010 :
    RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k) 2010 1005 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `3015 ≤ k < 4020` are the entries of `trigTable 2008 62`. -/
theorem trigTableWords2008_range3015 :
    RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k) 3015 1005 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `4020 ≤ k < 5025` are the entries of `trigTable 2008 62`. -/
theorem trigTableWords2008_range4020 :
    RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k) 4020 1005 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `5025 ≤ k < 6030` are the entries of `trigTable 2008 62`. -/
theorem trigTableWords2008_range5025 :
    RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k) 5025 1005 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `6030 ≤ k < 7035` are the entries of `trigTable 2008 62`. -/
theorem trigTableWords2008_range6030 :
    RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k) 6030 1005 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The stored pairs `7035 ≤ k < 8033` are the entries of `trigTable 2008 62`. -/
theorem trigTableWords2008_range7035 :
    RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k) 7035 998 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- The lookup tree of the stored table is the tree of the packed literal `trigTableLiteral2008`, by
definition: the hypothesis `hlit` of the theorems that read the literal through `betaWord`. -/
theorem trigTableWords2008_ofPacked :
    trigTableWords2008 = Binary64WordTree.ofPacked 64 (2 * (4 * 2008 + 1)) trigTableLiteral2008 :=
  rfl

/-- **Every stored pair is the entry of `trigTable 2008 62`**: all 8033 cosine and sine pairs,
decoded from 64-bit words with offset `2^63`. This is the hypothesis `hwords` of the theorems that
read the literal. -/
theorem trigTableWords2008_eq :
    ∀ k : Fin (4 * 2008 + 1), pairedWordEntry trigTableWords2008 k = trigTable 2008 62 k := by
  have h0 : RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k)
      0 2010 := rangeAll_append trigTableWords2008_range0 trigTableWords2008_range1005
  have h1 : RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k)
      2010 2010 := rangeAll_append trigTableWords2008_range2010 trigTableWords2008_range3015
  have h2 : RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k)
      0 4020 := rangeAll_append h0 h1
  have h3 : RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k)
      4020 2010 := rangeAll_append trigTableWords2008_range4020 trigTableWords2008_range5025
  have h4 : RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k)
      6030 2003 := rangeAll_append trigTableWords2008_range6030 trigTableWords2008_range7035
  have h5 : RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k)
      4020 4013 := rangeAll_append h3 h4
  have h6 : RangeAll (fun k : Fin (4 * 2008 + 1) ↦ pairedWordEntry trigTableWords2008 k =
      trigTable 2008 62 k)
      0 8033 := rangeAll_append h2 h5
  exact forall_of_rangeAll h6

/-- The stored cosine and sine integers at index `k` are within `1` of `2^62 cos (k π / 4016)` and
`2^62 sin (k π / 4016)`. -/
theorem trigTableWords2008_sound (k : Fin (4 * 2008 + 1)) :
    |((pairedWordEntry trigTableWords2008 k).1 : ℝ) -
        2 ^ 62 * Real.cos (k * Real.pi / (2 * 2008))| ≤ 1 ∧
      |((pairedWordEntry trigTableWords2008 k).2 : ℝ) -
        2 ^ 62 * Real.sin (k * Real.pi / (2 * 2008))| ≤ 1 :=
  pairedWordEntry_trigTable_sound (by norm_num) trigTableWords2008_eq k

end NavierStokes.Nonuniqueness.Exact.EigenResidual
