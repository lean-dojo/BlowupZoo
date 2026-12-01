/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows -- shake: keep

/-!
# The enclosures of the weights of the period rule are checked, nodes 7781 to 8031

## Motivation

Are the stored pairs of the nodes 7781 to 8031 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range7781` (one example): the nodes `7781` to `7788`.
* `eigenWeights_range7789` (one example): the nodes `7789` to `7796`.
* `eigenWeights_range7797` (one example): the nodes `7797` to `7804`.
* `eigenWeights_range7805` (one example): the nodes `7805` to `7812`.
* `eigenWeights_range7813` (one example): the nodes `7813` to `7820`.
* `eigenWeights_range7821` (one example): the nodes `7821` to `7828`.
* `eigenWeights_range7829` (one example): the nodes `7829` to `7836`.
* `eigenWeights_range7837` (one example): the nodes `7837` to `7844`.
* `eigenWeights_range7845` (one example): the nodes `7845` to `7852`.
* `eigenWeights_range7853` (one example): the nodes `7853` to `7860`.
* `eigenWeights_range7861` (one example): the nodes `7861` to `7868`.
* `eigenWeights_range7869` (one example): the nodes `7869` to `7876`.
* `eigenWeights_range7877` (one example): the nodes `7877` to `7884`.
* `eigenWeights_range7885` (one example): the nodes `7885` to `7892`.
* `eigenWeights_range7893` (one example): the nodes `7893` to `7900`.
* `eigenWeights_range7901` (one example): the nodes `7901` to `7908`.
* `eigenWeights_range7909` (one example): the nodes `7909` to `7916`.
* `eigenWeights_range7917` (one example): the nodes `7917` to `7924`.
* `eigenWeights_range7925` (one example): the nodes `7925` to `7932`.
* `eigenWeights_range7933` (one example): the nodes `7933` to `7940`.
* `eigenWeights_range7941` (one example): the nodes `7941` to `7948`.
* `eigenWeights_range7949` (one example): the nodes `7949` to `7956`.
* `eigenWeights_range7957` (one example): the nodes `7957` to `7964`.
* `eigenWeights_range7965` (one example): the nodes `7965` to `7972`.
* `eigenWeights_range7973` (one example): the nodes `7973` to `7980`.
* `eigenWeights_range7981` (one example): the nodes `7981` to `7988`.
* `eigenWeights_range7989` (one example): the nodes `7989` to `7996`.
* `eigenWeights_range7997` (one example): the nodes `7997` to `8004`.
* `eigenWeights_range8005` (one example): the nodes `8005` to `8012`.
* `eigenWeights_range8013` (one example): the nodes `8013` to `8020`.
* `eigenWeights_range8021` (one example): the nodes `8021` to `8028`.
* `eigenWeights_range8029` (one example): the nodes `8029` to `8031`.
* `eigenWeights_block7781` (one example): the nodes `7781` to `8031` together.

## Relations

The enclosure is `quarterPeriodWeight_mem_enclosure` (`EigenResidual.PeriodWeights`); the stored
form, the test of a node and what a passing test gives are in `EigenResidual.PeriodWeightStore`. The
(4.65) certificate stores its sine weights the same way (`Residual.weightLit`, checked in
`Residual.WeightChecks`). The test is `eigenWeightTest` of `EigenResidual.PeriodWeightRows`.
`EigenResidual.PeriodWeightBounds` joins the blocks.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile

/-- The stored pairs of the nodes `7781 ≤ i < 7789` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7781 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7781 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7789 ≤ i < 7797` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7789 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7789 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7797 ≤ i < 7805` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7797 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7797 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7805 ≤ i < 7813` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7805 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7805 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7813 ≤ i < 7821` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7813 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7813 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7821 ≤ i < 7829` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7821 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7821 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7829 ≤ i < 7837` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7829 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7829 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7837 ≤ i < 7845` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7837 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7837 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7845 ≤ i < 7853` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7845 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7845 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7853 ≤ i < 7861` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7853 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7853 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7861 ≤ i < 7869` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7861 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7861 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7869 ≤ i < 7877` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7869 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7869 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7877 ≤ i < 7885` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7877 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7877 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7885 ≤ i < 7893` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7885 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7885 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7893 ≤ i < 7901` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7893 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7893 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7901 ≤ i < 7909` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7901 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7901 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7909 ≤ i < 7917` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7909 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7909 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7917 ≤ i < 7925` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7917 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7917 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7925 ≤ i < 7933` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7925 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7925 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7933 ≤ i < 7941` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7933 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7933 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7941 ≤ i < 7949` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7941 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7941 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7949 ≤ i < 7957` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7949 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7949 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7957 ≤ i < 7965` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7957 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7957 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7965 ≤ i < 7973` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7965 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7965 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7973 ≤ i < 7981` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7973 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7973 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7981 ≤ i < 7989` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7981 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7981 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7989 ≤ i < 7997` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7989 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7989 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7997 ≤ i < 8005` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7997 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7997 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `8005 ≤ i < 8013` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range8005 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 8005 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `8013 ≤ i < 8021` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range8013 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 8013 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `8021 ≤ i < 8029` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range8021 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 8021 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `8029 ≤ i < 8032` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range8029 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 8029 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7781 ≤ i < 8032` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block7781 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7781 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7781 16 := rangeAll_append eigenWeights_range7781 eigenWeights_range7789
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7797 16 := rangeAll_append eigenWeights_range7797 eigenWeights_range7805
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7781 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7813 16 := rangeAll_append eigenWeights_range7813 eigenWeights_range7821
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7829 16 := rangeAll_append eigenWeights_range7829 eigenWeights_range7837
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7813 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7781 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7845 16 := rangeAll_append eigenWeights_range7845 eigenWeights_range7853
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7861 16 := rangeAll_append eigenWeights_range7861 eigenWeights_range7869
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7845 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7877 16 := rangeAll_append eigenWeights_range7877 eigenWeights_range7885
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7893 16 := rangeAll_append eigenWeights_range7893 eigenWeights_range7901
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7877 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7845 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7781 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7909 16 := rangeAll_append eigenWeights_range7909 eigenWeights_range7917
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7925 16 := rangeAll_append eigenWeights_range7925 eigenWeights_range7933
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7909 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7941 16 := rangeAll_append eigenWeights_range7941 eigenWeights_range7949
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7957 16 := rangeAll_append eigenWeights_range7957 eigenWeights_range7965
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7941 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7909 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7973 16 := rangeAll_append eigenWeights_range7973 eigenWeights_range7981
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7989 16 := rangeAll_append eigenWeights_range7989 eigenWeights_range7997
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7973 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      8005 16 := rangeAll_append eigenWeights_range8005 eigenWeights_range8013
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      8021 11 := rangeAll_append eigenWeights_range8021 eigenWeights_range8029
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      8005 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7973 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7909 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7781 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
