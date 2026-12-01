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
# The enclosures of the weights of the period rule are checked, nodes 0 to 250

## Motivation

Are the stored pairs of the nodes 0 to 250 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range0` (one example): the nodes `0` to `7`.
* `eigenWeights_range8` (one example): the nodes `8` to `15`.
* `eigenWeights_range16` (one example): the nodes `16` to `23`.
* `eigenWeights_range24` (one example): the nodes `24` to `31`.
* `eigenWeights_range32` (one example): the nodes `32` to `39`.
* `eigenWeights_range40` (one example): the nodes `40` to `47`.
* `eigenWeights_range48` (one example): the nodes `48` to `55`.
* `eigenWeights_range56` (one example): the nodes `56` to `63`.
* `eigenWeights_range64` (one example): the nodes `64` to `71`.
* `eigenWeights_range72` (one example): the nodes `72` to `79`.
* `eigenWeights_range80` (one example): the nodes `80` to `87`.
* `eigenWeights_range88` (one example): the nodes `88` to `95`.
* `eigenWeights_range96` (one example): the nodes `96` to `103`.
* `eigenWeights_range104` (one example): the nodes `104` to `111`.
* `eigenWeights_range112` (one example): the nodes `112` to `119`.
* `eigenWeights_range120` (one example): the nodes `120` to `127`.
* `eigenWeights_range128` (one example): the nodes `128` to `135`.
* `eigenWeights_range136` (one example): the nodes `136` to `143`.
* `eigenWeights_range144` (one example): the nodes `144` to `151`.
* `eigenWeights_range152` (one example): the nodes `152` to `159`.
* `eigenWeights_range160` (one example): the nodes `160` to `167`.
* `eigenWeights_range168` (one example): the nodes `168` to `175`.
* `eigenWeights_range176` (one example): the nodes `176` to `183`.
* `eigenWeights_range184` (one example): the nodes `184` to `191`.
* `eigenWeights_range192` (one example): the nodes `192` to `199`.
* `eigenWeights_range200` (one example): the nodes `200` to `207`.
* `eigenWeights_range208` (one example): the nodes `208` to `215`.
* `eigenWeights_range216` (one example): the nodes `216` to `223`.
* `eigenWeights_range224` (one example): the nodes `224` to `231`.
* `eigenWeights_range232` (one example): the nodes `232` to `239`.
* `eigenWeights_range240` (one example): the nodes `240` to `247`.
* `eigenWeights_range248` (one example): the nodes `248` to `250`.
* `eigenWeights_block0` (one example): the nodes `0` to `250` together.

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

/-- The stored pairs of the nodes `0 ≤ i < 8` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range0 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 0 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `8 ≤ i < 16` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range8 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 8 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `16 ≤ i < 24` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range16 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 16 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `24 ≤ i < 32` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range24 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 24 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `32 ≤ i < 40` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range32 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 32 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `40 ≤ i < 48` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range40 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 40 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `48 ≤ i < 56` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range48 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 48 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `56 ≤ i < 64` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range56 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 56 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `64 ≤ i < 72` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range64 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 64 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `72 ≤ i < 80` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range72 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 72 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `80 ≤ i < 88` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range80 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 80 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `88 ≤ i < 96` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_range88 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 88 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `96 ≤ i < 104` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range96 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 96 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `104 ≤ i < 112` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range104 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 104 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `112 ≤ i < 120` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range112 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 112 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `120 ≤ i < 128` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range120 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 120 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `128 ≤ i < 136` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range128 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 128 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `136 ≤ i < 144` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range136 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 136 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `144 ≤ i < 152` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range144 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 144 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `152 ≤ i < 160` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range152 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 152 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `160 ≤ i < 168` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range160 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 160 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `168 ≤ i < 176` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range168 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 168 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `176 ≤ i < 184` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range176 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 176 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `184 ≤ i < 192` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range184 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 184 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `192 ≤ i < 200` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range192 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 192 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `200 ≤ i < 208` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range200 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 200 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `208 ≤ i < 216` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range208 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 208 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `216 ≤ i < 224` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range216 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 216 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `224 ≤ i < 232` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range224 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 224 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `232 ≤ i < 240` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range232 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 232 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `240 ≤ i < 248` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range240 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 240 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `248 ≤ i < 251` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range248 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 248 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `0 ≤ i < 251` are the two ends of the enclosures of their weights.
-/
theorem eigenWeights_block0 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 0 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      0 16 := rangeAll_append eigenWeights_range0 eigenWeights_range8
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      16 16 := rangeAll_append eigenWeights_range16 eigenWeights_range24
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      0 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      32 16 := rangeAll_append eigenWeights_range32 eigenWeights_range40
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      48 16 := rangeAll_append eigenWeights_range48 eigenWeights_range56
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      32 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      0 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      64 16 := rangeAll_append eigenWeights_range64 eigenWeights_range72
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      80 16 := rangeAll_append eigenWeights_range80 eigenWeights_range88
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      64 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      96 16 := rangeAll_append eigenWeights_range96 eigenWeights_range104
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      112 16 := rangeAll_append eigenWeights_range112 eigenWeights_range120
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      96 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      64 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      0 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      128 16 := rangeAll_append eigenWeights_range128 eigenWeights_range136
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      144 16 := rangeAll_append eigenWeights_range144 eigenWeights_range152
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      128 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      160 16 := rangeAll_append eigenWeights_range160 eigenWeights_range168
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      176 16 := rangeAll_append eigenWeights_range176 eigenWeights_range184
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      160 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      128 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      192 16 := rangeAll_append eigenWeights_range192 eigenWeights_range200
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      208 16 := rangeAll_append eigenWeights_range208 eigenWeights_range216
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      192 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      224 16 := rangeAll_append eigenWeights_range224 eigenWeights_range232
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      240 11 := rangeAll_append eigenWeights_range240 eigenWeights_range248
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      224 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      192 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      128 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      0 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
