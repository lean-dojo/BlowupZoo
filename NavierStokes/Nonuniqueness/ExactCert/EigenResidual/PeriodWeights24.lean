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
# The enclosures of the weights of the period rule are checked, nodes 6024 to 6274

## Motivation

Are the stored pairs of the nodes 6024 to 6274 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range6024` (one example): the nodes `6024` to `6031`.
* `eigenWeights_range6032` (one example): the nodes `6032` to `6039`.
* `eigenWeights_range6040` (one example): the nodes `6040` to `6047`.
* `eigenWeights_range6048` (one example): the nodes `6048` to `6055`.
* `eigenWeights_range6056` (one example): the nodes `6056` to `6063`.
* `eigenWeights_range6064` (one example): the nodes `6064` to `6071`.
* `eigenWeights_range6072` (one example): the nodes `6072` to `6079`.
* `eigenWeights_range6080` (one example): the nodes `6080` to `6087`.
* `eigenWeights_range6088` (one example): the nodes `6088` to `6095`.
* `eigenWeights_range6096` (one example): the nodes `6096` to `6103`.
* `eigenWeights_range6104` (one example): the nodes `6104` to `6111`.
* `eigenWeights_range6112` (one example): the nodes `6112` to `6119`.
* `eigenWeights_range6120` (one example): the nodes `6120` to `6127`.
* `eigenWeights_range6128` (one example): the nodes `6128` to `6135`.
* `eigenWeights_range6136` (one example): the nodes `6136` to `6143`.
* `eigenWeights_range6144` (one example): the nodes `6144` to `6151`.
* `eigenWeights_range6152` (one example): the nodes `6152` to `6159`.
* `eigenWeights_range6160` (one example): the nodes `6160` to `6167`.
* `eigenWeights_range6168` (one example): the nodes `6168` to `6175`.
* `eigenWeights_range6176` (one example): the nodes `6176` to `6183`.
* `eigenWeights_range6184` (one example): the nodes `6184` to `6191`.
* `eigenWeights_range6192` (one example): the nodes `6192` to `6199`.
* `eigenWeights_range6200` (one example): the nodes `6200` to `6207`.
* `eigenWeights_range6208` (one example): the nodes `6208` to `6215`.
* `eigenWeights_range6216` (one example): the nodes `6216` to `6223`.
* `eigenWeights_range6224` (one example): the nodes `6224` to `6231`.
* `eigenWeights_range6232` (one example): the nodes `6232` to `6239`.
* `eigenWeights_range6240` (one example): the nodes `6240` to `6247`.
* `eigenWeights_range6248` (one example): the nodes `6248` to `6255`.
* `eigenWeights_range6256` (one example): the nodes `6256` to `6263`.
* `eigenWeights_range6264` (one example): the nodes `6264` to `6271`.
* `eigenWeights_range6272` (one example): the nodes `6272` to `6274`.
* `eigenWeights_block6024` (one example): the nodes `6024` to `6274` together.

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

/-- The stored pairs of the nodes `6024 ≤ i < 6032` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6024 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6024 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6032 ≤ i < 6040` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6032 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6032 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6040 ≤ i < 6048` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6040 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6040 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6048 ≤ i < 6056` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6048 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6048 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6056 ≤ i < 6064` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6056 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6056 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6064 ≤ i < 6072` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6064 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6064 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6072 ≤ i < 6080` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6072 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6072 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6080 ≤ i < 6088` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6080 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6080 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6088 ≤ i < 6096` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6088 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6088 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6096 ≤ i < 6104` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6096 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6096 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6104 ≤ i < 6112` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6104 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6104 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6112 ≤ i < 6120` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6112 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6112 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6120 ≤ i < 6128` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6120 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6120 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6128 ≤ i < 6136` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6128 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6128 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6136 ≤ i < 6144` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6136 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6136 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6144 ≤ i < 6152` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6144 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6144 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6152 ≤ i < 6160` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6152 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6152 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6160 ≤ i < 6168` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6160 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6160 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6168 ≤ i < 6176` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6168 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6168 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6176 ≤ i < 6184` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6176 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6176 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6184 ≤ i < 6192` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6184 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6184 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6192 ≤ i < 6200` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6192 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6192 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6200 ≤ i < 6208` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6200 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6200 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6208 ≤ i < 6216` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6208 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6208 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6216 ≤ i < 6224` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6216 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6216 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6224 ≤ i < 6232` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6224 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6224 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6232 ≤ i < 6240` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6232 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6232 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6240 ≤ i < 6248` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6240 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6240 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6248 ≤ i < 6256` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6248 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6248 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6256 ≤ i < 6264` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6256 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6256 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6264 ≤ i < 6272` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6264 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6264 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6272 ≤ i < 6275` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6272 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6272 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6024 ≤ i < 6275` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block6024 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6024 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6024 16 := rangeAll_append eigenWeights_range6024 eigenWeights_range6032
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6040 16 := rangeAll_append eigenWeights_range6040 eigenWeights_range6048
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6024 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6056 16 := rangeAll_append eigenWeights_range6056 eigenWeights_range6064
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6072 16 := rangeAll_append eigenWeights_range6072 eigenWeights_range6080
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6056 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6024 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6088 16 := rangeAll_append eigenWeights_range6088 eigenWeights_range6096
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6104 16 := rangeAll_append eigenWeights_range6104 eigenWeights_range6112
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6088 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6120 16 := rangeAll_append eigenWeights_range6120 eigenWeights_range6128
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6136 16 := rangeAll_append eigenWeights_range6136 eigenWeights_range6144
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6120 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6088 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6024 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6152 16 := rangeAll_append eigenWeights_range6152 eigenWeights_range6160
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6168 16 := rangeAll_append eigenWeights_range6168 eigenWeights_range6176
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6152 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6184 16 := rangeAll_append eigenWeights_range6184 eigenWeights_range6192
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6200 16 := rangeAll_append eigenWeights_range6200 eigenWeights_range6208
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6184 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6152 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6216 16 := rangeAll_append eigenWeights_range6216 eigenWeights_range6224
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6232 16 := rangeAll_append eigenWeights_range6232 eigenWeights_range6240
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6216 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6248 16 := rangeAll_append eigenWeights_range6248 eigenWeights_range6256
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6264 11 := rangeAll_append eigenWeights_range6264 eigenWeights_range6272
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6248 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6216 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6152 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6024 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
