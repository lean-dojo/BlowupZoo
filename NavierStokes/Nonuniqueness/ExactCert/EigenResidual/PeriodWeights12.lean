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
# The enclosures of the weights of the period rule are checked, nodes 3012 to 3262

## Motivation

Are the stored pairs of the nodes 3012 to 3262 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range3012` (one example): the nodes `3012` to `3019`.
* `eigenWeights_range3020` (one example): the nodes `3020` to `3027`.
* `eigenWeights_range3028` (one example): the nodes `3028` to `3035`.
* `eigenWeights_range3036` (one example): the nodes `3036` to `3043`.
* `eigenWeights_range3044` (one example): the nodes `3044` to `3051`.
* `eigenWeights_range3052` (one example): the nodes `3052` to `3059`.
* `eigenWeights_range3060` (one example): the nodes `3060` to `3067`.
* `eigenWeights_range3068` (one example): the nodes `3068` to `3075`.
* `eigenWeights_range3076` (one example): the nodes `3076` to `3083`.
* `eigenWeights_range3084` (one example): the nodes `3084` to `3091`.
* `eigenWeights_range3092` (one example): the nodes `3092` to `3099`.
* `eigenWeights_range3100` (one example): the nodes `3100` to `3107`.
* `eigenWeights_range3108` (one example): the nodes `3108` to `3115`.
* `eigenWeights_range3116` (one example): the nodes `3116` to `3123`.
* `eigenWeights_range3124` (one example): the nodes `3124` to `3131`.
* `eigenWeights_range3132` (one example): the nodes `3132` to `3139`.
* `eigenWeights_range3140` (one example): the nodes `3140` to `3147`.
* `eigenWeights_range3148` (one example): the nodes `3148` to `3155`.
* `eigenWeights_range3156` (one example): the nodes `3156` to `3163`.
* `eigenWeights_range3164` (one example): the nodes `3164` to `3171`.
* `eigenWeights_range3172` (one example): the nodes `3172` to `3179`.
* `eigenWeights_range3180` (one example): the nodes `3180` to `3187`.
* `eigenWeights_range3188` (one example): the nodes `3188` to `3195`.
* `eigenWeights_range3196` (one example): the nodes `3196` to `3203`.
* `eigenWeights_range3204` (one example): the nodes `3204` to `3211`.
* `eigenWeights_range3212` (one example): the nodes `3212` to `3219`.
* `eigenWeights_range3220` (one example): the nodes `3220` to `3227`.
* `eigenWeights_range3228` (one example): the nodes `3228` to `3235`.
* `eigenWeights_range3236` (one example): the nodes `3236` to `3243`.
* `eigenWeights_range3244` (one example): the nodes `3244` to `3251`.
* `eigenWeights_range3252` (one example): the nodes `3252` to `3259`.
* `eigenWeights_range3260` (one example): the nodes `3260` to `3262`.
* `eigenWeights_block3012` (one example): the nodes `3012` to `3262` together.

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

/-- The stored pairs of the nodes `3012 ≤ i < 3020` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3012 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3012 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3020 ≤ i < 3028` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3020 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3020 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3028 ≤ i < 3036` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3028 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3028 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3036 ≤ i < 3044` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3036 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3036 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3044 ≤ i < 3052` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3044 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3044 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3052 ≤ i < 3060` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3052 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3052 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3060 ≤ i < 3068` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3060 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3060 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3068 ≤ i < 3076` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3068 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3068 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3076 ≤ i < 3084` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3076 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3076 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3084 ≤ i < 3092` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3084 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3084 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3092 ≤ i < 3100` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3092 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3092 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3100 ≤ i < 3108` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3100 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3100 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3108 ≤ i < 3116` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3108 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3108 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3116 ≤ i < 3124` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3116 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3116 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3124 ≤ i < 3132` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3124 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3124 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3132 ≤ i < 3140` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3132 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3132 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3140 ≤ i < 3148` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3140 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3140 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3148 ≤ i < 3156` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3148 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3148 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3156 ≤ i < 3164` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3156 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3156 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3164 ≤ i < 3172` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3164 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3164 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3172 ≤ i < 3180` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3172 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3172 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3180 ≤ i < 3188` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3180 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3180 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3188 ≤ i < 3196` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3188 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3188 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3196 ≤ i < 3204` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3196 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3196 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3204 ≤ i < 3212` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3204 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3204 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3212 ≤ i < 3220` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3212 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3212 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3220 ≤ i < 3228` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3220 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3220 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3228 ≤ i < 3236` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3228 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3228 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3236 ≤ i < 3244` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3236 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3236 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3244 ≤ i < 3252` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3244 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3244 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3252 ≤ i < 3260` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3252 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3252 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3260 ≤ i < 3263` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3260 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3260 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3012 ≤ i < 3263` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block3012 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3012 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3012 16 := rangeAll_append eigenWeights_range3012 eigenWeights_range3020
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3028 16 := rangeAll_append eigenWeights_range3028 eigenWeights_range3036
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3012 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3044 16 := rangeAll_append eigenWeights_range3044 eigenWeights_range3052
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3060 16 := rangeAll_append eigenWeights_range3060 eigenWeights_range3068
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3044 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3012 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3076 16 := rangeAll_append eigenWeights_range3076 eigenWeights_range3084
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3092 16 := rangeAll_append eigenWeights_range3092 eigenWeights_range3100
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3076 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3108 16 := rangeAll_append eigenWeights_range3108 eigenWeights_range3116
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3124 16 := rangeAll_append eigenWeights_range3124 eigenWeights_range3132
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3108 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3076 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3012 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3140 16 := rangeAll_append eigenWeights_range3140 eigenWeights_range3148
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3156 16 := rangeAll_append eigenWeights_range3156 eigenWeights_range3164
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3140 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3172 16 := rangeAll_append eigenWeights_range3172 eigenWeights_range3180
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3188 16 := rangeAll_append eigenWeights_range3188 eigenWeights_range3196
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3172 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3140 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3204 16 := rangeAll_append eigenWeights_range3204 eigenWeights_range3212
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3220 16 := rangeAll_append eigenWeights_range3220 eigenWeights_range3228
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3204 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3236 16 := rangeAll_append eigenWeights_range3236 eigenWeights_range3244
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3252 11 := rangeAll_append eigenWeights_range3252 eigenWeights_range3260
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3236 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3204 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3140 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3012 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
