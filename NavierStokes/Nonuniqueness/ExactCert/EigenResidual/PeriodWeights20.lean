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
# The enclosures of the weights of the period rule are checked, nodes 5020 to 5270

## Motivation

Are the stored pairs of the nodes 5020 to 5270 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range5020` (one example): the nodes `5020` to `5027`.
* `eigenWeights_range5028` (one example): the nodes `5028` to `5035`.
* `eigenWeights_range5036` (one example): the nodes `5036` to `5043`.
* `eigenWeights_range5044` (one example): the nodes `5044` to `5051`.
* `eigenWeights_range5052` (one example): the nodes `5052` to `5059`.
* `eigenWeights_range5060` (one example): the nodes `5060` to `5067`.
* `eigenWeights_range5068` (one example): the nodes `5068` to `5075`.
* `eigenWeights_range5076` (one example): the nodes `5076` to `5083`.
* `eigenWeights_range5084` (one example): the nodes `5084` to `5091`.
* `eigenWeights_range5092` (one example): the nodes `5092` to `5099`.
* `eigenWeights_range5100` (one example): the nodes `5100` to `5107`.
* `eigenWeights_range5108` (one example): the nodes `5108` to `5115`.
* `eigenWeights_range5116` (one example): the nodes `5116` to `5123`.
* `eigenWeights_range5124` (one example): the nodes `5124` to `5131`.
* `eigenWeights_range5132` (one example): the nodes `5132` to `5139`.
* `eigenWeights_range5140` (one example): the nodes `5140` to `5147`.
* `eigenWeights_range5148` (one example): the nodes `5148` to `5155`.
* `eigenWeights_range5156` (one example): the nodes `5156` to `5163`.
* `eigenWeights_range5164` (one example): the nodes `5164` to `5171`.
* `eigenWeights_range5172` (one example): the nodes `5172` to `5179`.
* `eigenWeights_range5180` (one example): the nodes `5180` to `5187`.
* `eigenWeights_range5188` (one example): the nodes `5188` to `5195`.
* `eigenWeights_range5196` (one example): the nodes `5196` to `5203`.
* `eigenWeights_range5204` (one example): the nodes `5204` to `5211`.
* `eigenWeights_range5212` (one example): the nodes `5212` to `5219`.
* `eigenWeights_range5220` (one example): the nodes `5220` to `5227`.
* `eigenWeights_range5228` (one example): the nodes `5228` to `5235`.
* `eigenWeights_range5236` (one example): the nodes `5236` to `5243`.
* `eigenWeights_range5244` (one example): the nodes `5244` to `5251`.
* `eigenWeights_range5252` (one example): the nodes `5252` to `5259`.
* `eigenWeights_range5260` (one example): the nodes `5260` to `5267`.
* `eigenWeights_range5268` (one example): the nodes `5268` to `5270`.
* `eigenWeights_block5020` (one example): the nodes `5020` to `5270` together.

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

/-- The stored pairs of the nodes `5020 ≤ i < 5028` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5020 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5020 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5028 ≤ i < 5036` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5028 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5028 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5036 ≤ i < 5044` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5036 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5036 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5044 ≤ i < 5052` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5044 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5044 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5052 ≤ i < 5060` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5052 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5052 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5060 ≤ i < 5068` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5060 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5060 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5068 ≤ i < 5076` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5068 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5068 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5076 ≤ i < 5084` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5076 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5076 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5084 ≤ i < 5092` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5084 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5084 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5092 ≤ i < 5100` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5092 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5092 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5100 ≤ i < 5108` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5100 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5100 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5108 ≤ i < 5116` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5108 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5108 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5116 ≤ i < 5124` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5116 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5116 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5124 ≤ i < 5132` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5124 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5124 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5132 ≤ i < 5140` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5132 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5132 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5140 ≤ i < 5148` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5140 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5140 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5148 ≤ i < 5156` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5148 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5148 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5156 ≤ i < 5164` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5156 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5156 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5164 ≤ i < 5172` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5164 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5164 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5172 ≤ i < 5180` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5172 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5172 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5180 ≤ i < 5188` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5180 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5180 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5188 ≤ i < 5196` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5188 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5188 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5196 ≤ i < 5204` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5196 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5196 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5204 ≤ i < 5212` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5204 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5204 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5212 ≤ i < 5220` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5212 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5212 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5220 ≤ i < 5228` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5220 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5220 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5228 ≤ i < 5236` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5228 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5228 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5236 ≤ i < 5244` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5236 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5236 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5244 ≤ i < 5252` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5244 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5244 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5252 ≤ i < 5260` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5252 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5252 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5260 ≤ i < 5268` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5260 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5260 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5268 ≤ i < 5271` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5268 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5268 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5020 ≤ i < 5271` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block5020 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5020 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5020 16 := rangeAll_append eigenWeights_range5020 eigenWeights_range5028
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5036 16 := rangeAll_append eigenWeights_range5036 eigenWeights_range5044
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5020 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5052 16 := rangeAll_append eigenWeights_range5052 eigenWeights_range5060
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5068 16 := rangeAll_append eigenWeights_range5068 eigenWeights_range5076
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5052 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5020 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5084 16 := rangeAll_append eigenWeights_range5084 eigenWeights_range5092
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5100 16 := rangeAll_append eigenWeights_range5100 eigenWeights_range5108
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5084 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5116 16 := rangeAll_append eigenWeights_range5116 eigenWeights_range5124
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5132 16 := rangeAll_append eigenWeights_range5132 eigenWeights_range5140
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5116 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5084 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5020 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5148 16 := rangeAll_append eigenWeights_range5148 eigenWeights_range5156
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5164 16 := rangeAll_append eigenWeights_range5164 eigenWeights_range5172
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5148 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5180 16 := rangeAll_append eigenWeights_range5180 eigenWeights_range5188
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5196 16 := rangeAll_append eigenWeights_range5196 eigenWeights_range5204
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5180 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5148 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5212 16 := rangeAll_append eigenWeights_range5212 eigenWeights_range5220
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5228 16 := rangeAll_append eigenWeights_range5228 eigenWeights_range5236
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5212 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5244 16 := rangeAll_append eigenWeights_range5244 eigenWeights_range5252
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5260 11 := rangeAll_append eigenWeights_range5260 eigenWeights_range5268
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5244 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5212 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5148 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5020 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
