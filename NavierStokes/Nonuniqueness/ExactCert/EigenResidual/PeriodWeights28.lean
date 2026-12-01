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
# The enclosures of the weights of the period rule are checked, nodes 7028 to 7278

## Motivation

Are the stored pairs of the nodes 7028 to 7278 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range7028` (one example): the nodes `7028` to `7035`.
* `eigenWeights_range7036` (one example): the nodes `7036` to `7043`.
* `eigenWeights_range7044` (one example): the nodes `7044` to `7051`.
* `eigenWeights_range7052` (one example): the nodes `7052` to `7059`.
* `eigenWeights_range7060` (one example): the nodes `7060` to `7067`.
* `eigenWeights_range7068` (one example): the nodes `7068` to `7075`.
* `eigenWeights_range7076` (one example): the nodes `7076` to `7083`.
* `eigenWeights_range7084` (one example): the nodes `7084` to `7091`.
* `eigenWeights_range7092` (one example): the nodes `7092` to `7099`.
* `eigenWeights_range7100` (one example): the nodes `7100` to `7107`.
* `eigenWeights_range7108` (one example): the nodes `7108` to `7115`.
* `eigenWeights_range7116` (one example): the nodes `7116` to `7123`.
* `eigenWeights_range7124` (one example): the nodes `7124` to `7131`.
* `eigenWeights_range7132` (one example): the nodes `7132` to `7139`.
* `eigenWeights_range7140` (one example): the nodes `7140` to `7147`.
* `eigenWeights_range7148` (one example): the nodes `7148` to `7155`.
* `eigenWeights_range7156` (one example): the nodes `7156` to `7163`.
* `eigenWeights_range7164` (one example): the nodes `7164` to `7171`.
* `eigenWeights_range7172` (one example): the nodes `7172` to `7179`.
* `eigenWeights_range7180` (one example): the nodes `7180` to `7187`.
* `eigenWeights_range7188` (one example): the nodes `7188` to `7195`.
* `eigenWeights_range7196` (one example): the nodes `7196` to `7203`.
* `eigenWeights_range7204` (one example): the nodes `7204` to `7211`.
* `eigenWeights_range7212` (one example): the nodes `7212` to `7219`.
* `eigenWeights_range7220` (one example): the nodes `7220` to `7227`.
* `eigenWeights_range7228` (one example): the nodes `7228` to `7235`.
* `eigenWeights_range7236` (one example): the nodes `7236` to `7243`.
* `eigenWeights_range7244` (one example): the nodes `7244` to `7251`.
* `eigenWeights_range7252` (one example): the nodes `7252` to `7259`.
* `eigenWeights_range7260` (one example): the nodes `7260` to `7267`.
* `eigenWeights_range7268` (one example): the nodes `7268` to `7275`.
* `eigenWeights_range7276` (one example): the nodes `7276` to `7278`.
* `eigenWeights_block7028` (one example): the nodes `7028` to `7278` together.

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

/-- The stored pairs of the nodes `7028 ≤ i < 7036` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7028 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7028 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7036 ≤ i < 7044` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7036 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7036 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7044 ≤ i < 7052` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7044 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7044 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7052 ≤ i < 7060` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7052 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7052 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7060 ≤ i < 7068` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7060 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7060 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7068 ≤ i < 7076` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7068 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7068 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7076 ≤ i < 7084` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7076 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7076 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7084 ≤ i < 7092` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7084 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7084 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7092 ≤ i < 7100` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7092 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7092 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7100 ≤ i < 7108` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7100 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7100 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7108 ≤ i < 7116` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7108 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7108 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7116 ≤ i < 7124` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7116 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7116 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7124 ≤ i < 7132` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7124 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7124 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7132 ≤ i < 7140` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7132 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7132 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7140 ≤ i < 7148` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7140 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7140 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7148 ≤ i < 7156` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7148 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7148 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7156 ≤ i < 7164` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7156 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7156 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7164 ≤ i < 7172` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7164 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7164 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7172 ≤ i < 7180` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7172 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7172 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7180 ≤ i < 7188` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7180 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7180 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7188 ≤ i < 7196` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7188 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7188 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7196 ≤ i < 7204` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7196 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7196 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7204 ≤ i < 7212` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7204 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7204 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7212 ≤ i < 7220` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7212 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7212 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7220 ≤ i < 7228` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7220 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7220 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7228 ≤ i < 7236` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7228 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7228 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7236 ≤ i < 7244` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7236 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7236 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7244 ≤ i < 7252` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7244 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7244 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7252 ≤ i < 7260` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7252 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7252 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7260 ≤ i < 7268` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7260 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7260 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7268 ≤ i < 7276` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7268 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7268 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7276 ≤ i < 7279` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7276 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7276 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7028 ≤ i < 7279` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block7028 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7028 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7028 16 := rangeAll_append eigenWeights_range7028 eigenWeights_range7036
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7044 16 := rangeAll_append eigenWeights_range7044 eigenWeights_range7052
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7028 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7060 16 := rangeAll_append eigenWeights_range7060 eigenWeights_range7068
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7076 16 := rangeAll_append eigenWeights_range7076 eigenWeights_range7084
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7060 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7028 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7092 16 := rangeAll_append eigenWeights_range7092 eigenWeights_range7100
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7108 16 := rangeAll_append eigenWeights_range7108 eigenWeights_range7116
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7092 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7124 16 := rangeAll_append eigenWeights_range7124 eigenWeights_range7132
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7140 16 := rangeAll_append eigenWeights_range7140 eigenWeights_range7148
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7124 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7092 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7028 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7156 16 := rangeAll_append eigenWeights_range7156 eigenWeights_range7164
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7172 16 := rangeAll_append eigenWeights_range7172 eigenWeights_range7180
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7156 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7188 16 := rangeAll_append eigenWeights_range7188 eigenWeights_range7196
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7204 16 := rangeAll_append eigenWeights_range7204 eigenWeights_range7212
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7188 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7156 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7220 16 := rangeAll_append eigenWeights_range7220 eigenWeights_range7228
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7236 16 := rangeAll_append eigenWeights_range7236 eigenWeights_range7244
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7220 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7252 16 := rangeAll_append eigenWeights_range7252 eigenWeights_range7260
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7268 11 := rangeAll_append eigenWeights_range7268 eigenWeights_range7276
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7252 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7220 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7156 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7028 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
