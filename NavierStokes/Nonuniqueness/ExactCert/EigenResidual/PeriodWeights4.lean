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
# The enclosures of the weights of the period rule are checked, nodes 1004 to 1254

## Motivation

Are the stored pairs of the nodes 1004 to 1254 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range1004` (one example): the nodes `1004` to `1011`.
* `eigenWeights_range1012` (one example): the nodes `1012` to `1019`.
* `eigenWeights_range1020` (one example): the nodes `1020` to `1027`.
* `eigenWeights_range1028` (one example): the nodes `1028` to `1035`.
* `eigenWeights_range1036` (one example): the nodes `1036` to `1043`.
* `eigenWeights_range1044` (one example): the nodes `1044` to `1051`.
* `eigenWeights_range1052` (one example): the nodes `1052` to `1059`.
* `eigenWeights_range1060` (one example): the nodes `1060` to `1067`.
* `eigenWeights_range1068` (one example): the nodes `1068` to `1075`.
* `eigenWeights_range1076` (one example): the nodes `1076` to `1083`.
* `eigenWeights_range1084` (one example): the nodes `1084` to `1091`.
* `eigenWeights_range1092` (one example): the nodes `1092` to `1099`.
* `eigenWeights_range1100` (one example): the nodes `1100` to `1107`.
* `eigenWeights_range1108` (one example): the nodes `1108` to `1115`.
* `eigenWeights_range1116` (one example): the nodes `1116` to `1123`.
* `eigenWeights_range1124` (one example): the nodes `1124` to `1131`.
* `eigenWeights_range1132` (one example): the nodes `1132` to `1139`.
* `eigenWeights_range1140` (one example): the nodes `1140` to `1147`.
* `eigenWeights_range1148` (one example): the nodes `1148` to `1155`.
* `eigenWeights_range1156` (one example): the nodes `1156` to `1163`.
* `eigenWeights_range1164` (one example): the nodes `1164` to `1171`.
* `eigenWeights_range1172` (one example): the nodes `1172` to `1179`.
* `eigenWeights_range1180` (one example): the nodes `1180` to `1187`.
* `eigenWeights_range1188` (one example): the nodes `1188` to `1195`.
* `eigenWeights_range1196` (one example): the nodes `1196` to `1203`.
* `eigenWeights_range1204` (one example): the nodes `1204` to `1211`.
* `eigenWeights_range1212` (one example): the nodes `1212` to `1219`.
* `eigenWeights_range1220` (one example): the nodes `1220` to `1227`.
* `eigenWeights_range1228` (one example): the nodes `1228` to `1235`.
* `eigenWeights_range1236` (one example): the nodes `1236` to `1243`.
* `eigenWeights_range1244` (one example): the nodes `1244` to `1251`.
* `eigenWeights_range1252` (one example): the nodes `1252` to `1254`.
* `eigenWeights_block1004` (one example): the nodes `1004` to `1254` together.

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

/-- The stored pairs of the nodes `1004 ≤ i < 1012` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1004 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1004 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1012 ≤ i < 1020` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1012 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1012 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1020 ≤ i < 1028` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1020 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1020 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1028 ≤ i < 1036` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1028 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1028 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1036 ≤ i < 1044` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1036 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1036 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1044 ≤ i < 1052` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1044 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1044 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1052 ≤ i < 1060` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1052 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1052 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1060 ≤ i < 1068` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1060 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1060 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1068 ≤ i < 1076` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1068 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1068 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1076 ≤ i < 1084` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1076 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1076 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1084 ≤ i < 1092` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1084 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1084 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1092 ≤ i < 1100` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1092 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1092 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1100 ≤ i < 1108` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1100 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1100 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1108 ≤ i < 1116` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1108 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1108 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1116 ≤ i < 1124` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1116 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1116 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1124 ≤ i < 1132` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1124 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1124 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1132 ≤ i < 1140` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1132 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1132 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1140 ≤ i < 1148` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1140 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1140 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1148 ≤ i < 1156` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1148 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1148 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1156 ≤ i < 1164` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1156 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1156 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1164 ≤ i < 1172` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1164 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1164 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1172 ≤ i < 1180` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1172 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1172 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1180 ≤ i < 1188` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1180 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1180 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1188 ≤ i < 1196` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1188 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1188 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1196 ≤ i < 1204` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1196 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1196 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1204 ≤ i < 1212` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1204 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1204 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1212 ≤ i < 1220` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1212 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1212 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1220 ≤ i < 1228` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1220 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1220 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1228 ≤ i < 1236` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1228 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1228 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1236 ≤ i < 1244` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1236 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1236 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1244 ≤ i < 1252` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1244 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1244 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1252 ≤ i < 1255` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1252 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1252 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1004 ≤ i < 1255` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block1004 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1004 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1004 16 := rangeAll_append eigenWeights_range1004 eigenWeights_range1012
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1020 16 := rangeAll_append eigenWeights_range1020 eigenWeights_range1028
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1004 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1036 16 := rangeAll_append eigenWeights_range1036 eigenWeights_range1044
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1052 16 := rangeAll_append eigenWeights_range1052 eigenWeights_range1060
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1036 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1004 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1068 16 := rangeAll_append eigenWeights_range1068 eigenWeights_range1076
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1084 16 := rangeAll_append eigenWeights_range1084 eigenWeights_range1092
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1068 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1100 16 := rangeAll_append eigenWeights_range1100 eigenWeights_range1108
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1116 16 := rangeAll_append eigenWeights_range1116 eigenWeights_range1124
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1100 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1068 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1004 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1132 16 := rangeAll_append eigenWeights_range1132 eigenWeights_range1140
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1148 16 := rangeAll_append eigenWeights_range1148 eigenWeights_range1156
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1132 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1164 16 := rangeAll_append eigenWeights_range1164 eigenWeights_range1172
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1180 16 := rangeAll_append eigenWeights_range1180 eigenWeights_range1188
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1164 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1132 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1196 16 := rangeAll_append eigenWeights_range1196 eigenWeights_range1204
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1212 16 := rangeAll_append eigenWeights_range1212 eigenWeights_range1220
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1196 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1228 16 := rangeAll_append eigenWeights_range1228 eigenWeights_range1236
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1244 11 := rangeAll_append eigenWeights_range1244 eigenWeights_range1252
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1228 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1196 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1132 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1004 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
