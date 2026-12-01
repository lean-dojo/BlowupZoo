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
# The enclosures of the weights of the period rule are checked, nodes 2008 to 2258

## Motivation

Are the stored pairs of the nodes 2008 to 2258 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range2008` (one example): the nodes `2008` to `2015`.
* `eigenWeights_range2016` (one example): the nodes `2016` to `2023`.
* `eigenWeights_range2024` (one example): the nodes `2024` to `2031`.
* `eigenWeights_range2032` (one example): the nodes `2032` to `2039`.
* `eigenWeights_range2040` (one example): the nodes `2040` to `2047`.
* `eigenWeights_range2048` (one example): the nodes `2048` to `2055`.
* `eigenWeights_range2056` (one example): the nodes `2056` to `2063`.
* `eigenWeights_range2064` (one example): the nodes `2064` to `2071`.
* `eigenWeights_range2072` (one example): the nodes `2072` to `2079`.
* `eigenWeights_range2080` (one example): the nodes `2080` to `2087`.
* `eigenWeights_range2088` (one example): the nodes `2088` to `2095`.
* `eigenWeights_range2096` (one example): the nodes `2096` to `2103`.
* `eigenWeights_range2104` (one example): the nodes `2104` to `2111`.
* `eigenWeights_range2112` (one example): the nodes `2112` to `2119`.
* `eigenWeights_range2120` (one example): the nodes `2120` to `2127`.
* `eigenWeights_range2128` (one example): the nodes `2128` to `2135`.
* `eigenWeights_range2136` (one example): the nodes `2136` to `2143`.
* `eigenWeights_range2144` (one example): the nodes `2144` to `2151`.
* `eigenWeights_range2152` (one example): the nodes `2152` to `2159`.
* `eigenWeights_range2160` (one example): the nodes `2160` to `2167`.
* `eigenWeights_range2168` (one example): the nodes `2168` to `2175`.
* `eigenWeights_range2176` (one example): the nodes `2176` to `2183`.
* `eigenWeights_range2184` (one example): the nodes `2184` to `2191`.
* `eigenWeights_range2192` (one example): the nodes `2192` to `2199`.
* `eigenWeights_range2200` (one example): the nodes `2200` to `2207`.
* `eigenWeights_range2208` (one example): the nodes `2208` to `2215`.
* `eigenWeights_range2216` (one example): the nodes `2216` to `2223`.
* `eigenWeights_range2224` (one example): the nodes `2224` to `2231`.
* `eigenWeights_range2232` (one example): the nodes `2232` to `2239`.
* `eigenWeights_range2240` (one example): the nodes `2240` to `2247`.
* `eigenWeights_range2248` (one example): the nodes `2248` to `2255`.
* `eigenWeights_range2256` (one example): the nodes `2256` to `2258`.
* `eigenWeights_block2008` (one example): the nodes `2008` to `2258` together.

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

/-- The stored pairs of the nodes `2008 ≤ i < 2016` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2008 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2008 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2016 ≤ i < 2024` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2016 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2016 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2024 ≤ i < 2032` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2024 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2024 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2032 ≤ i < 2040` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2032 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2032 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2040 ≤ i < 2048` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2040 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2040 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2048 ≤ i < 2056` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2048 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2048 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2056 ≤ i < 2064` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2056 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2056 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2064 ≤ i < 2072` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2064 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2064 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2072 ≤ i < 2080` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2072 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2072 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2080 ≤ i < 2088` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2080 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2080 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2088 ≤ i < 2096` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2088 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2088 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2096 ≤ i < 2104` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2096 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2096 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2104 ≤ i < 2112` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2104 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2104 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2112 ≤ i < 2120` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2112 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2112 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2120 ≤ i < 2128` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2120 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2120 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2128 ≤ i < 2136` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2128 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2128 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2136 ≤ i < 2144` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2136 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2136 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2144 ≤ i < 2152` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2144 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2144 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2152 ≤ i < 2160` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2152 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2152 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2160 ≤ i < 2168` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2160 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2160 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2168 ≤ i < 2176` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2168 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2168 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2176 ≤ i < 2184` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2176 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2176 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2184 ≤ i < 2192` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2184 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2184 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2192 ≤ i < 2200` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2192 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2192 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2200 ≤ i < 2208` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2200 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2200 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2208 ≤ i < 2216` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2208 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2208 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2216 ≤ i < 2224` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2216 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2216 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2224 ≤ i < 2232` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2224 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2224 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2232 ≤ i < 2240` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2232 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2232 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2240 ≤ i < 2248` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2240 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2240 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2248 ≤ i < 2256` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2248 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2248 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2256 ≤ i < 2259` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2256 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2256 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2008 ≤ i < 2259` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block2008 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2008 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2008 16 := rangeAll_append eigenWeights_range2008 eigenWeights_range2016
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2024 16 := rangeAll_append eigenWeights_range2024 eigenWeights_range2032
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2008 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2040 16 := rangeAll_append eigenWeights_range2040 eigenWeights_range2048
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2056 16 := rangeAll_append eigenWeights_range2056 eigenWeights_range2064
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2040 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2008 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2072 16 := rangeAll_append eigenWeights_range2072 eigenWeights_range2080
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2088 16 := rangeAll_append eigenWeights_range2088 eigenWeights_range2096
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2072 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2104 16 := rangeAll_append eigenWeights_range2104 eigenWeights_range2112
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2120 16 := rangeAll_append eigenWeights_range2120 eigenWeights_range2128
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2104 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2072 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2008 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2136 16 := rangeAll_append eigenWeights_range2136 eigenWeights_range2144
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2152 16 := rangeAll_append eigenWeights_range2152 eigenWeights_range2160
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2136 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2168 16 := rangeAll_append eigenWeights_range2168 eigenWeights_range2176
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2184 16 := rangeAll_append eigenWeights_range2184 eigenWeights_range2192
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2168 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2136 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2200 16 := rangeAll_append eigenWeights_range2200 eigenWeights_range2208
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2216 16 := rangeAll_append eigenWeights_range2216 eigenWeights_range2224
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2200 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2232 16 := rangeAll_append eigenWeights_range2232 eigenWeights_range2240
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2248 11 := rangeAll_append eigenWeights_range2248 eigenWeights_range2256
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2232 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2200 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2136 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2008 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
