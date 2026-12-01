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
# The enclosures of the weights of the period rule are checked, nodes 5522 to 5772

## Motivation

Are the stored pairs of the nodes 5522 to 5772 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range5522` (one example): the nodes `5522` to `5529`.
* `eigenWeights_range5530` (one example): the nodes `5530` to `5537`.
* `eigenWeights_range5538` (one example): the nodes `5538` to `5545`.
* `eigenWeights_range5546` (one example): the nodes `5546` to `5553`.
* `eigenWeights_range5554` (one example): the nodes `5554` to `5561`.
* `eigenWeights_range5562` (one example): the nodes `5562` to `5569`.
* `eigenWeights_range5570` (one example): the nodes `5570` to `5577`.
* `eigenWeights_range5578` (one example): the nodes `5578` to `5585`.
* `eigenWeights_range5586` (one example): the nodes `5586` to `5593`.
* `eigenWeights_range5594` (one example): the nodes `5594` to `5601`.
* `eigenWeights_range5602` (one example): the nodes `5602` to `5609`.
* `eigenWeights_range5610` (one example): the nodes `5610` to `5617`.
* `eigenWeights_range5618` (one example): the nodes `5618` to `5625`.
* `eigenWeights_range5626` (one example): the nodes `5626` to `5633`.
* `eigenWeights_range5634` (one example): the nodes `5634` to `5641`.
* `eigenWeights_range5642` (one example): the nodes `5642` to `5649`.
* `eigenWeights_range5650` (one example): the nodes `5650` to `5657`.
* `eigenWeights_range5658` (one example): the nodes `5658` to `5665`.
* `eigenWeights_range5666` (one example): the nodes `5666` to `5673`.
* `eigenWeights_range5674` (one example): the nodes `5674` to `5681`.
* `eigenWeights_range5682` (one example): the nodes `5682` to `5689`.
* `eigenWeights_range5690` (one example): the nodes `5690` to `5697`.
* `eigenWeights_range5698` (one example): the nodes `5698` to `5705`.
* `eigenWeights_range5706` (one example): the nodes `5706` to `5713`.
* `eigenWeights_range5714` (one example): the nodes `5714` to `5721`.
* `eigenWeights_range5722` (one example): the nodes `5722` to `5729`.
* `eigenWeights_range5730` (one example): the nodes `5730` to `5737`.
* `eigenWeights_range5738` (one example): the nodes `5738` to `5745`.
* `eigenWeights_range5746` (one example): the nodes `5746` to `5753`.
* `eigenWeights_range5754` (one example): the nodes `5754` to `5761`.
* `eigenWeights_range5762` (one example): the nodes `5762` to `5769`.
* `eigenWeights_range5770` (one example): the nodes `5770` to `5772`.
* `eigenWeights_block5522` (one example): the nodes `5522` to `5772` together.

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

/-- The stored pairs of the nodes `5522 ≤ i < 5530` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5522 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5522 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5530 ≤ i < 5538` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5530 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5530 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5538 ≤ i < 5546` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5538 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5538 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5546 ≤ i < 5554` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5546 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5546 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5554 ≤ i < 5562` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5554 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5554 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5562 ≤ i < 5570` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5562 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5562 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5570 ≤ i < 5578` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5570 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5570 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5578 ≤ i < 5586` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5578 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5578 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5586 ≤ i < 5594` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5586 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5586 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5594 ≤ i < 5602` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5594 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5594 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5602 ≤ i < 5610` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5602 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5602 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5610 ≤ i < 5618` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5610 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5610 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5618 ≤ i < 5626` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5618 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5618 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5626 ≤ i < 5634` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5626 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5626 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5634 ≤ i < 5642` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5634 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5634 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5642 ≤ i < 5650` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5642 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5642 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5650 ≤ i < 5658` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5650 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5650 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5658 ≤ i < 5666` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5658 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5658 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5666 ≤ i < 5674` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5666 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5666 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5674 ≤ i < 5682` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5674 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5674 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5682 ≤ i < 5690` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5682 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5682 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5690 ≤ i < 5698` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5690 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5690 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5698 ≤ i < 5706` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5698 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5698 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5706 ≤ i < 5714` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5706 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5706 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5714 ≤ i < 5722` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5714 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5714 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5722 ≤ i < 5730` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5722 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5722 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5730 ≤ i < 5738` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5730 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5730 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5738 ≤ i < 5746` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5738 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5738 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5746 ≤ i < 5754` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5746 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5746 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5754 ≤ i < 5762` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5754 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5754 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5762 ≤ i < 5770` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5762 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5762 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5770 ≤ i < 5773` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5770 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5770 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5522 ≤ i < 5773` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block5522 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5522 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5522 16 := rangeAll_append eigenWeights_range5522 eigenWeights_range5530
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5538 16 := rangeAll_append eigenWeights_range5538 eigenWeights_range5546
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5522 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5554 16 := rangeAll_append eigenWeights_range5554 eigenWeights_range5562
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5570 16 := rangeAll_append eigenWeights_range5570 eigenWeights_range5578
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5554 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5522 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5586 16 := rangeAll_append eigenWeights_range5586 eigenWeights_range5594
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5602 16 := rangeAll_append eigenWeights_range5602 eigenWeights_range5610
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5586 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5618 16 := rangeAll_append eigenWeights_range5618 eigenWeights_range5626
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5634 16 := rangeAll_append eigenWeights_range5634 eigenWeights_range5642
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5618 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5586 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5522 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5650 16 := rangeAll_append eigenWeights_range5650 eigenWeights_range5658
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5666 16 := rangeAll_append eigenWeights_range5666 eigenWeights_range5674
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5650 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5682 16 := rangeAll_append eigenWeights_range5682 eigenWeights_range5690
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5698 16 := rangeAll_append eigenWeights_range5698 eigenWeights_range5706
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5682 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5650 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5714 16 := rangeAll_append eigenWeights_range5714 eigenWeights_range5722
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5730 16 := rangeAll_append eigenWeights_range5730 eigenWeights_range5738
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5714 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5746 16 := rangeAll_append eigenWeights_range5746 eigenWeights_range5754
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5762 11 := rangeAll_append eigenWeights_range5762 eigenWeights_range5770
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5746 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5714 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5650 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5522 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
