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
# The enclosures of the weights of the period rule are checked, nodes 1506 to 1756

## Motivation

Are the stored pairs of the nodes 1506 to 1756 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range1506` (one example): the nodes `1506` to `1513`.
* `eigenWeights_range1514` (one example): the nodes `1514` to `1521`.
* `eigenWeights_range1522` (one example): the nodes `1522` to `1529`.
* `eigenWeights_range1530` (one example): the nodes `1530` to `1537`.
* `eigenWeights_range1538` (one example): the nodes `1538` to `1545`.
* `eigenWeights_range1546` (one example): the nodes `1546` to `1553`.
* `eigenWeights_range1554` (one example): the nodes `1554` to `1561`.
* `eigenWeights_range1562` (one example): the nodes `1562` to `1569`.
* `eigenWeights_range1570` (one example): the nodes `1570` to `1577`.
* `eigenWeights_range1578` (one example): the nodes `1578` to `1585`.
* `eigenWeights_range1586` (one example): the nodes `1586` to `1593`.
* `eigenWeights_range1594` (one example): the nodes `1594` to `1601`.
* `eigenWeights_range1602` (one example): the nodes `1602` to `1609`.
* `eigenWeights_range1610` (one example): the nodes `1610` to `1617`.
* `eigenWeights_range1618` (one example): the nodes `1618` to `1625`.
* `eigenWeights_range1626` (one example): the nodes `1626` to `1633`.
* `eigenWeights_range1634` (one example): the nodes `1634` to `1641`.
* `eigenWeights_range1642` (one example): the nodes `1642` to `1649`.
* `eigenWeights_range1650` (one example): the nodes `1650` to `1657`.
* `eigenWeights_range1658` (one example): the nodes `1658` to `1665`.
* `eigenWeights_range1666` (one example): the nodes `1666` to `1673`.
* `eigenWeights_range1674` (one example): the nodes `1674` to `1681`.
* `eigenWeights_range1682` (one example): the nodes `1682` to `1689`.
* `eigenWeights_range1690` (one example): the nodes `1690` to `1697`.
* `eigenWeights_range1698` (one example): the nodes `1698` to `1705`.
* `eigenWeights_range1706` (one example): the nodes `1706` to `1713`.
* `eigenWeights_range1714` (one example): the nodes `1714` to `1721`.
* `eigenWeights_range1722` (one example): the nodes `1722` to `1729`.
* `eigenWeights_range1730` (one example): the nodes `1730` to `1737`.
* `eigenWeights_range1738` (one example): the nodes `1738` to `1745`.
* `eigenWeights_range1746` (one example): the nodes `1746` to `1753`.
* `eigenWeights_range1754` (one example): the nodes `1754` to `1756`.
* `eigenWeights_block1506` (one example): the nodes `1506` to `1756` together.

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

/-- The stored pairs of the nodes `1506 ≤ i < 1514` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1506 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1506 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1514 ≤ i < 1522` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1514 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1514 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1522 ≤ i < 1530` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1522 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1522 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1530 ≤ i < 1538` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1530 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1530 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1538 ≤ i < 1546` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1538 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1538 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1546 ≤ i < 1554` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1546 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1546 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1554 ≤ i < 1562` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1554 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1554 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1562 ≤ i < 1570` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1562 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1562 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1570 ≤ i < 1578` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1570 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1570 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1578 ≤ i < 1586` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1578 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1578 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1586 ≤ i < 1594` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1586 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1586 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1594 ≤ i < 1602` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1594 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1594 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1602 ≤ i < 1610` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1602 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1602 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1610 ≤ i < 1618` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1610 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1610 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1618 ≤ i < 1626` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1618 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1618 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1626 ≤ i < 1634` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1626 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1626 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1634 ≤ i < 1642` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1634 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1634 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1642 ≤ i < 1650` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1642 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1642 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1650 ≤ i < 1658` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1650 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1650 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1658 ≤ i < 1666` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1658 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1658 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1666 ≤ i < 1674` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1666 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1666 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1674 ≤ i < 1682` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1674 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1674 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1682 ≤ i < 1690` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1682 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1682 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1690 ≤ i < 1698` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1690 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1690 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1698 ≤ i < 1706` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1698 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1698 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1706 ≤ i < 1714` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1706 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1706 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1714 ≤ i < 1722` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1714 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1714 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1722 ≤ i < 1730` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1722 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1722 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1730 ≤ i < 1738` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1730 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1730 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1738 ≤ i < 1746` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1738 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1738 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1746 ≤ i < 1754` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1746 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1746 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1754 ≤ i < 1757` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1754 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1754 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1506 ≤ i < 1757` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block1506 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1506 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1506 16 := rangeAll_append eigenWeights_range1506 eigenWeights_range1514
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1522 16 := rangeAll_append eigenWeights_range1522 eigenWeights_range1530
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1506 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1538 16 := rangeAll_append eigenWeights_range1538 eigenWeights_range1546
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1554 16 := rangeAll_append eigenWeights_range1554 eigenWeights_range1562
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1538 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1506 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1570 16 := rangeAll_append eigenWeights_range1570 eigenWeights_range1578
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1586 16 := rangeAll_append eigenWeights_range1586 eigenWeights_range1594
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1570 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1602 16 := rangeAll_append eigenWeights_range1602 eigenWeights_range1610
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1618 16 := rangeAll_append eigenWeights_range1618 eigenWeights_range1626
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1602 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1570 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1506 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1634 16 := rangeAll_append eigenWeights_range1634 eigenWeights_range1642
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1650 16 := rangeAll_append eigenWeights_range1650 eigenWeights_range1658
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1634 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1666 16 := rangeAll_append eigenWeights_range1666 eigenWeights_range1674
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1682 16 := rangeAll_append eigenWeights_range1682 eigenWeights_range1690
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1666 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1634 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1698 16 := rangeAll_append eigenWeights_range1698 eigenWeights_range1706
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1714 16 := rangeAll_append eigenWeights_range1714 eigenWeights_range1722
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1698 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1730 16 := rangeAll_append eigenWeights_range1730 eigenWeights_range1738
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1746 11 := rangeAll_append eigenWeights_range1746 eigenWeights_range1754
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1730 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1698 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1634 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1506 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
