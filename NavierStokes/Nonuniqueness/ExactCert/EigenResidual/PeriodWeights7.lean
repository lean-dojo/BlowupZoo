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
# The enclosures of the weights of the period rule are checked, nodes 1757 to 2007

## Motivation

Are the stored pairs of the nodes 1757 to 2007 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range1757` (one example): the nodes `1757` to `1764`.
* `eigenWeights_range1765` (one example): the nodes `1765` to `1772`.
* `eigenWeights_range1773` (one example): the nodes `1773` to `1780`.
* `eigenWeights_range1781` (one example): the nodes `1781` to `1788`.
* `eigenWeights_range1789` (one example): the nodes `1789` to `1796`.
* `eigenWeights_range1797` (one example): the nodes `1797` to `1804`.
* `eigenWeights_range1805` (one example): the nodes `1805` to `1812`.
* `eigenWeights_range1813` (one example): the nodes `1813` to `1820`.
* `eigenWeights_range1821` (one example): the nodes `1821` to `1828`.
* `eigenWeights_range1829` (one example): the nodes `1829` to `1836`.
* `eigenWeights_range1837` (one example): the nodes `1837` to `1844`.
* `eigenWeights_range1845` (one example): the nodes `1845` to `1852`.
* `eigenWeights_range1853` (one example): the nodes `1853` to `1860`.
* `eigenWeights_range1861` (one example): the nodes `1861` to `1868`.
* `eigenWeights_range1869` (one example): the nodes `1869` to `1876`.
* `eigenWeights_range1877` (one example): the nodes `1877` to `1884`.
* `eigenWeights_range1885` (one example): the nodes `1885` to `1892`.
* `eigenWeights_range1893` (one example): the nodes `1893` to `1900`.
* `eigenWeights_range1901` (one example): the nodes `1901` to `1908`.
* `eigenWeights_range1909` (one example): the nodes `1909` to `1916`.
* `eigenWeights_range1917` (one example): the nodes `1917` to `1924`.
* `eigenWeights_range1925` (one example): the nodes `1925` to `1932`.
* `eigenWeights_range1933` (one example): the nodes `1933` to `1940`.
* `eigenWeights_range1941` (one example): the nodes `1941` to `1948`.
* `eigenWeights_range1949` (one example): the nodes `1949` to `1956`.
* `eigenWeights_range1957` (one example): the nodes `1957` to `1964`.
* `eigenWeights_range1965` (one example): the nodes `1965` to `1972`.
* `eigenWeights_range1973` (one example): the nodes `1973` to `1980`.
* `eigenWeights_range1981` (one example): the nodes `1981` to `1988`.
* `eigenWeights_range1989` (one example): the nodes `1989` to `1996`.
* `eigenWeights_range1997` (one example): the nodes `1997` to `2004`.
* `eigenWeights_range2005` (one example): the nodes `2005` to `2007`.
* `eigenWeights_block1757` (one example): the nodes `1757` to `2007` together.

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

/-- The stored pairs of the nodes `1757 ≤ i < 1765` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1757 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1757 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1765 ≤ i < 1773` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1765 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1765 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1773 ≤ i < 1781` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1773 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1773 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1781 ≤ i < 1789` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1781 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1781 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1789 ≤ i < 1797` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1789 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1789 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1797 ≤ i < 1805` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1797 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1797 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1805 ≤ i < 1813` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1805 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1805 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1813 ≤ i < 1821` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1813 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1813 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1821 ≤ i < 1829` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1821 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1821 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1829 ≤ i < 1837` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1829 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1829 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1837 ≤ i < 1845` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1837 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1837 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1845 ≤ i < 1853` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1845 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1845 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1853 ≤ i < 1861` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1853 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1853 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1861 ≤ i < 1869` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1861 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1861 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1869 ≤ i < 1877` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1869 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1869 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1877 ≤ i < 1885` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1877 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1877 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1885 ≤ i < 1893` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1885 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1885 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1893 ≤ i < 1901` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1893 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1893 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1901 ≤ i < 1909` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1901 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1901 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1909 ≤ i < 1917` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1909 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1909 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1917 ≤ i < 1925` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1917 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1917 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1925 ≤ i < 1933` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1925 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1925 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1933 ≤ i < 1941` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1933 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1933 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1941 ≤ i < 1949` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1941 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1941 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1949 ≤ i < 1957` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1949 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1949 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1957 ≤ i < 1965` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1957 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1957 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1965 ≤ i < 1973` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1965 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1965 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1973 ≤ i < 1981` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1973 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1973 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1981 ≤ i < 1989` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1981 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1981 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1989 ≤ i < 1997` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1989 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1989 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1997 ≤ i < 2005` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1997 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1997 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2005 ≤ i < 2008` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2005 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2005 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1757 ≤ i < 2008` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block1757 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1757 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1757 16 := rangeAll_append eigenWeights_range1757 eigenWeights_range1765
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1773 16 := rangeAll_append eigenWeights_range1773 eigenWeights_range1781
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1757 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1789 16 := rangeAll_append eigenWeights_range1789 eigenWeights_range1797
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1805 16 := rangeAll_append eigenWeights_range1805 eigenWeights_range1813
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1789 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1757 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1821 16 := rangeAll_append eigenWeights_range1821 eigenWeights_range1829
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1837 16 := rangeAll_append eigenWeights_range1837 eigenWeights_range1845
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1821 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1853 16 := rangeAll_append eigenWeights_range1853 eigenWeights_range1861
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1869 16 := rangeAll_append eigenWeights_range1869 eigenWeights_range1877
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1853 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1821 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1757 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1885 16 := rangeAll_append eigenWeights_range1885 eigenWeights_range1893
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1901 16 := rangeAll_append eigenWeights_range1901 eigenWeights_range1909
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1885 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1917 16 := rangeAll_append eigenWeights_range1917 eigenWeights_range1925
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1933 16 := rangeAll_append eigenWeights_range1933 eigenWeights_range1941
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1917 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1885 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1949 16 := rangeAll_append eigenWeights_range1949 eigenWeights_range1957
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1965 16 := rangeAll_append eigenWeights_range1965 eigenWeights_range1973
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1949 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1981 16 := rangeAll_append eigenWeights_range1981 eigenWeights_range1989
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1997 11 := rangeAll_append eigenWeights_range1997 eigenWeights_range2005
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1981 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1949 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1885 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1757 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
