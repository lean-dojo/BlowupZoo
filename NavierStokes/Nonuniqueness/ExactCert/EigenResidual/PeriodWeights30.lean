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
# The enclosures of the weights of the period rule are checked, nodes 7530 to 7780

## Motivation

Are the stored pairs of the nodes 7530 to 7780 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range7530` (one example): the nodes `7530` to `7537`.
* `eigenWeights_range7538` (one example): the nodes `7538` to `7545`.
* `eigenWeights_range7546` (one example): the nodes `7546` to `7553`.
* `eigenWeights_range7554` (one example): the nodes `7554` to `7561`.
* `eigenWeights_range7562` (one example): the nodes `7562` to `7569`.
* `eigenWeights_range7570` (one example): the nodes `7570` to `7577`.
* `eigenWeights_range7578` (one example): the nodes `7578` to `7585`.
* `eigenWeights_range7586` (one example): the nodes `7586` to `7593`.
* `eigenWeights_range7594` (one example): the nodes `7594` to `7601`.
* `eigenWeights_range7602` (one example): the nodes `7602` to `7609`.
* `eigenWeights_range7610` (one example): the nodes `7610` to `7617`.
* `eigenWeights_range7618` (one example): the nodes `7618` to `7625`.
* `eigenWeights_range7626` (one example): the nodes `7626` to `7633`.
* `eigenWeights_range7634` (one example): the nodes `7634` to `7641`.
* `eigenWeights_range7642` (one example): the nodes `7642` to `7649`.
* `eigenWeights_range7650` (one example): the nodes `7650` to `7657`.
* `eigenWeights_range7658` (one example): the nodes `7658` to `7665`.
* `eigenWeights_range7666` (one example): the nodes `7666` to `7673`.
* `eigenWeights_range7674` (one example): the nodes `7674` to `7681`.
* `eigenWeights_range7682` (one example): the nodes `7682` to `7689`.
* `eigenWeights_range7690` (one example): the nodes `7690` to `7697`.
* `eigenWeights_range7698` (one example): the nodes `7698` to `7705`.
* `eigenWeights_range7706` (one example): the nodes `7706` to `7713`.
* `eigenWeights_range7714` (one example): the nodes `7714` to `7721`.
* `eigenWeights_range7722` (one example): the nodes `7722` to `7729`.
* `eigenWeights_range7730` (one example): the nodes `7730` to `7737`.
* `eigenWeights_range7738` (one example): the nodes `7738` to `7745`.
* `eigenWeights_range7746` (one example): the nodes `7746` to `7753`.
* `eigenWeights_range7754` (one example): the nodes `7754` to `7761`.
* `eigenWeights_range7762` (one example): the nodes `7762` to `7769`.
* `eigenWeights_range7770` (one example): the nodes `7770` to `7777`.
* `eigenWeights_range7778` (one example): the nodes `7778` to `7780`.
* `eigenWeights_block7530` (one example): the nodes `7530` to `7780` together.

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

/-- The stored pairs of the nodes `7530 ≤ i < 7538` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7530 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7530 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7538 ≤ i < 7546` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7538 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7538 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7546 ≤ i < 7554` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7546 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7546 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7554 ≤ i < 7562` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7554 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7554 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7562 ≤ i < 7570` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7562 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7562 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7570 ≤ i < 7578` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7570 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7570 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7578 ≤ i < 7586` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7578 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7578 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7586 ≤ i < 7594` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7586 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7586 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7594 ≤ i < 7602` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7594 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7594 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7602 ≤ i < 7610` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7602 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7602 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7610 ≤ i < 7618` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7610 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7610 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7618 ≤ i < 7626` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7618 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7618 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7626 ≤ i < 7634` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7626 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7626 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7634 ≤ i < 7642` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7634 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7634 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7642 ≤ i < 7650` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7642 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7642 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7650 ≤ i < 7658` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7650 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7650 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7658 ≤ i < 7666` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7658 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7658 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7666 ≤ i < 7674` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7666 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7666 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7674 ≤ i < 7682` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7674 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7674 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7682 ≤ i < 7690` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7682 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7682 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7690 ≤ i < 7698` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7690 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7690 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7698 ≤ i < 7706` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7698 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7698 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7706 ≤ i < 7714` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7706 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7706 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7714 ≤ i < 7722` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7714 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7714 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7722 ≤ i < 7730` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7722 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7722 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7730 ≤ i < 7738` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7730 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7730 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7738 ≤ i < 7746` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7738 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7738 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7746 ≤ i < 7754` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7746 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7746 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7754 ≤ i < 7762` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7754 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7754 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7762 ≤ i < 7770` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7762 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7762 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7770 ≤ i < 7778` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7770 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7770 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7778 ≤ i < 7781` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7778 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7778 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7530 ≤ i < 7781` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block7530 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7530 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7530 16 := rangeAll_append eigenWeights_range7530 eigenWeights_range7538
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7546 16 := rangeAll_append eigenWeights_range7546 eigenWeights_range7554
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7530 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7562 16 := rangeAll_append eigenWeights_range7562 eigenWeights_range7570
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7578 16 := rangeAll_append eigenWeights_range7578 eigenWeights_range7586
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7562 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7530 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7594 16 := rangeAll_append eigenWeights_range7594 eigenWeights_range7602
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7610 16 := rangeAll_append eigenWeights_range7610 eigenWeights_range7618
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7594 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7626 16 := rangeAll_append eigenWeights_range7626 eigenWeights_range7634
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7642 16 := rangeAll_append eigenWeights_range7642 eigenWeights_range7650
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7626 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7594 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7530 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7658 16 := rangeAll_append eigenWeights_range7658 eigenWeights_range7666
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7674 16 := rangeAll_append eigenWeights_range7674 eigenWeights_range7682
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7658 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7690 16 := rangeAll_append eigenWeights_range7690 eigenWeights_range7698
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7706 16 := rangeAll_append eigenWeights_range7706 eigenWeights_range7714
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7690 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7658 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7722 16 := rangeAll_append eigenWeights_range7722 eigenWeights_range7730
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7738 16 := rangeAll_append eigenWeights_range7738 eigenWeights_range7746
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7722 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7754 16 := rangeAll_append eigenWeights_range7754 eigenWeights_range7762
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7770 11 := rangeAll_append eigenWeights_range7770 eigenWeights_range7778
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7754 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7722 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7658 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7530 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
