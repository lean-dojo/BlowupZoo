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
# The enclosures of the weights of the period rule are checked, nodes 3514 to 3764

## Motivation

Are the stored pairs of the nodes 3514 to 3764 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range3514` (one example): the nodes `3514` to `3521`.
* `eigenWeights_range3522` (one example): the nodes `3522` to `3529`.
* `eigenWeights_range3530` (one example): the nodes `3530` to `3537`.
* `eigenWeights_range3538` (one example): the nodes `3538` to `3545`.
* `eigenWeights_range3546` (one example): the nodes `3546` to `3553`.
* `eigenWeights_range3554` (one example): the nodes `3554` to `3561`.
* `eigenWeights_range3562` (one example): the nodes `3562` to `3569`.
* `eigenWeights_range3570` (one example): the nodes `3570` to `3577`.
* `eigenWeights_range3578` (one example): the nodes `3578` to `3585`.
* `eigenWeights_range3586` (one example): the nodes `3586` to `3593`.
* `eigenWeights_range3594` (one example): the nodes `3594` to `3601`.
* `eigenWeights_range3602` (one example): the nodes `3602` to `3609`.
* `eigenWeights_range3610` (one example): the nodes `3610` to `3617`.
* `eigenWeights_range3618` (one example): the nodes `3618` to `3625`.
* `eigenWeights_range3626` (one example): the nodes `3626` to `3633`.
* `eigenWeights_range3634` (one example): the nodes `3634` to `3641`.
* `eigenWeights_range3642` (one example): the nodes `3642` to `3649`.
* `eigenWeights_range3650` (one example): the nodes `3650` to `3657`.
* `eigenWeights_range3658` (one example): the nodes `3658` to `3665`.
* `eigenWeights_range3666` (one example): the nodes `3666` to `3673`.
* `eigenWeights_range3674` (one example): the nodes `3674` to `3681`.
* `eigenWeights_range3682` (one example): the nodes `3682` to `3689`.
* `eigenWeights_range3690` (one example): the nodes `3690` to `3697`.
* `eigenWeights_range3698` (one example): the nodes `3698` to `3705`.
* `eigenWeights_range3706` (one example): the nodes `3706` to `3713`.
* `eigenWeights_range3714` (one example): the nodes `3714` to `3721`.
* `eigenWeights_range3722` (one example): the nodes `3722` to `3729`.
* `eigenWeights_range3730` (one example): the nodes `3730` to `3737`.
* `eigenWeights_range3738` (one example): the nodes `3738` to `3745`.
* `eigenWeights_range3746` (one example): the nodes `3746` to `3753`.
* `eigenWeights_range3754` (one example): the nodes `3754` to `3761`.
* `eigenWeights_range3762` (one example): the nodes `3762` to `3764`.
* `eigenWeights_block3514` (one example): the nodes `3514` to `3764` together.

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

/-- The stored pairs of the nodes `3514 ≤ i < 3522` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3514 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3514 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3522 ≤ i < 3530` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3522 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3522 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3530 ≤ i < 3538` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3530 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3530 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3538 ≤ i < 3546` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3538 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3538 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3546 ≤ i < 3554` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3546 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3546 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3554 ≤ i < 3562` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3554 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3554 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3562 ≤ i < 3570` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3562 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3562 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3570 ≤ i < 3578` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3570 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3570 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3578 ≤ i < 3586` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3578 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3578 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3586 ≤ i < 3594` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3586 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3586 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3594 ≤ i < 3602` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3594 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3594 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3602 ≤ i < 3610` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3602 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3602 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3610 ≤ i < 3618` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3610 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3610 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3618 ≤ i < 3626` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3618 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3618 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3626 ≤ i < 3634` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3626 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3626 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3634 ≤ i < 3642` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3634 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3634 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3642 ≤ i < 3650` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3642 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3642 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3650 ≤ i < 3658` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3650 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3650 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3658 ≤ i < 3666` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3658 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3658 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3666 ≤ i < 3674` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3666 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3666 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3674 ≤ i < 3682` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3674 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3674 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3682 ≤ i < 3690` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3682 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3682 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3690 ≤ i < 3698` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3690 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3690 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3698 ≤ i < 3706` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3698 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3698 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3706 ≤ i < 3714` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3706 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3706 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3714 ≤ i < 3722` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3714 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3714 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3722 ≤ i < 3730` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3722 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3722 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3730 ≤ i < 3738` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3730 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3730 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3738 ≤ i < 3746` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3738 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3738 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3746 ≤ i < 3754` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3746 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3746 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3754 ≤ i < 3762` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3754 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3754 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3762 ≤ i < 3765` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3762 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3762 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3514 ≤ i < 3765` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block3514 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3514 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3514 16 := rangeAll_append eigenWeights_range3514 eigenWeights_range3522
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3530 16 := rangeAll_append eigenWeights_range3530 eigenWeights_range3538
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3514 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3546 16 := rangeAll_append eigenWeights_range3546 eigenWeights_range3554
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3562 16 := rangeAll_append eigenWeights_range3562 eigenWeights_range3570
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3546 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3514 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3578 16 := rangeAll_append eigenWeights_range3578 eigenWeights_range3586
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3594 16 := rangeAll_append eigenWeights_range3594 eigenWeights_range3602
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3578 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3610 16 := rangeAll_append eigenWeights_range3610 eigenWeights_range3618
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3626 16 := rangeAll_append eigenWeights_range3626 eigenWeights_range3634
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3610 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3578 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3514 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3642 16 := rangeAll_append eigenWeights_range3642 eigenWeights_range3650
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3658 16 := rangeAll_append eigenWeights_range3658 eigenWeights_range3666
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3642 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3674 16 := rangeAll_append eigenWeights_range3674 eigenWeights_range3682
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3690 16 := rangeAll_append eigenWeights_range3690 eigenWeights_range3698
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3674 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3642 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3706 16 := rangeAll_append eigenWeights_range3706 eigenWeights_range3714
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3722 16 := rangeAll_append eigenWeights_range3722 eigenWeights_range3730
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3706 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3738 16 := rangeAll_append eigenWeights_range3738 eigenWeights_range3746
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3754 11 := rangeAll_append eigenWeights_range3754 eigenWeights_range3762
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3738 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3706 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3642 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3514 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
