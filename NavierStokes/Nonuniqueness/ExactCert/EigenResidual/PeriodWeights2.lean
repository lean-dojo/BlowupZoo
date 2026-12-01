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
# The enclosures of the weights of the period rule are checked, nodes 502 to 752

## Motivation

Are the stored pairs of the nodes 502 to 752 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range502` (one example): the nodes `502` to `509`.
* `eigenWeights_range510` (one example): the nodes `510` to `517`.
* `eigenWeights_range518` (one example): the nodes `518` to `525`.
* `eigenWeights_range526` (one example): the nodes `526` to `533`.
* `eigenWeights_range534` (one example): the nodes `534` to `541`.
* `eigenWeights_range542` (one example): the nodes `542` to `549`.
* `eigenWeights_range550` (one example): the nodes `550` to `557`.
* `eigenWeights_range558` (one example): the nodes `558` to `565`.
* `eigenWeights_range566` (one example): the nodes `566` to `573`.
* `eigenWeights_range574` (one example): the nodes `574` to `581`.
* `eigenWeights_range582` (one example): the nodes `582` to `589`.
* `eigenWeights_range590` (one example): the nodes `590` to `597`.
* `eigenWeights_range598` (one example): the nodes `598` to `605`.
* `eigenWeights_range606` (one example): the nodes `606` to `613`.
* `eigenWeights_range614` (one example): the nodes `614` to `621`.
* `eigenWeights_range622` (one example): the nodes `622` to `629`.
* `eigenWeights_range630` (one example): the nodes `630` to `637`.
* `eigenWeights_range638` (one example): the nodes `638` to `645`.
* `eigenWeights_range646` (one example): the nodes `646` to `653`.
* `eigenWeights_range654` (one example): the nodes `654` to `661`.
* `eigenWeights_range662` (one example): the nodes `662` to `669`.
* `eigenWeights_range670` (one example): the nodes `670` to `677`.
* `eigenWeights_range678` (one example): the nodes `678` to `685`.
* `eigenWeights_range686` (one example): the nodes `686` to `693`.
* `eigenWeights_range694` (one example): the nodes `694` to `701`.
* `eigenWeights_range702` (one example): the nodes `702` to `709`.
* `eigenWeights_range710` (one example): the nodes `710` to `717`.
* `eigenWeights_range718` (one example): the nodes `718` to `725`.
* `eigenWeights_range726` (one example): the nodes `726` to `733`.
* `eigenWeights_range734` (one example): the nodes `734` to `741`.
* `eigenWeights_range742` (one example): the nodes `742` to `749`.
* `eigenWeights_range750` (one example): the nodes `750` to `752`.
* `eigenWeights_block502` (one example): the nodes `502` to `752` together.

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

/-- The stored pairs of the nodes `502 ≤ i < 510` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range502 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 502 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `510 ≤ i < 518` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range510 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 510 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `518 ≤ i < 526` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range518 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 518 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `526 ≤ i < 534` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range526 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 526 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `534 ≤ i < 542` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range534 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 534 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `542 ≤ i < 550` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range542 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 542 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `550 ≤ i < 558` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range550 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 550 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `558 ≤ i < 566` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range558 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 558 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `566 ≤ i < 574` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range566 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 566 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `574 ≤ i < 582` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range574 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 574 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `582 ≤ i < 590` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range582 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 582 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `590 ≤ i < 598` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range590 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 590 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `598 ≤ i < 606` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range598 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 598 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `606 ≤ i < 614` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range606 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 606 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `614 ≤ i < 622` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range614 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 614 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `622 ≤ i < 630` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range622 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 622 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `630 ≤ i < 638` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range630 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 630 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `638 ≤ i < 646` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range638 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 638 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `646 ≤ i < 654` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range646 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 646 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `654 ≤ i < 662` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range654 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 654 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `662 ≤ i < 670` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range662 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 662 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `670 ≤ i < 678` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range670 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 670 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `678 ≤ i < 686` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range678 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 678 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `686 ≤ i < 694` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range686 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 686 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `694 ≤ i < 702` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range694 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 694 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `702 ≤ i < 710` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range702 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 702 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `710 ≤ i < 718` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range710 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 710 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `718 ≤ i < 726` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range718 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 718 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `726 ≤ i < 734` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range726 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 726 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `734 ≤ i < 742` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range734 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 734 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `742 ≤ i < 750` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range742 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 742 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `750 ≤ i < 753` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range750 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 750 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `502 ≤ i < 753` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block502 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 502 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      502 16 := rangeAll_append eigenWeights_range502 eigenWeights_range510
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      518 16 := rangeAll_append eigenWeights_range518 eigenWeights_range526
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      502 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      534 16 := rangeAll_append eigenWeights_range534 eigenWeights_range542
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      550 16 := rangeAll_append eigenWeights_range550 eigenWeights_range558
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      534 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      502 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      566 16 := rangeAll_append eigenWeights_range566 eigenWeights_range574
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      582 16 := rangeAll_append eigenWeights_range582 eigenWeights_range590
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      566 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      598 16 := rangeAll_append eigenWeights_range598 eigenWeights_range606
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      614 16 := rangeAll_append eigenWeights_range614 eigenWeights_range622
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      598 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      566 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      502 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      630 16 := rangeAll_append eigenWeights_range630 eigenWeights_range638
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      646 16 := rangeAll_append eigenWeights_range646 eigenWeights_range654
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      630 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      662 16 := rangeAll_append eigenWeights_range662 eigenWeights_range670
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      678 16 := rangeAll_append eigenWeights_range678 eigenWeights_range686
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      662 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      630 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      694 16 := rangeAll_append eigenWeights_range694 eigenWeights_range702
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      710 16 := rangeAll_append eigenWeights_range710 eigenWeights_range718
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      694 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      726 16 := rangeAll_append eigenWeights_range726 eigenWeights_range734
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      742 11 := rangeAll_append eigenWeights_range742 eigenWeights_range750
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      726 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      694 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      630 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      502 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
