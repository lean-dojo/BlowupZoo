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
# The enclosures of the weights of the period rule are checked, nodes 2510 to 2760

## Motivation

Are the stored pairs of the nodes 2510 to 2760 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range2510` (one example): the nodes `2510` to `2517`.
* `eigenWeights_range2518` (one example): the nodes `2518` to `2525`.
* `eigenWeights_range2526` (one example): the nodes `2526` to `2533`.
* `eigenWeights_range2534` (one example): the nodes `2534` to `2541`.
* `eigenWeights_range2542` (one example): the nodes `2542` to `2549`.
* `eigenWeights_range2550` (one example): the nodes `2550` to `2557`.
* `eigenWeights_range2558` (one example): the nodes `2558` to `2565`.
* `eigenWeights_range2566` (one example): the nodes `2566` to `2573`.
* `eigenWeights_range2574` (one example): the nodes `2574` to `2581`.
* `eigenWeights_range2582` (one example): the nodes `2582` to `2589`.
* `eigenWeights_range2590` (one example): the nodes `2590` to `2597`.
* `eigenWeights_range2598` (one example): the nodes `2598` to `2605`.
* `eigenWeights_range2606` (one example): the nodes `2606` to `2613`.
* `eigenWeights_range2614` (one example): the nodes `2614` to `2621`.
* `eigenWeights_range2622` (one example): the nodes `2622` to `2629`.
* `eigenWeights_range2630` (one example): the nodes `2630` to `2637`.
* `eigenWeights_range2638` (one example): the nodes `2638` to `2645`.
* `eigenWeights_range2646` (one example): the nodes `2646` to `2653`.
* `eigenWeights_range2654` (one example): the nodes `2654` to `2661`.
* `eigenWeights_range2662` (one example): the nodes `2662` to `2669`.
* `eigenWeights_range2670` (one example): the nodes `2670` to `2677`.
* `eigenWeights_range2678` (one example): the nodes `2678` to `2685`.
* `eigenWeights_range2686` (one example): the nodes `2686` to `2693`.
* `eigenWeights_range2694` (one example): the nodes `2694` to `2701`.
* `eigenWeights_range2702` (one example): the nodes `2702` to `2709`.
* `eigenWeights_range2710` (one example): the nodes `2710` to `2717`.
* `eigenWeights_range2718` (one example): the nodes `2718` to `2725`.
* `eigenWeights_range2726` (one example): the nodes `2726` to `2733`.
* `eigenWeights_range2734` (one example): the nodes `2734` to `2741`.
* `eigenWeights_range2742` (one example): the nodes `2742` to `2749`.
* `eigenWeights_range2750` (one example): the nodes `2750` to `2757`.
* `eigenWeights_range2758` (one example): the nodes `2758` to `2760`.
* `eigenWeights_block2510` (one example): the nodes `2510` to `2760` together.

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

/-- The stored pairs of the nodes `2510 ≤ i < 2518` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2510 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2510 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2518 ≤ i < 2526` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2518 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2518 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2526 ≤ i < 2534` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2526 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2526 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2534 ≤ i < 2542` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2534 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2534 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2542 ≤ i < 2550` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2542 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2542 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2550 ≤ i < 2558` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2550 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2550 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2558 ≤ i < 2566` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2558 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2558 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2566 ≤ i < 2574` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2566 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2566 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2574 ≤ i < 2582` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2574 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2574 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2582 ≤ i < 2590` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2582 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2582 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2590 ≤ i < 2598` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2590 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2590 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2598 ≤ i < 2606` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2598 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2598 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2606 ≤ i < 2614` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2606 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2606 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2614 ≤ i < 2622` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2614 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2614 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2622 ≤ i < 2630` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2622 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2622 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2630 ≤ i < 2638` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2630 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2630 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2638 ≤ i < 2646` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2638 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2638 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2646 ≤ i < 2654` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2646 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2646 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2654 ≤ i < 2662` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2654 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2654 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2662 ≤ i < 2670` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2662 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2662 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2670 ≤ i < 2678` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2670 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2670 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2678 ≤ i < 2686` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2678 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2678 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2686 ≤ i < 2694` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2686 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2686 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2694 ≤ i < 2702` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2694 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2694 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2702 ≤ i < 2710` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2702 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2702 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2710 ≤ i < 2718` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2710 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2710 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2718 ≤ i < 2726` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2718 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2718 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2726 ≤ i < 2734` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2726 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2726 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2734 ≤ i < 2742` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2734 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2734 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2742 ≤ i < 2750` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2742 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2742 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2750 ≤ i < 2758` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2750 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2750 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2758 ≤ i < 2761` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2758 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2758 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2510 ≤ i < 2761` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block2510 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2510 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2510 16 := rangeAll_append eigenWeights_range2510 eigenWeights_range2518
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2526 16 := rangeAll_append eigenWeights_range2526 eigenWeights_range2534
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2510 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2542 16 := rangeAll_append eigenWeights_range2542 eigenWeights_range2550
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2558 16 := rangeAll_append eigenWeights_range2558 eigenWeights_range2566
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2542 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2510 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2574 16 := rangeAll_append eigenWeights_range2574 eigenWeights_range2582
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2590 16 := rangeAll_append eigenWeights_range2590 eigenWeights_range2598
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2574 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2606 16 := rangeAll_append eigenWeights_range2606 eigenWeights_range2614
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2622 16 := rangeAll_append eigenWeights_range2622 eigenWeights_range2630
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2606 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2574 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2510 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2638 16 := rangeAll_append eigenWeights_range2638 eigenWeights_range2646
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2654 16 := rangeAll_append eigenWeights_range2654 eigenWeights_range2662
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2638 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2670 16 := rangeAll_append eigenWeights_range2670 eigenWeights_range2678
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2686 16 := rangeAll_append eigenWeights_range2686 eigenWeights_range2694
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2670 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2638 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2702 16 := rangeAll_append eigenWeights_range2702 eigenWeights_range2710
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2718 16 := rangeAll_append eigenWeights_range2718 eigenWeights_range2726
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2702 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2734 16 := rangeAll_append eigenWeights_range2734 eigenWeights_range2742
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2750 11 := rangeAll_append eigenWeights_range2750 eigenWeights_range2758
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2734 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2702 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2638 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2510 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
