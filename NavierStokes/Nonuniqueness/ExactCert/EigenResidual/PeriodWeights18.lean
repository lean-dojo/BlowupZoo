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
# The enclosures of the weights of the period rule are checked, nodes 4518 to 4768

## Motivation

Are the stored pairs of the nodes 4518 to 4768 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range4518` (one example): the nodes `4518` to `4525`.
* `eigenWeights_range4526` (one example): the nodes `4526` to `4533`.
* `eigenWeights_range4534` (one example): the nodes `4534` to `4541`.
* `eigenWeights_range4542` (one example): the nodes `4542` to `4549`.
* `eigenWeights_range4550` (one example): the nodes `4550` to `4557`.
* `eigenWeights_range4558` (one example): the nodes `4558` to `4565`.
* `eigenWeights_range4566` (one example): the nodes `4566` to `4573`.
* `eigenWeights_range4574` (one example): the nodes `4574` to `4581`.
* `eigenWeights_range4582` (one example): the nodes `4582` to `4589`.
* `eigenWeights_range4590` (one example): the nodes `4590` to `4597`.
* `eigenWeights_range4598` (one example): the nodes `4598` to `4605`.
* `eigenWeights_range4606` (one example): the nodes `4606` to `4613`.
* `eigenWeights_range4614` (one example): the nodes `4614` to `4621`.
* `eigenWeights_range4622` (one example): the nodes `4622` to `4629`.
* `eigenWeights_range4630` (one example): the nodes `4630` to `4637`.
* `eigenWeights_range4638` (one example): the nodes `4638` to `4645`.
* `eigenWeights_range4646` (one example): the nodes `4646` to `4653`.
* `eigenWeights_range4654` (one example): the nodes `4654` to `4661`.
* `eigenWeights_range4662` (one example): the nodes `4662` to `4669`.
* `eigenWeights_range4670` (one example): the nodes `4670` to `4677`.
* `eigenWeights_range4678` (one example): the nodes `4678` to `4685`.
* `eigenWeights_range4686` (one example): the nodes `4686` to `4693`.
* `eigenWeights_range4694` (one example): the nodes `4694` to `4701`.
* `eigenWeights_range4702` (one example): the nodes `4702` to `4709`.
* `eigenWeights_range4710` (one example): the nodes `4710` to `4717`.
* `eigenWeights_range4718` (one example): the nodes `4718` to `4725`.
* `eigenWeights_range4726` (one example): the nodes `4726` to `4733`.
* `eigenWeights_range4734` (one example): the nodes `4734` to `4741`.
* `eigenWeights_range4742` (one example): the nodes `4742` to `4749`.
* `eigenWeights_range4750` (one example): the nodes `4750` to `4757`.
* `eigenWeights_range4758` (one example): the nodes `4758` to `4765`.
* `eigenWeights_range4766` (one example): the nodes `4766` to `4768`.
* `eigenWeights_block4518` (one example): the nodes `4518` to `4768` together.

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

/-- The stored pairs of the nodes `4518 ≤ i < 4526` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4518 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4518 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4526 ≤ i < 4534` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4526 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4526 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4534 ≤ i < 4542` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4534 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4534 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4542 ≤ i < 4550` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4542 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4542 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4550 ≤ i < 4558` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4550 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4550 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4558 ≤ i < 4566` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4558 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4558 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4566 ≤ i < 4574` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4566 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4566 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4574 ≤ i < 4582` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4574 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4574 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4582 ≤ i < 4590` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4582 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4582 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4590 ≤ i < 4598` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4590 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4590 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4598 ≤ i < 4606` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4598 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4598 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4606 ≤ i < 4614` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4606 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4606 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4614 ≤ i < 4622` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4614 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4614 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4622 ≤ i < 4630` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4622 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4622 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4630 ≤ i < 4638` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4630 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4630 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4638 ≤ i < 4646` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4638 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4638 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4646 ≤ i < 4654` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4646 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4646 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4654 ≤ i < 4662` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4654 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4654 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4662 ≤ i < 4670` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4662 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4662 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4670 ≤ i < 4678` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4670 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4670 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4678 ≤ i < 4686` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4678 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4678 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4686 ≤ i < 4694` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4686 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4686 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4694 ≤ i < 4702` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4694 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4694 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4702 ≤ i < 4710` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4702 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4702 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4710 ≤ i < 4718` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4710 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4710 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4718 ≤ i < 4726` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4718 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4718 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4726 ≤ i < 4734` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4726 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4726 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4734 ≤ i < 4742` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4734 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4734 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4742 ≤ i < 4750` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4742 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4742 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4750 ≤ i < 4758` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4750 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4750 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4758 ≤ i < 4766` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4758 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4758 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4766 ≤ i < 4769` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4766 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4766 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4518 ≤ i < 4769` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block4518 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4518 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4518 16 := rangeAll_append eigenWeights_range4518 eigenWeights_range4526
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4534 16 := rangeAll_append eigenWeights_range4534 eigenWeights_range4542
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4518 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4550 16 := rangeAll_append eigenWeights_range4550 eigenWeights_range4558
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4566 16 := rangeAll_append eigenWeights_range4566 eigenWeights_range4574
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4550 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4518 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4582 16 := rangeAll_append eigenWeights_range4582 eigenWeights_range4590
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4598 16 := rangeAll_append eigenWeights_range4598 eigenWeights_range4606
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4582 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4614 16 := rangeAll_append eigenWeights_range4614 eigenWeights_range4622
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4630 16 := rangeAll_append eigenWeights_range4630 eigenWeights_range4638
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4614 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4582 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4518 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4646 16 := rangeAll_append eigenWeights_range4646 eigenWeights_range4654
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4662 16 := rangeAll_append eigenWeights_range4662 eigenWeights_range4670
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4646 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4678 16 := rangeAll_append eigenWeights_range4678 eigenWeights_range4686
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4694 16 := rangeAll_append eigenWeights_range4694 eigenWeights_range4702
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4678 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4646 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4710 16 := rangeAll_append eigenWeights_range4710 eigenWeights_range4718
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4726 16 := rangeAll_append eigenWeights_range4726 eigenWeights_range4734
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4710 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4742 16 := rangeAll_append eigenWeights_range4742 eigenWeights_range4750
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4758 11 := rangeAll_append eigenWeights_range4758 eigenWeights_range4766
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4742 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4710 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4646 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4518 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
