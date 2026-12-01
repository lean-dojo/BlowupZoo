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
# The enclosures of the weights of the period rule are checked, nodes 6526 to 6776

## Motivation

Are the stored pairs of the nodes 6526 to 6776 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range6526` (one example): the nodes `6526` to `6533`.
* `eigenWeights_range6534` (one example): the nodes `6534` to `6541`.
* `eigenWeights_range6542` (one example): the nodes `6542` to `6549`.
* `eigenWeights_range6550` (one example): the nodes `6550` to `6557`.
* `eigenWeights_range6558` (one example): the nodes `6558` to `6565`.
* `eigenWeights_range6566` (one example): the nodes `6566` to `6573`.
* `eigenWeights_range6574` (one example): the nodes `6574` to `6581`.
* `eigenWeights_range6582` (one example): the nodes `6582` to `6589`.
* `eigenWeights_range6590` (one example): the nodes `6590` to `6597`.
* `eigenWeights_range6598` (one example): the nodes `6598` to `6605`.
* `eigenWeights_range6606` (one example): the nodes `6606` to `6613`.
* `eigenWeights_range6614` (one example): the nodes `6614` to `6621`.
* `eigenWeights_range6622` (one example): the nodes `6622` to `6629`.
* `eigenWeights_range6630` (one example): the nodes `6630` to `6637`.
* `eigenWeights_range6638` (one example): the nodes `6638` to `6645`.
* `eigenWeights_range6646` (one example): the nodes `6646` to `6653`.
* `eigenWeights_range6654` (one example): the nodes `6654` to `6661`.
* `eigenWeights_range6662` (one example): the nodes `6662` to `6669`.
* `eigenWeights_range6670` (one example): the nodes `6670` to `6677`.
* `eigenWeights_range6678` (one example): the nodes `6678` to `6685`.
* `eigenWeights_range6686` (one example): the nodes `6686` to `6693`.
* `eigenWeights_range6694` (one example): the nodes `6694` to `6701`.
* `eigenWeights_range6702` (one example): the nodes `6702` to `6709`.
* `eigenWeights_range6710` (one example): the nodes `6710` to `6717`.
* `eigenWeights_range6718` (one example): the nodes `6718` to `6725`.
* `eigenWeights_range6726` (one example): the nodes `6726` to `6733`.
* `eigenWeights_range6734` (one example): the nodes `6734` to `6741`.
* `eigenWeights_range6742` (one example): the nodes `6742` to `6749`.
* `eigenWeights_range6750` (one example): the nodes `6750` to `6757`.
* `eigenWeights_range6758` (one example): the nodes `6758` to `6765`.
* `eigenWeights_range6766` (one example): the nodes `6766` to `6773`.
* `eigenWeights_range6774` (one example): the nodes `6774` to `6776`.
* `eigenWeights_block6526` (one example): the nodes `6526` to `6776` together.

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

/-- The stored pairs of the nodes `6526 ≤ i < 6534` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6526 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6526 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6534 ≤ i < 6542` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6534 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6534 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6542 ≤ i < 6550` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6542 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6542 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6550 ≤ i < 6558` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6550 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6550 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6558 ≤ i < 6566` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6558 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6558 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6566 ≤ i < 6574` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6566 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6566 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6574 ≤ i < 6582` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6574 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6574 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6582 ≤ i < 6590` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6582 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6582 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6590 ≤ i < 6598` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6590 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6590 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6598 ≤ i < 6606` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6598 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6598 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6606 ≤ i < 6614` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6606 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6606 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6614 ≤ i < 6622` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6614 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6614 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6622 ≤ i < 6630` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6622 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6622 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6630 ≤ i < 6638` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6630 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6630 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6638 ≤ i < 6646` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6638 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6638 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6646 ≤ i < 6654` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6646 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6646 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6654 ≤ i < 6662` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6654 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6654 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6662 ≤ i < 6670` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6662 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6662 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6670 ≤ i < 6678` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6670 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6670 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6678 ≤ i < 6686` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6678 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6678 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6686 ≤ i < 6694` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6686 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6686 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6694 ≤ i < 6702` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6694 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6694 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6702 ≤ i < 6710` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6702 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6702 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6710 ≤ i < 6718` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6710 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6710 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6718 ≤ i < 6726` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6718 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6718 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6726 ≤ i < 6734` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6726 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6726 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6734 ≤ i < 6742` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6734 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6734 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6742 ≤ i < 6750` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6742 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6742 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6750 ≤ i < 6758` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6750 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6750 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6758 ≤ i < 6766` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6758 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6758 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6766 ≤ i < 6774` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6766 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6766 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6774 ≤ i < 6777` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6774 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6774 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6526 ≤ i < 6777` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block6526 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6526 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6526 16 := rangeAll_append eigenWeights_range6526 eigenWeights_range6534
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6542 16 := rangeAll_append eigenWeights_range6542 eigenWeights_range6550
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6526 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6558 16 := rangeAll_append eigenWeights_range6558 eigenWeights_range6566
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6574 16 := rangeAll_append eigenWeights_range6574 eigenWeights_range6582
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6558 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6526 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6590 16 := rangeAll_append eigenWeights_range6590 eigenWeights_range6598
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6606 16 := rangeAll_append eigenWeights_range6606 eigenWeights_range6614
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6590 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6622 16 := rangeAll_append eigenWeights_range6622 eigenWeights_range6630
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6638 16 := rangeAll_append eigenWeights_range6638 eigenWeights_range6646
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6622 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6590 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6526 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6654 16 := rangeAll_append eigenWeights_range6654 eigenWeights_range6662
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6670 16 := rangeAll_append eigenWeights_range6670 eigenWeights_range6678
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6654 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6686 16 := rangeAll_append eigenWeights_range6686 eigenWeights_range6694
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6702 16 := rangeAll_append eigenWeights_range6702 eigenWeights_range6710
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6686 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6654 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6718 16 := rangeAll_append eigenWeights_range6718 eigenWeights_range6726
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6734 16 := rangeAll_append eigenWeights_range6734 eigenWeights_range6742
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6718 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6750 16 := rangeAll_append eigenWeights_range6750 eigenWeights_range6758
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6766 11 := rangeAll_append eigenWeights_range6766 eigenWeights_range6774
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6750 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6718 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6654 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6526 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
