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
# The enclosures of the weights of the period rule are checked, nodes 5773 to 6023

## Motivation

Are the stored pairs of the nodes 5773 to 6023 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range5773` (one example): the nodes `5773` to `5780`.
* `eigenWeights_range5781` (one example): the nodes `5781` to `5788`.
* `eigenWeights_range5789` (one example): the nodes `5789` to `5796`.
* `eigenWeights_range5797` (one example): the nodes `5797` to `5804`.
* `eigenWeights_range5805` (one example): the nodes `5805` to `5812`.
* `eigenWeights_range5813` (one example): the nodes `5813` to `5820`.
* `eigenWeights_range5821` (one example): the nodes `5821` to `5828`.
* `eigenWeights_range5829` (one example): the nodes `5829` to `5836`.
* `eigenWeights_range5837` (one example): the nodes `5837` to `5844`.
* `eigenWeights_range5845` (one example): the nodes `5845` to `5852`.
* `eigenWeights_range5853` (one example): the nodes `5853` to `5860`.
* `eigenWeights_range5861` (one example): the nodes `5861` to `5868`.
* `eigenWeights_range5869` (one example): the nodes `5869` to `5876`.
* `eigenWeights_range5877` (one example): the nodes `5877` to `5884`.
* `eigenWeights_range5885` (one example): the nodes `5885` to `5892`.
* `eigenWeights_range5893` (one example): the nodes `5893` to `5900`.
* `eigenWeights_range5901` (one example): the nodes `5901` to `5908`.
* `eigenWeights_range5909` (one example): the nodes `5909` to `5916`.
* `eigenWeights_range5917` (one example): the nodes `5917` to `5924`.
* `eigenWeights_range5925` (one example): the nodes `5925` to `5932`.
* `eigenWeights_range5933` (one example): the nodes `5933` to `5940`.
* `eigenWeights_range5941` (one example): the nodes `5941` to `5948`.
* `eigenWeights_range5949` (one example): the nodes `5949` to `5956`.
* `eigenWeights_range5957` (one example): the nodes `5957` to `5964`.
* `eigenWeights_range5965` (one example): the nodes `5965` to `5972`.
* `eigenWeights_range5973` (one example): the nodes `5973` to `5980`.
* `eigenWeights_range5981` (one example): the nodes `5981` to `5988`.
* `eigenWeights_range5989` (one example): the nodes `5989` to `5996`.
* `eigenWeights_range5997` (one example): the nodes `5997` to `6004`.
* `eigenWeights_range6005` (one example): the nodes `6005` to `6012`.
* `eigenWeights_range6013` (one example): the nodes `6013` to `6020`.
* `eigenWeights_range6021` (one example): the nodes `6021` to `6023`.
* `eigenWeights_block5773` (one example): the nodes `5773` to `6023` together.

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

/-- The stored pairs of the nodes `5773 ≤ i < 5781` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5773 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5773 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5781 ≤ i < 5789` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5781 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5781 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5789 ≤ i < 5797` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5789 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5789 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5797 ≤ i < 5805` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5797 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5797 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5805 ≤ i < 5813` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5805 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5805 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5813 ≤ i < 5821` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5813 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5813 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5821 ≤ i < 5829` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5821 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5821 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5829 ≤ i < 5837` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5829 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5829 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5837 ≤ i < 5845` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5837 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5837 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5845 ≤ i < 5853` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5845 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5845 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5853 ≤ i < 5861` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5853 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5853 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5861 ≤ i < 5869` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5861 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5861 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5869 ≤ i < 5877` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5869 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5869 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5877 ≤ i < 5885` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5877 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5877 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5885 ≤ i < 5893` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5885 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5885 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5893 ≤ i < 5901` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5893 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5893 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5901 ≤ i < 5909` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5901 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5901 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5909 ≤ i < 5917` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5909 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5909 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5917 ≤ i < 5925` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5917 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5917 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5925 ≤ i < 5933` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5925 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5925 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5933 ≤ i < 5941` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5933 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5933 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5941 ≤ i < 5949` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5941 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5941 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5949 ≤ i < 5957` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5949 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5949 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5957 ≤ i < 5965` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5957 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5957 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5965 ≤ i < 5973` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5965 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5965 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5973 ≤ i < 5981` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5973 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5973 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5981 ≤ i < 5989` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5981 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5981 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5989 ≤ i < 5997` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5989 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5989 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5997 ≤ i < 6005` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5997 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5997 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6005 ≤ i < 6013` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6005 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6005 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6013 ≤ i < 6021` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6013 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6013 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6021 ≤ i < 6024` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6021 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6021 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5773 ≤ i < 6024` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block5773 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5773 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5773 16 := rangeAll_append eigenWeights_range5773 eigenWeights_range5781
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5789 16 := rangeAll_append eigenWeights_range5789 eigenWeights_range5797
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5773 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5805 16 := rangeAll_append eigenWeights_range5805 eigenWeights_range5813
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5821 16 := rangeAll_append eigenWeights_range5821 eigenWeights_range5829
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5805 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5773 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5837 16 := rangeAll_append eigenWeights_range5837 eigenWeights_range5845
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5853 16 := rangeAll_append eigenWeights_range5853 eigenWeights_range5861
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5837 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5869 16 := rangeAll_append eigenWeights_range5869 eigenWeights_range5877
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5885 16 := rangeAll_append eigenWeights_range5885 eigenWeights_range5893
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5869 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5837 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5773 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5901 16 := rangeAll_append eigenWeights_range5901 eigenWeights_range5909
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5917 16 := rangeAll_append eigenWeights_range5917 eigenWeights_range5925
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5901 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5933 16 := rangeAll_append eigenWeights_range5933 eigenWeights_range5941
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5949 16 := rangeAll_append eigenWeights_range5949 eigenWeights_range5957
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5933 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5901 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5965 16 := rangeAll_append eigenWeights_range5965 eigenWeights_range5973
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5981 16 := rangeAll_append eigenWeights_range5981 eigenWeights_range5989
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5965 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5997 16 := rangeAll_append eigenWeights_range5997 eigenWeights_range6005
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6013 11 := rangeAll_append eigenWeights_range6013 eigenWeights_range6021
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5997 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5965 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5901 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5773 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
