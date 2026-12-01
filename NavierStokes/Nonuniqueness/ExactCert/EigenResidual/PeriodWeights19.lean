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
# The enclosures of the weights of the period rule are checked, nodes 4769 to 5019

## Motivation

Are the stored pairs of the nodes 4769 to 5019 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range4769` (one example): the nodes `4769` to `4776`.
* `eigenWeights_range4777` (one example): the nodes `4777` to `4784`.
* `eigenWeights_range4785` (one example): the nodes `4785` to `4792`.
* `eigenWeights_range4793` (one example): the nodes `4793` to `4800`.
* `eigenWeights_range4801` (one example): the nodes `4801` to `4808`.
* `eigenWeights_range4809` (one example): the nodes `4809` to `4816`.
* `eigenWeights_range4817` (one example): the nodes `4817` to `4824`.
* `eigenWeights_range4825` (one example): the nodes `4825` to `4832`.
* `eigenWeights_range4833` (one example): the nodes `4833` to `4840`.
* `eigenWeights_range4841` (one example): the nodes `4841` to `4848`.
* `eigenWeights_range4849` (one example): the nodes `4849` to `4856`.
* `eigenWeights_range4857` (one example): the nodes `4857` to `4864`.
* `eigenWeights_range4865` (one example): the nodes `4865` to `4872`.
* `eigenWeights_range4873` (one example): the nodes `4873` to `4880`.
* `eigenWeights_range4881` (one example): the nodes `4881` to `4888`.
* `eigenWeights_range4889` (one example): the nodes `4889` to `4896`.
* `eigenWeights_range4897` (one example): the nodes `4897` to `4904`.
* `eigenWeights_range4905` (one example): the nodes `4905` to `4912`.
* `eigenWeights_range4913` (one example): the nodes `4913` to `4920`.
* `eigenWeights_range4921` (one example): the nodes `4921` to `4928`.
* `eigenWeights_range4929` (one example): the nodes `4929` to `4936`.
* `eigenWeights_range4937` (one example): the nodes `4937` to `4944`.
* `eigenWeights_range4945` (one example): the nodes `4945` to `4952`.
* `eigenWeights_range4953` (one example): the nodes `4953` to `4960`.
* `eigenWeights_range4961` (one example): the nodes `4961` to `4968`.
* `eigenWeights_range4969` (one example): the nodes `4969` to `4976`.
* `eigenWeights_range4977` (one example): the nodes `4977` to `4984`.
* `eigenWeights_range4985` (one example): the nodes `4985` to `4992`.
* `eigenWeights_range4993` (one example): the nodes `4993` to `5000`.
* `eigenWeights_range5001` (one example): the nodes `5001` to `5008`.
* `eigenWeights_range5009` (one example): the nodes `5009` to `5016`.
* `eigenWeights_range5017` (one example): the nodes `5017` to `5019`.
* `eigenWeights_block4769` (one example): the nodes `4769` to `5019` together.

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

/-- The stored pairs of the nodes `4769 ≤ i < 4777` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4769 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4769 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4777 ≤ i < 4785` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4777 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4777 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4785 ≤ i < 4793` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4785 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4785 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4793 ≤ i < 4801` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4793 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4793 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4801 ≤ i < 4809` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4801 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4801 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4809 ≤ i < 4817` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4809 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4809 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4817 ≤ i < 4825` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4817 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4817 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4825 ≤ i < 4833` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4825 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4825 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4833 ≤ i < 4841` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4833 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4833 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4841 ≤ i < 4849` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4841 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4841 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4849 ≤ i < 4857` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4849 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4849 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4857 ≤ i < 4865` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4857 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4857 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4865 ≤ i < 4873` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4865 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4865 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4873 ≤ i < 4881` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4873 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4873 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4881 ≤ i < 4889` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4881 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4881 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4889 ≤ i < 4897` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4889 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4889 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4897 ≤ i < 4905` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4897 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4897 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4905 ≤ i < 4913` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4905 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4905 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4913 ≤ i < 4921` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4913 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4913 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4921 ≤ i < 4929` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4921 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4921 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4929 ≤ i < 4937` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4929 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4929 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4937 ≤ i < 4945` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4937 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4937 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4945 ≤ i < 4953` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4945 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4945 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4953 ≤ i < 4961` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4953 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4953 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4961 ≤ i < 4969` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4961 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4961 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4969 ≤ i < 4977` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4969 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4969 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4977 ≤ i < 4985` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4977 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4977 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4985 ≤ i < 4993` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4985 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4985 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4993 ≤ i < 5001` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4993 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4993 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5001 ≤ i < 5009` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5001 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5001 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5009 ≤ i < 5017` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5009 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5009 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `5017 ≤ i < 5020` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range5017 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 5017 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4769 ≤ i < 5020` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block4769 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4769 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4769 16 := rangeAll_append eigenWeights_range4769 eigenWeights_range4777
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4785 16 := rangeAll_append eigenWeights_range4785 eigenWeights_range4793
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4769 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4801 16 := rangeAll_append eigenWeights_range4801 eigenWeights_range4809
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4817 16 := rangeAll_append eigenWeights_range4817 eigenWeights_range4825
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4801 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4769 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4833 16 := rangeAll_append eigenWeights_range4833 eigenWeights_range4841
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4849 16 := rangeAll_append eigenWeights_range4849 eigenWeights_range4857
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4833 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4865 16 := rangeAll_append eigenWeights_range4865 eigenWeights_range4873
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4881 16 := rangeAll_append eigenWeights_range4881 eigenWeights_range4889
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4865 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4833 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4769 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4897 16 := rangeAll_append eigenWeights_range4897 eigenWeights_range4905
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4913 16 := rangeAll_append eigenWeights_range4913 eigenWeights_range4921
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4897 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4929 16 := rangeAll_append eigenWeights_range4929 eigenWeights_range4937
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4945 16 := rangeAll_append eigenWeights_range4945 eigenWeights_range4953
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4929 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4897 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4961 16 := rangeAll_append eigenWeights_range4961 eigenWeights_range4969
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4977 16 := rangeAll_append eigenWeights_range4977 eigenWeights_range4985
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4961 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4993 16 := rangeAll_append eigenWeights_range4993 eigenWeights_range5001
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5009 11 := rangeAll_append eigenWeights_range5009 eigenWeights_range5017
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4993 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4961 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4897 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4769 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
