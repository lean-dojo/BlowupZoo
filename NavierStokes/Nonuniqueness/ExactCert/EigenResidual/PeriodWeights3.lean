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
# The enclosures of the weights of the period rule are checked, nodes 753 to 1003

## Motivation

Are the stored pairs of the nodes 753 to 1003 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range753` (one example): the nodes `753` to `760`.
* `eigenWeights_range761` (one example): the nodes `761` to `768`.
* `eigenWeights_range769` (one example): the nodes `769` to `776`.
* `eigenWeights_range777` (one example): the nodes `777` to `784`.
* `eigenWeights_range785` (one example): the nodes `785` to `792`.
* `eigenWeights_range793` (one example): the nodes `793` to `800`.
* `eigenWeights_range801` (one example): the nodes `801` to `808`.
* `eigenWeights_range809` (one example): the nodes `809` to `816`.
* `eigenWeights_range817` (one example): the nodes `817` to `824`.
* `eigenWeights_range825` (one example): the nodes `825` to `832`.
* `eigenWeights_range833` (one example): the nodes `833` to `840`.
* `eigenWeights_range841` (one example): the nodes `841` to `848`.
* `eigenWeights_range849` (one example): the nodes `849` to `856`.
* `eigenWeights_range857` (one example): the nodes `857` to `864`.
* `eigenWeights_range865` (one example): the nodes `865` to `872`.
* `eigenWeights_range873` (one example): the nodes `873` to `880`.
* `eigenWeights_range881` (one example): the nodes `881` to `888`.
* `eigenWeights_range889` (one example): the nodes `889` to `896`.
* `eigenWeights_range897` (one example): the nodes `897` to `904`.
* `eigenWeights_range905` (one example): the nodes `905` to `912`.
* `eigenWeights_range913` (one example): the nodes `913` to `920`.
* `eigenWeights_range921` (one example): the nodes `921` to `928`.
* `eigenWeights_range929` (one example): the nodes `929` to `936`.
* `eigenWeights_range937` (one example): the nodes `937` to `944`.
* `eigenWeights_range945` (one example): the nodes `945` to `952`.
* `eigenWeights_range953` (one example): the nodes `953` to `960`.
* `eigenWeights_range961` (one example): the nodes `961` to `968`.
* `eigenWeights_range969` (one example): the nodes `969` to `976`.
* `eigenWeights_range977` (one example): the nodes `977` to `984`.
* `eigenWeights_range985` (one example): the nodes `985` to `992`.
* `eigenWeights_range993` (one example): the nodes `993` to `1000`.
* `eigenWeights_range1001` (one example): the nodes `1001` to `1003`.
* `eigenWeights_block753` (one example): the nodes `753` to `1003` together.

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

/-- The stored pairs of the nodes `753 ≤ i < 761` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range753 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 753 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `761 ≤ i < 769` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range761 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 761 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `769 ≤ i < 777` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range769 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 769 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `777 ≤ i < 785` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range777 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 777 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `785 ≤ i < 793` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range785 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 785 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `793 ≤ i < 801` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range793 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 793 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `801 ≤ i < 809` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range801 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 801 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `809 ≤ i < 817` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range809 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 809 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `817 ≤ i < 825` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range817 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 817 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `825 ≤ i < 833` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range825 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 825 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `833 ≤ i < 841` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range833 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 833 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `841 ≤ i < 849` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range841 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 841 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `849 ≤ i < 857` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range849 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 849 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `857 ≤ i < 865` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range857 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 857 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `865 ≤ i < 873` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range865 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 865 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `873 ≤ i < 881` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range873 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 873 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `881 ≤ i < 889` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range881 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 881 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `889 ≤ i < 897` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range889 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 889 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `897 ≤ i < 905` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range897 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 897 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `905 ≤ i < 913` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range905 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 905 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `913 ≤ i < 921` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range913 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 913 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `921 ≤ i < 929` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range921 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 921 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `929 ≤ i < 937` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range929 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 929 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `937 ≤ i < 945` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range937 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 937 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `945 ≤ i < 953` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range945 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 945 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `953 ≤ i < 961` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range953 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 953 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `961 ≤ i < 969` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range961 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 961 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `969 ≤ i < 977` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range969 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 969 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `977 ≤ i < 985` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range977 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 977 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `985 ≤ i < 993` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range985 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 985 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `993 ≤ i < 1001` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range993 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 993 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `1001 ≤ i < 1004` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range1001 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 1001 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `753 ≤ i < 1004` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block753 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 753 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      753 16 := rangeAll_append eigenWeights_range753 eigenWeights_range761
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      769 16 := rangeAll_append eigenWeights_range769 eigenWeights_range777
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      753 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      785 16 := rangeAll_append eigenWeights_range785 eigenWeights_range793
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      801 16 := rangeAll_append eigenWeights_range801 eigenWeights_range809
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      785 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      753 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      817 16 := rangeAll_append eigenWeights_range817 eigenWeights_range825
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      833 16 := rangeAll_append eigenWeights_range833 eigenWeights_range841
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      817 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      849 16 := rangeAll_append eigenWeights_range849 eigenWeights_range857
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      865 16 := rangeAll_append eigenWeights_range865 eigenWeights_range873
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      849 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      817 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      753 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      881 16 := rangeAll_append eigenWeights_range881 eigenWeights_range889
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      897 16 := rangeAll_append eigenWeights_range897 eigenWeights_range905
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      881 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      913 16 := rangeAll_append eigenWeights_range913 eigenWeights_range921
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      929 16 := rangeAll_append eigenWeights_range929 eigenWeights_range937
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      913 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      881 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      945 16 := rangeAll_append eigenWeights_range945 eigenWeights_range953
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      961 16 := rangeAll_append eigenWeights_range961 eigenWeights_range969
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      945 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      977 16 := rangeAll_append eigenWeights_range977 eigenWeights_range985
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      993 11 := rangeAll_append eigenWeights_range993 eigenWeights_range1001
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      977 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      945 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      881 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      753 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
