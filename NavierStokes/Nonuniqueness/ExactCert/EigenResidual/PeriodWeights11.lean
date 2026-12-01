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
# The enclosures of the weights of the period rule are checked, nodes 2761 to 3011

## Motivation

Are the stored pairs of the nodes 2761 to 3011 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range2761` (one example): the nodes `2761` to `2768`.
* `eigenWeights_range2769` (one example): the nodes `2769` to `2776`.
* `eigenWeights_range2777` (one example): the nodes `2777` to `2784`.
* `eigenWeights_range2785` (one example): the nodes `2785` to `2792`.
* `eigenWeights_range2793` (one example): the nodes `2793` to `2800`.
* `eigenWeights_range2801` (one example): the nodes `2801` to `2808`.
* `eigenWeights_range2809` (one example): the nodes `2809` to `2816`.
* `eigenWeights_range2817` (one example): the nodes `2817` to `2824`.
* `eigenWeights_range2825` (one example): the nodes `2825` to `2832`.
* `eigenWeights_range2833` (one example): the nodes `2833` to `2840`.
* `eigenWeights_range2841` (one example): the nodes `2841` to `2848`.
* `eigenWeights_range2849` (one example): the nodes `2849` to `2856`.
* `eigenWeights_range2857` (one example): the nodes `2857` to `2864`.
* `eigenWeights_range2865` (one example): the nodes `2865` to `2872`.
* `eigenWeights_range2873` (one example): the nodes `2873` to `2880`.
* `eigenWeights_range2881` (one example): the nodes `2881` to `2888`.
* `eigenWeights_range2889` (one example): the nodes `2889` to `2896`.
* `eigenWeights_range2897` (one example): the nodes `2897` to `2904`.
* `eigenWeights_range2905` (one example): the nodes `2905` to `2912`.
* `eigenWeights_range2913` (one example): the nodes `2913` to `2920`.
* `eigenWeights_range2921` (one example): the nodes `2921` to `2928`.
* `eigenWeights_range2929` (one example): the nodes `2929` to `2936`.
* `eigenWeights_range2937` (one example): the nodes `2937` to `2944`.
* `eigenWeights_range2945` (one example): the nodes `2945` to `2952`.
* `eigenWeights_range2953` (one example): the nodes `2953` to `2960`.
* `eigenWeights_range2961` (one example): the nodes `2961` to `2968`.
* `eigenWeights_range2969` (one example): the nodes `2969` to `2976`.
* `eigenWeights_range2977` (one example): the nodes `2977` to `2984`.
* `eigenWeights_range2985` (one example): the nodes `2985` to `2992`.
* `eigenWeights_range2993` (one example): the nodes `2993` to `3000`.
* `eigenWeights_range3001` (one example): the nodes `3001` to `3008`.
* `eigenWeights_range3009` (one example): the nodes `3009` to `3011`.
* `eigenWeights_block2761` (one example): the nodes `2761` to `3011` together.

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

/-- The stored pairs of the nodes `2761 ≤ i < 2769` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2761 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2761 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2769 ≤ i < 2777` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2769 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2769 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2777 ≤ i < 2785` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2777 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2777 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2785 ≤ i < 2793` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2785 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2785 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2793 ≤ i < 2801` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2793 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2793 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2801 ≤ i < 2809` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2801 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2801 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2809 ≤ i < 2817` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2809 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2809 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2817 ≤ i < 2825` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2817 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2817 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2825 ≤ i < 2833` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2825 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2825 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2833 ≤ i < 2841` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2833 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2833 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2841 ≤ i < 2849` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2841 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2841 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2849 ≤ i < 2857` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2849 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2849 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2857 ≤ i < 2865` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2857 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2857 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2865 ≤ i < 2873` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2865 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2865 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2873 ≤ i < 2881` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2873 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2873 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2881 ≤ i < 2889` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2881 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2881 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2889 ≤ i < 2897` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2889 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2889 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2897 ≤ i < 2905` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2897 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2897 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2905 ≤ i < 2913` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2905 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2905 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2913 ≤ i < 2921` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2913 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2913 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2921 ≤ i < 2929` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2921 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2921 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2929 ≤ i < 2937` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2929 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2929 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2937 ≤ i < 2945` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2937 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2937 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2945 ≤ i < 2953` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2945 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2945 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2953 ≤ i < 2961` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2953 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2953 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2961 ≤ i < 2969` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2961 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2961 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2969 ≤ i < 2977` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2969 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2969 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2977 ≤ i < 2985` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2977 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2977 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2985 ≤ i < 2993` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2985 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2985 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2993 ≤ i < 3001` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range2993 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2993 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3001 ≤ i < 3009` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3001 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3001 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3009 ≤ i < 3012` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3009 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3009 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `2761 ≤ i < 3012` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block2761 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 2761 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2761 16 := rangeAll_append eigenWeights_range2761 eigenWeights_range2769
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2777 16 := rangeAll_append eigenWeights_range2777 eigenWeights_range2785
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2761 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2793 16 := rangeAll_append eigenWeights_range2793 eigenWeights_range2801
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2809 16 := rangeAll_append eigenWeights_range2809 eigenWeights_range2817
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2793 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2761 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2825 16 := rangeAll_append eigenWeights_range2825 eigenWeights_range2833
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2841 16 := rangeAll_append eigenWeights_range2841 eigenWeights_range2849
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2825 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2857 16 := rangeAll_append eigenWeights_range2857 eigenWeights_range2865
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2873 16 := rangeAll_append eigenWeights_range2873 eigenWeights_range2881
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2857 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2825 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2761 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2889 16 := rangeAll_append eigenWeights_range2889 eigenWeights_range2897
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2905 16 := rangeAll_append eigenWeights_range2905 eigenWeights_range2913
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2889 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2921 16 := rangeAll_append eigenWeights_range2921 eigenWeights_range2929
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2937 16 := rangeAll_append eigenWeights_range2937 eigenWeights_range2945
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2921 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2889 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2953 16 := rangeAll_append eigenWeights_range2953 eigenWeights_range2961
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2969 16 := rangeAll_append eigenWeights_range2969 eigenWeights_range2977
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2953 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2985 16 := rangeAll_append eigenWeights_range2985 eigenWeights_range2993
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3001 11 := rangeAll_append eigenWeights_range3001 eigenWeights_range3009
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2985 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2953 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2889 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2761 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
