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
# The enclosures of the weights of the period rule are checked, nodes 6777 to 7027

## Motivation

Are the stored pairs of the nodes 6777 to 7027 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range6777` (one example): the nodes `6777` to `6784`.
* `eigenWeights_range6785` (one example): the nodes `6785` to `6792`.
* `eigenWeights_range6793` (one example): the nodes `6793` to `6800`.
* `eigenWeights_range6801` (one example): the nodes `6801` to `6808`.
* `eigenWeights_range6809` (one example): the nodes `6809` to `6816`.
* `eigenWeights_range6817` (one example): the nodes `6817` to `6824`.
* `eigenWeights_range6825` (one example): the nodes `6825` to `6832`.
* `eigenWeights_range6833` (one example): the nodes `6833` to `6840`.
* `eigenWeights_range6841` (one example): the nodes `6841` to `6848`.
* `eigenWeights_range6849` (one example): the nodes `6849` to `6856`.
* `eigenWeights_range6857` (one example): the nodes `6857` to `6864`.
* `eigenWeights_range6865` (one example): the nodes `6865` to `6872`.
* `eigenWeights_range6873` (one example): the nodes `6873` to `6880`.
* `eigenWeights_range6881` (one example): the nodes `6881` to `6888`.
* `eigenWeights_range6889` (one example): the nodes `6889` to `6896`.
* `eigenWeights_range6897` (one example): the nodes `6897` to `6904`.
* `eigenWeights_range6905` (one example): the nodes `6905` to `6912`.
* `eigenWeights_range6913` (one example): the nodes `6913` to `6920`.
* `eigenWeights_range6921` (one example): the nodes `6921` to `6928`.
* `eigenWeights_range6929` (one example): the nodes `6929` to `6936`.
* `eigenWeights_range6937` (one example): the nodes `6937` to `6944`.
* `eigenWeights_range6945` (one example): the nodes `6945` to `6952`.
* `eigenWeights_range6953` (one example): the nodes `6953` to `6960`.
* `eigenWeights_range6961` (one example): the nodes `6961` to `6968`.
* `eigenWeights_range6969` (one example): the nodes `6969` to `6976`.
* `eigenWeights_range6977` (one example): the nodes `6977` to `6984`.
* `eigenWeights_range6985` (one example): the nodes `6985` to `6992`.
* `eigenWeights_range6993` (one example): the nodes `6993` to `7000`.
* `eigenWeights_range7001` (one example): the nodes `7001` to `7008`.
* `eigenWeights_range7009` (one example): the nodes `7009` to `7016`.
* `eigenWeights_range7017` (one example): the nodes `7017` to `7024`.
* `eigenWeights_range7025` (one example): the nodes `7025` to `7027`.
* `eigenWeights_block6777` (one example): the nodes `6777` to `7027` together.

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

/-- The stored pairs of the nodes `6777 ≤ i < 6785` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6777 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6777 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6785 ≤ i < 6793` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6785 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6785 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6793 ≤ i < 6801` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6793 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6793 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6801 ≤ i < 6809` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6801 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6801 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6809 ≤ i < 6817` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6809 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6809 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6817 ≤ i < 6825` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6817 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6817 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6825 ≤ i < 6833` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6825 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6825 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6833 ≤ i < 6841` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6833 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6833 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6841 ≤ i < 6849` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6841 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6841 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6849 ≤ i < 6857` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6849 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6849 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6857 ≤ i < 6865` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6857 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6857 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6865 ≤ i < 6873` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6865 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6865 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6873 ≤ i < 6881` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6873 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6873 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6881 ≤ i < 6889` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6881 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6881 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6889 ≤ i < 6897` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6889 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6889 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6897 ≤ i < 6905` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6897 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6897 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6905 ≤ i < 6913` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6905 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6905 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6913 ≤ i < 6921` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6913 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6913 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6921 ≤ i < 6929` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6921 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6921 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6929 ≤ i < 6937` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6929 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6929 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6937 ≤ i < 6945` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6937 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6937 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6945 ≤ i < 6953` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6945 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6945 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6953 ≤ i < 6961` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6953 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6953 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6961 ≤ i < 6969` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6961 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6961 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6969 ≤ i < 6977` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6969 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6969 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6977 ≤ i < 6985` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6977 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6977 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6985 ≤ i < 6993` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6985 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6985 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6993 ≤ i < 7001` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range6993 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6993 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7001 ≤ i < 7009` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7001 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7001 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7009 ≤ i < 7017` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7009 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7009 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7017 ≤ i < 7025` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7017 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7017 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `7025 ≤ i < 7028` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range7025 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 7025 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `6777 ≤ i < 7028` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block6777 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 6777 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6777 16 := rangeAll_append eigenWeights_range6777 eigenWeights_range6785
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6793 16 := rangeAll_append eigenWeights_range6793 eigenWeights_range6801
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6777 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6809 16 := rangeAll_append eigenWeights_range6809 eigenWeights_range6817
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6825 16 := rangeAll_append eigenWeights_range6825 eigenWeights_range6833
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6809 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6777 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6841 16 := rangeAll_append eigenWeights_range6841 eigenWeights_range6849
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6857 16 := rangeAll_append eigenWeights_range6857 eigenWeights_range6865
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6841 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6873 16 := rangeAll_append eigenWeights_range6873 eigenWeights_range6881
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6889 16 := rangeAll_append eigenWeights_range6889 eigenWeights_range6897
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6873 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6841 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6777 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6905 16 := rangeAll_append eigenWeights_range6905 eigenWeights_range6913
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6921 16 := rangeAll_append eigenWeights_range6921 eigenWeights_range6929
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6905 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6937 16 := rangeAll_append eigenWeights_range6937 eigenWeights_range6945
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6953 16 := rangeAll_append eigenWeights_range6953 eigenWeights_range6961
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6937 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6905 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6969 16 := rangeAll_append eigenWeights_range6969 eigenWeights_range6977
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6985 16 := rangeAll_append eigenWeights_range6985 eigenWeights_range6993
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6969 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7001 16 := rangeAll_append eigenWeights_range7001 eigenWeights_range7009
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7017 11 := rangeAll_append eigenWeights_range7017 eigenWeights_range7025
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7001 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6969 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6905 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6777 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
