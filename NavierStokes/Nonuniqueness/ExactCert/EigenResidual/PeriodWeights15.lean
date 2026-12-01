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
# The enclosures of the weights of the period rule are checked, nodes 3765 to 4015

## Motivation

Are the stored pairs of the nodes 3765 to 4015 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range3765` (one example): the nodes `3765` to `3772`.
* `eigenWeights_range3773` (one example): the nodes `3773` to `3780`.
* `eigenWeights_range3781` (one example): the nodes `3781` to `3788`.
* `eigenWeights_range3789` (one example): the nodes `3789` to `3796`.
* `eigenWeights_range3797` (one example): the nodes `3797` to `3804`.
* `eigenWeights_range3805` (one example): the nodes `3805` to `3812`.
* `eigenWeights_range3813` (one example): the nodes `3813` to `3820`.
* `eigenWeights_range3821` (one example): the nodes `3821` to `3828`.
* `eigenWeights_range3829` (one example): the nodes `3829` to `3836`.
* `eigenWeights_range3837` (one example): the nodes `3837` to `3844`.
* `eigenWeights_range3845` (one example): the nodes `3845` to `3852`.
* `eigenWeights_range3853` (one example): the nodes `3853` to `3860`.
* `eigenWeights_range3861` (one example): the nodes `3861` to `3868`.
* `eigenWeights_range3869` (one example): the nodes `3869` to `3876`.
* `eigenWeights_range3877` (one example): the nodes `3877` to `3884`.
* `eigenWeights_range3885` (one example): the nodes `3885` to `3892`.
* `eigenWeights_range3893` (one example): the nodes `3893` to `3900`.
* `eigenWeights_range3901` (one example): the nodes `3901` to `3908`.
* `eigenWeights_range3909` (one example): the nodes `3909` to `3916`.
* `eigenWeights_range3917` (one example): the nodes `3917` to `3924`.
* `eigenWeights_range3925` (one example): the nodes `3925` to `3932`.
* `eigenWeights_range3933` (one example): the nodes `3933` to `3940`.
* `eigenWeights_range3941` (one example): the nodes `3941` to `3948`.
* `eigenWeights_range3949` (one example): the nodes `3949` to `3956`.
* `eigenWeights_range3957` (one example): the nodes `3957` to `3964`.
* `eigenWeights_range3965` (one example): the nodes `3965` to `3972`.
* `eigenWeights_range3973` (one example): the nodes `3973` to `3980`.
* `eigenWeights_range3981` (one example): the nodes `3981` to `3988`.
* `eigenWeights_range3989` (one example): the nodes `3989` to `3996`.
* `eigenWeights_range3997` (one example): the nodes `3997` to `4004`.
* `eigenWeights_range4005` (one example): the nodes `4005` to `4012`.
* `eigenWeights_range4013` (one example): the nodes `4013` to `4015`.
* `eigenWeights_block3765` (one example): the nodes `3765` to `4015` together.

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

/-- The stored pairs of the nodes `3765 ≤ i < 3773` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3765 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3765 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3773 ≤ i < 3781` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3773 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3773 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3781 ≤ i < 3789` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3781 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3781 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3789 ≤ i < 3797` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3789 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3789 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3797 ≤ i < 3805` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3797 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3797 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3805 ≤ i < 3813` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3805 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3805 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3813 ≤ i < 3821` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3813 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3813 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3821 ≤ i < 3829` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3821 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3821 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3829 ≤ i < 3837` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3829 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3829 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3837 ≤ i < 3845` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3837 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3837 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3845 ≤ i < 3853` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3845 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3845 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3853 ≤ i < 3861` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3853 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3853 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3861 ≤ i < 3869` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3861 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3861 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3869 ≤ i < 3877` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3869 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3869 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3877 ≤ i < 3885` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3877 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3877 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3885 ≤ i < 3893` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3885 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3885 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3893 ≤ i < 3901` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3893 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3893 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3901 ≤ i < 3909` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3901 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3901 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3909 ≤ i < 3917` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3909 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3909 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3917 ≤ i < 3925` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3917 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3917 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3925 ≤ i < 3933` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3925 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3925 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3933 ≤ i < 3941` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3933 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3933 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3941 ≤ i < 3949` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3941 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3941 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3949 ≤ i < 3957` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3949 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3949 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3957 ≤ i < 3965` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3957 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3957 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3965 ≤ i < 3973` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3965 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3965 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3973 ≤ i < 3981` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3973 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3973 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3981 ≤ i < 3989` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3981 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3981 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3989 ≤ i < 3997` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3989 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3989 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3997 ≤ i < 4005` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range3997 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3997 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4005 ≤ i < 4013` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4005 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4005 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4013 ≤ i < 4016` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4013 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4013 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `3765 ≤ i < 4016` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block3765 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 3765 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3765 16 := rangeAll_append eigenWeights_range3765 eigenWeights_range3773
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3781 16 := rangeAll_append eigenWeights_range3781 eigenWeights_range3789
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3765 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3797 16 := rangeAll_append eigenWeights_range3797 eigenWeights_range3805
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3813 16 := rangeAll_append eigenWeights_range3813 eigenWeights_range3821
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3797 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3765 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3829 16 := rangeAll_append eigenWeights_range3829 eigenWeights_range3837
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3845 16 := rangeAll_append eigenWeights_range3845 eigenWeights_range3853
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3829 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3861 16 := rangeAll_append eigenWeights_range3861 eigenWeights_range3869
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3877 16 := rangeAll_append eigenWeights_range3877 eigenWeights_range3885
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3861 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3829 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3765 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3893 16 := rangeAll_append eigenWeights_range3893 eigenWeights_range3901
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3909 16 := rangeAll_append eigenWeights_range3909 eigenWeights_range3917
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3893 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3925 16 := rangeAll_append eigenWeights_range3925 eigenWeights_range3933
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3941 16 := rangeAll_append eigenWeights_range3941 eigenWeights_range3949
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3925 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3893 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3957 16 := rangeAll_append eigenWeights_range3957 eigenWeights_range3965
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3973 16 := rangeAll_append eigenWeights_range3973 eigenWeights_range3981
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3957 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3989 16 := rangeAll_append eigenWeights_range3989 eigenWeights_range3997
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4005 11 := rangeAll_append eigenWeights_range4005 eigenWeights_range4013
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3989 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3957 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3893 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3765 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
