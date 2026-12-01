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
# The enclosures of the weights of the period rule are checked, nodes 4267 to 4517

## Motivation

Are the stored pairs of the nodes 4267 to 4517 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range4267` (one example): the nodes `4267` to `4274`.
* `eigenWeights_range4275` (one example): the nodes `4275` to `4282`.
* `eigenWeights_range4283` (one example): the nodes `4283` to `4290`.
* `eigenWeights_range4291` (one example): the nodes `4291` to `4298`.
* `eigenWeights_range4299` (one example): the nodes `4299` to `4306`.
* `eigenWeights_range4307` (one example): the nodes `4307` to `4314`.
* `eigenWeights_range4315` (one example): the nodes `4315` to `4322`.
* `eigenWeights_range4323` (one example): the nodes `4323` to `4330`.
* `eigenWeights_range4331` (one example): the nodes `4331` to `4338`.
* `eigenWeights_range4339` (one example): the nodes `4339` to `4346`.
* `eigenWeights_range4347` (one example): the nodes `4347` to `4354`.
* `eigenWeights_range4355` (one example): the nodes `4355` to `4362`.
* `eigenWeights_range4363` (one example): the nodes `4363` to `4370`.
* `eigenWeights_range4371` (one example): the nodes `4371` to `4378`.
* `eigenWeights_range4379` (one example): the nodes `4379` to `4386`.
* `eigenWeights_range4387` (one example): the nodes `4387` to `4394`.
* `eigenWeights_range4395` (one example): the nodes `4395` to `4402`.
* `eigenWeights_range4403` (one example): the nodes `4403` to `4410`.
* `eigenWeights_range4411` (one example): the nodes `4411` to `4418`.
* `eigenWeights_range4419` (one example): the nodes `4419` to `4426`.
* `eigenWeights_range4427` (one example): the nodes `4427` to `4434`.
* `eigenWeights_range4435` (one example): the nodes `4435` to `4442`.
* `eigenWeights_range4443` (one example): the nodes `4443` to `4450`.
* `eigenWeights_range4451` (one example): the nodes `4451` to `4458`.
* `eigenWeights_range4459` (one example): the nodes `4459` to `4466`.
* `eigenWeights_range4467` (one example): the nodes `4467` to `4474`.
* `eigenWeights_range4475` (one example): the nodes `4475` to `4482`.
* `eigenWeights_range4483` (one example): the nodes `4483` to `4490`.
* `eigenWeights_range4491` (one example): the nodes `4491` to `4498`.
* `eigenWeights_range4499` (one example): the nodes `4499` to `4506`.
* `eigenWeights_range4507` (one example): the nodes `4507` to `4514`.
* `eigenWeights_range4515` (one example): the nodes `4515` to `4517`.
* `eigenWeights_block4267` (one example): the nodes `4267` to `4517` together.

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

/-- The stored pairs of the nodes `4267 ≤ i < 4275` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4267 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4267 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4275 ≤ i < 4283` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4275 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4275 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4283 ≤ i < 4291` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4283 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4283 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4291 ≤ i < 4299` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4291 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4291 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4299 ≤ i < 4307` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4299 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4299 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4307 ≤ i < 4315` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4307 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4307 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4315 ≤ i < 4323` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4315 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4315 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4323 ≤ i < 4331` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4323 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4323 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4331 ≤ i < 4339` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4331 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4331 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4339 ≤ i < 4347` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4339 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4339 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4347 ≤ i < 4355` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4347 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4347 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4355 ≤ i < 4363` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4355 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4355 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4363 ≤ i < 4371` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4363 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4363 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4371 ≤ i < 4379` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4371 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4371 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4379 ≤ i < 4387` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4379 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4379 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4387 ≤ i < 4395` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4387 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4387 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4395 ≤ i < 4403` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4395 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4395 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4403 ≤ i < 4411` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4403 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4403 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4411 ≤ i < 4419` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4411 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4411 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4419 ≤ i < 4427` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4419 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4419 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4427 ≤ i < 4435` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4427 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4427 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4435 ≤ i < 4443` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4435 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4435 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4443 ≤ i < 4451` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4443 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4443 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4451 ≤ i < 4459` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4451 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4451 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4459 ≤ i < 4467` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4459 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4459 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4467 ≤ i < 4475` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4467 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4467 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4475 ≤ i < 4483` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4475 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4475 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4483 ≤ i < 4491` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4483 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4483 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4491 ≤ i < 4499` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4491 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4491 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4499 ≤ i < 4507` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4499 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4499 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4507 ≤ i < 4515` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4507 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4507 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4515 ≤ i < 4518` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4515 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4515 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4267 ≤ i < 4518` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block4267 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4267 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4267 16 := rangeAll_append eigenWeights_range4267 eigenWeights_range4275
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4283 16 := rangeAll_append eigenWeights_range4283 eigenWeights_range4291
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4267 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4299 16 := rangeAll_append eigenWeights_range4299 eigenWeights_range4307
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4315 16 := rangeAll_append eigenWeights_range4315 eigenWeights_range4323
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4299 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4267 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4331 16 := rangeAll_append eigenWeights_range4331 eigenWeights_range4339
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4347 16 := rangeAll_append eigenWeights_range4347 eigenWeights_range4355
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4331 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4363 16 := rangeAll_append eigenWeights_range4363 eigenWeights_range4371
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4379 16 := rangeAll_append eigenWeights_range4379 eigenWeights_range4387
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4363 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4331 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4267 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4395 16 := rangeAll_append eigenWeights_range4395 eigenWeights_range4403
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4411 16 := rangeAll_append eigenWeights_range4411 eigenWeights_range4419
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4395 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4427 16 := rangeAll_append eigenWeights_range4427 eigenWeights_range4435
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4443 16 := rangeAll_append eigenWeights_range4443 eigenWeights_range4451
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4427 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4395 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4459 16 := rangeAll_append eigenWeights_range4459 eigenWeights_range4467
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4475 16 := rangeAll_append eigenWeights_range4475 eigenWeights_range4483
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4459 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4491 16 := rangeAll_append eigenWeights_range4491 eigenWeights_range4499
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4507 11 := rangeAll_append eigenWeights_range4507 eigenWeights_range4515
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4491 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4459 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4395 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4267 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
