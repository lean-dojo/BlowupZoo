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
# The enclosures of the weights of the period rule are checked, nodes 4016 to 4266

## Motivation

Are the stored pairs of the nodes 4016 to 4266 the two ends of the enclosures of their weights?

## The idea

Yes. For each node the kernel evaluates `periodWeightUpper` and `periodWeightLower` from the table
of mesh 2008, two sums of 4016 terms with rounded quotients, and compares the four numbers with the
stored ones. A declaration has a budget of kernel steps, so one declaration tests 8 nodes, each node
in a kernel statement of its own (`cega [fast, batch := 1]`), which also frees the table shifts of a
node before the next.

## Main results

* `eigenWeights_range4016` (one example): the nodes `4016` to `4023`.
* `eigenWeights_range4024` (one example): the nodes `4024` to `4031`.
* `eigenWeights_range4032` (one example): the nodes `4032` to `4039`.
* `eigenWeights_range4040` (one example): the nodes `4040` to `4047`.
* `eigenWeights_range4048` (one example): the nodes `4048` to `4055`.
* `eigenWeights_range4056` (one example): the nodes `4056` to `4063`.
* `eigenWeights_range4064` (one example): the nodes `4064` to `4071`.
* `eigenWeights_range4072` (one example): the nodes `4072` to `4079`.
* `eigenWeights_range4080` (one example): the nodes `4080` to `4087`.
* `eigenWeights_range4088` (one example): the nodes `4088` to `4095`.
* `eigenWeights_range4096` (one example): the nodes `4096` to `4103`.
* `eigenWeights_range4104` (one example): the nodes `4104` to `4111`.
* `eigenWeights_range4112` (one example): the nodes `4112` to `4119`.
* `eigenWeights_range4120` (one example): the nodes `4120` to `4127`.
* `eigenWeights_range4128` (one example): the nodes `4128` to `4135`.
* `eigenWeights_range4136` (one example): the nodes `4136` to `4143`.
* `eigenWeights_range4144` (one example): the nodes `4144` to `4151`.
* `eigenWeights_range4152` (one example): the nodes `4152` to `4159`.
* `eigenWeights_range4160` (one example): the nodes `4160` to `4167`.
* `eigenWeights_range4168` (one example): the nodes `4168` to `4175`.
* `eigenWeights_range4176` (one example): the nodes `4176` to `4183`.
* `eigenWeights_range4184` (one example): the nodes `4184` to `4191`.
* `eigenWeights_range4192` (one example): the nodes `4192` to `4199`.
* `eigenWeights_range4200` (one example): the nodes `4200` to `4207`.
* `eigenWeights_range4208` (one example): the nodes `4208` to `4215`.
* `eigenWeights_range4216` (one example): the nodes `4216` to `4223`.
* `eigenWeights_range4224` (one example): the nodes `4224` to `4231`.
* `eigenWeights_range4232` (one example): the nodes `4232` to `4239`.
* `eigenWeights_range4240` (one example): the nodes `4240` to `4247`.
* `eigenWeights_range4248` (one example): the nodes `4248` to `4255`.
* `eigenWeights_range4256` (one example): the nodes `4256` to `4263`.
* `eigenWeights_range4264` (one example): the nodes `4264` to `4266`.
* `eigenWeights_block4016` (one example): the nodes `4016` to `4266` together.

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

/-- The stored pairs of the nodes `4016 ≤ i < 4024` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4016 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4016 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4024 ≤ i < 4032` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4024 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4024 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4032 ≤ i < 4040` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4032 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4032 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4040 ≤ i < 4048` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4040 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4040 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4048 ≤ i < 4056` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4048 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4048 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4056 ≤ i < 4064` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4056 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4056 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4064 ≤ i < 4072` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4064 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4064 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4072 ≤ i < 4080` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4072 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4072 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4080 ≤ i < 4088` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4080 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4080 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4088 ≤ i < 4096` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4088 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4088 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4096 ≤ i < 4104` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4096 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4096 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4104 ≤ i < 4112` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4104 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4104 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4112 ≤ i < 4120` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4112 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4112 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4120 ≤ i < 4128` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4120 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4120 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4128 ≤ i < 4136` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4128 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4128 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4136 ≤ i < 4144` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4136 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4136 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4144 ≤ i < 4152` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4144 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4144 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4152 ≤ i < 4160` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4152 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4152 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4160 ≤ i < 4168` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4160 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4160 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4168 ≤ i < 4176` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4168 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4168 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4176 ≤ i < 4184` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4176 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4176 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4184 ≤ i < 4192` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4184 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4184 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4192 ≤ i < 4200` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4192 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4192 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4200 ≤ i < 4208` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4200 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4200 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4208 ≤ i < 4216` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4208 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4208 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4216 ≤ i < 4224` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4216 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4216 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4224 ≤ i < 4232` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4224 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4224 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4232 ≤ i < 4240` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4232 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4232 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4240 ≤ i < 4248` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4240 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4240 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4248 ≤ i < 4256` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4248 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4248 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4256 ≤ i < 4264` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4256 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4256 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4264 ≤ i < 4267` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_range4264 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4264 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored pairs of the nodes `4016 ≤ i < 4267` are the two ends of the enclosures of their
weights. -/
theorem eigenWeights_block4016 :
    RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true) 4016 251 := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4016 16 := rangeAll_append eigenWeights_range4016 eigenWeights_range4024
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4032 16 := rangeAll_append eigenWeights_range4032 eigenWeights_range4040
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4016 32 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4048 16 := rangeAll_append eigenWeights_range4048 eigenWeights_range4056
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4064 16 := rangeAll_append eigenWeights_range4064 eigenWeights_range4072
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4048 32 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4016 64 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4080 16 := rangeAll_append eigenWeights_range4080 eigenWeights_range4088
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4096 16 := rangeAll_append eigenWeights_range4096 eigenWeights_range4104
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4080 32 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4112 16 := rangeAll_append eigenWeights_range4112 eigenWeights_range4120
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4128 16 := rangeAll_append eigenWeights_range4128 eigenWeights_range4136
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4112 32 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4080 64 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4016 128 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4144 16 := rangeAll_append eigenWeights_range4144 eigenWeights_range4152
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4160 16 := rangeAll_append eigenWeights_range4160 eigenWeights_range4168
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4144 32 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4176 16 := rangeAll_append eigenWeights_range4176 eigenWeights_range4184
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4192 16 := rangeAll_append eigenWeights_range4192 eigenWeights_range4200
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4176 32 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4144 64 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4208 16 := rangeAll_append eigenWeights_range4208 eigenWeights_range4216
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4224 16 := rangeAll_append eigenWeights_range4224 eigenWeights_range4232
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4208 32 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4240 16 := rangeAll_append eigenWeights_range4240 eigenWeights_range4248
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4256 11 := rangeAll_append eigenWeights_range4256 eigenWeights_range4264
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4240 27 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4208 59 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4144 123 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4016 251 := rangeAll_append h14 h29
  exact h30

end NavierStokes.Nonuniqueness.Exact.EigenResidual
