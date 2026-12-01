/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRow
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRow -- shake: keep

/-!
# The stored sawtooth word sums are checked, points 4016 to 5019

## Motivation

Are the stored numbers of the points 4016 to 5019 the sawtooth word sums of these points?

## The idea

Yes. For each point the kernel evaluates `sawtoothWordSum` from the table of the mesh `2008`, a
sum of 4016 rounded quotients, and compares it with the stored number. One declaration tests
8 points, each point in a kernel statement of its own (`cega [fast, batch := 1]`).

## Main results

* `sawtoothRow_range4016` (one example): the points `4016` to `4023`.
* `sawtoothRow_range4024` (one example): the points `4024` to `4031`.
* `sawtoothRow_range4032` (one example): the points `4032` to `4039`.
* `sawtoothRow_range4040` (one example): the points `4040` to `4047`.
* `sawtoothRow_range4048` (one example): the points `4048` to `4055`.
* `sawtoothRow_range4056` (one example): the points `4056` to `4063`.
* `sawtoothRow_range4064` (one example): the points `4064` to `4071`.
* `sawtoothRow_range4072` (one example): the points `4072` to `4079`.
* `sawtoothRow_range4080` (one example): the points `4080` to `4087`.
* `sawtoothRow_range4088` (one example): the points `4088` to `4095`.
* `sawtoothRow_range4096` (one example): the points `4096` to `4103`.
* `sawtoothRow_range4104` (one example): the points `4104` to `4111`.
* `sawtoothRow_range4112` (one example): the points `4112` to `4119`.
* `sawtoothRow_range4120` (one example): the points `4120` to `4127`.
* `sawtoothRow_range4128` (one example): the points `4128` to `4135`.
* `sawtoothRow_range4136` (one example): the points `4136` to `4143`.
* `sawtoothRow_range4144` (one example): the points `4144` to `4151`.
* `sawtoothRow_range4152` (one example): the points `4152` to `4159`.
* `sawtoothRow_range4160` (one example): the points `4160` to `4167`.
* `sawtoothRow_range4168` (one example): the points `4168` to `4175`.
* `sawtoothRow_range4176` (one example): the points `4176` to `4183`.
* `sawtoothRow_range4184` (one example): the points `4184` to `4191`.
* `sawtoothRow_range4192` (one example): the points `4192` to `4199`.
* `sawtoothRow_range4200` (one example): the points `4200` to `4207`.
* `sawtoothRow_range4208` (one example): the points `4208` to `4215`.
* `sawtoothRow_range4216` (one example): the points `4216` to `4223`.
* `sawtoothRow_range4224` (one example): the points `4224` to `4231`.
* `sawtoothRow_range4232` (one example): the points `4232` to `4239`.
* `sawtoothRow_range4240` (one example): the points `4240` to `4247`.
* `sawtoothRow_range4248` (one example): the points `4248` to `4255`.
* `sawtoothRow_range4256` (one example): the points `4256` to `4263`.
* `sawtoothRow_range4264` (one example): the points `4264` to `4271`.
* `sawtoothRow_range4272` (one example): the points `4272` to `4279`.
* `sawtoothRow_range4280` (one example): the points `4280` to `4287`.
* `sawtoothRow_range4288` (one example): the points `4288` to `4295`.
* `sawtoothRow_range4296` (one example): the points `4296` to `4303`.
* `sawtoothRow_range4304` (one example): the points `4304` to `4311`.
* `sawtoothRow_range4312` (one example): the points `4312` to `4319`.
* `sawtoothRow_range4320` (one example): the points `4320` to `4327`.
* `sawtoothRow_range4328` (one example): the points `4328` to `4335`.
* `sawtoothRow_range4336` (one example): the points `4336` to `4343`.
* `sawtoothRow_range4344` (one example): the points `4344` to `4351`.
* `sawtoothRow_range4352` (one example): the points `4352` to `4359`.
* `sawtoothRow_range4360` (one example): the points `4360` to `4367`.
* `sawtoothRow_range4368` (one example): the points `4368` to `4375`.
* `sawtoothRow_range4376` (one example): the points `4376` to `4383`.
* `sawtoothRow_range4384` (one example): the points `4384` to `4391`.
* `sawtoothRow_range4392` (one example): the points `4392` to `4399`.
* `sawtoothRow_range4400` (one example): the points `4400` to `4407`.
* `sawtoothRow_range4408` (one example): the points `4408` to `4415`.
* `sawtoothRow_range4416` (one example): the points `4416` to `4423`.
* `sawtoothRow_range4424` (one example): the points `4424` to `4431`.
* `sawtoothRow_range4432` (one example): the points `4432` to `4439`.
* `sawtoothRow_range4440` (one example): the points `4440` to `4447`.
* `sawtoothRow_range4448` (one example): the points `4448` to `4455`.
* `sawtoothRow_range4456` (one example): the points `4456` to `4463`.
* `sawtoothRow_range4464` (one example): the points `4464` to `4471`.
* `sawtoothRow_range4472` (one example): the points `4472` to `4479`.
* `sawtoothRow_range4480` (one example): the points `4480` to `4487`.
* `sawtoothRow_range4488` (one example): the points `4488` to `4495`.
* `sawtoothRow_range4496` (one example): the points `4496` to `4503`.
* `sawtoothRow_range4504` (one example): the points `4504` to `4511`.
* `sawtoothRow_range4512` (one example): the points `4512` to `4519`.
* `sawtoothRow_range4520` (one example): the points `4520` to `4527`.
* `sawtoothRow_range4528` (one example): the points `4528` to `4535`.
* `sawtoothRow_range4536` (one example): the points `4536` to `4543`.
* `sawtoothRow_range4544` (one example): the points `4544` to `4551`.
* `sawtoothRow_range4552` (one example): the points `4552` to `4559`.
* `sawtoothRow_range4560` (one example): the points `4560` to `4567`.
* `sawtoothRow_range4568` (one example): the points `4568` to `4575`.
* `sawtoothRow_range4576` (one example): the points `4576` to `4583`.
* `sawtoothRow_range4584` (one example): the points `4584` to `4591`.
* `sawtoothRow_range4592` (one example): the points `4592` to `4599`.
* `sawtoothRow_range4600` (one example): the points `4600` to `4607`.
* `sawtoothRow_range4608` (one example): the points `4608` to `4615`.
* `sawtoothRow_range4616` (one example): the points `4616` to `4623`.
* `sawtoothRow_range4624` (one example): the points `4624` to `4631`.
* `sawtoothRow_range4632` (one example): the points `4632` to `4639`.
* `sawtoothRow_range4640` (one example): the points `4640` to `4647`.
* `sawtoothRow_range4648` (one example): the points `4648` to `4655`.
* `sawtoothRow_range4656` (one example): the points `4656` to `4663`.
* `sawtoothRow_range4664` (one example): the points `4664` to `4671`.
* `sawtoothRow_range4672` (one example): the points `4672` to `4679`.
* `sawtoothRow_range4680` (one example): the points `4680` to `4687`.
* `sawtoothRow_range4688` (one example): the points `4688` to `4695`.
* `sawtoothRow_range4696` (one example): the points `4696` to `4703`.
* `sawtoothRow_range4704` (one example): the points `4704` to `4711`.
* `sawtoothRow_range4712` (one example): the points `4712` to `4719`.
* `sawtoothRow_range4720` (one example): the points `4720` to `4727`.
* `sawtoothRow_range4728` (one example): the points `4728` to `4735`.
* `sawtoothRow_range4736` (one example): the points `4736` to `4743`.
* `sawtoothRow_range4744` (one example): the points `4744` to `4751`.
* `sawtoothRow_range4752` (one example): the points `4752` to `4759`.
* `sawtoothRow_range4760` (one example): the points `4760` to `4767`.
* `sawtoothRow_range4768` (one example): the points `4768` to `4775`.
* `sawtoothRow_range4776` (one example): the points `4776` to `4783`.
* `sawtoothRow_range4784` (one example): the points `4784` to `4791`.
* `sawtoothRow_range4792` (one example): the points `4792` to `4799`.
* `sawtoothRow_range4800` (one example): the points `4800` to `4807`.
* `sawtoothRow_range4808` (one example): the points `4808` to `4815`.
* `sawtoothRow_range4816` (one example): the points `4816` to `4823`.
* `sawtoothRow_range4824` (one example): the points `4824` to `4831`.
* `sawtoothRow_range4832` (one example): the points `4832` to `4839`.
* `sawtoothRow_range4840` (one example): the points `4840` to `4847`.
* `sawtoothRow_range4848` (one example): the points `4848` to `4855`.
* `sawtoothRow_range4856` (one example): the points `4856` to `4863`.
* `sawtoothRow_range4864` (one example): the points `4864` to `4871`.
* `sawtoothRow_range4872` (one example): the points `4872` to `4879`.
* `sawtoothRow_range4880` (one example): the points `4880` to `4887`.
* `sawtoothRow_range4888` (one example): the points `4888` to `4895`.
* `sawtoothRow_range4896` (one example): the points `4896` to `4903`.
* `sawtoothRow_range4904` (one example): the points `4904` to `4911`.
* `sawtoothRow_range4912` (one example): the points `4912` to `4919`.
* `sawtoothRow_range4920` (one example): the points `4920` to `4927`.
* `sawtoothRow_range4928` (one example): the points `4928` to `4935`.
* `sawtoothRow_range4936` (one example): the points `4936` to `4943`.
* `sawtoothRow_range4944` (one example): the points `4944` to `4951`.
* `sawtoothRow_range4952` (one example): the points `4952` to `4959`.
* `sawtoothRow_range4960` (one example): the points `4960` to `4967`.
* `sawtoothRow_range4968` (one example): the points `4968` to `4975`.
* `sawtoothRow_range4976` (one example): the points `4976` to `4983`.
* `sawtoothRow_range4984` (one example): the points `4984` to `4991`.
* `sawtoothRow_range4992` (one example): the points `4992` to `4999`.
* `sawtoothRow_range5000` (one example): the points `5000` to `5007`.
* `sawtoothRow_range5008` (one example): the points `5008` to `5015`.
* `sawtoothRow_range5016` (one example): the points `5016` to `5019`.
* `sawtoothRow_block4` (one example): the points `4016` to `5019` together.

## Relations

`sawtoothRowTest` (`SawtoothRow.lean`), `sawtoothTest` (`SawtoothPrograms.lean`);
`SawtoothAll.lean` joins the blocks. The weights of the quarter period are tested the same way
(`ExactCert/EigenResidual/PeriodWeights0.lean`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-sawtooth-rows.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored numbers of the points `4016 ≤ m < 4024` are their sawtooth word sums. -/
theorem sawtoothRow_range4016 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4016 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4024 ≤ m < 4032` are their sawtooth word sums. -/
theorem sawtoothRow_range4024 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4024 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4032 ≤ m < 4040` are their sawtooth word sums. -/
theorem sawtoothRow_range4032 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4032 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4040 ≤ m < 4048` are their sawtooth word sums. -/
theorem sawtoothRow_range4040 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4040 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4048 ≤ m < 4056` are their sawtooth word sums. -/
theorem sawtoothRow_range4048 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4048 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4056 ≤ m < 4064` are their sawtooth word sums. -/
theorem sawtoothRow_range4056 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4056 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4064 ≤ m < 4072` are their sawtooth word sums. -/
theorem sawtoothRow_range4064 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4064 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4072 ≤ m < 4080` are their sawtooth word sums. -/
theorem sawtoothRow_range4072 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4072 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4080 ≤ m < 4088` are their sawtooth word sums. -/
theorem sawtoothRow_range4080 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4080 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4088 ≤ m < 4096` are their sawtooth word sums. -/
theorem sawtoothRow_range4088 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4088 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4096 ≤ m < 4104` are their sawtooth word sums. -/
theorem sawtoothRow_range4096 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4096 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4104 ≤ m < 4112` are their sawtooth word sums. -/
theorem sawtoothRow_range4104 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4104 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4112 ≤ m < 4120` are their sawtooth word sums. -/
theorem sawtoothRow_range4112 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4112 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4120 ≤ m < 4128` are their sawtooth word sums. -/
theorem sawtoothRow_range4120 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4120 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4128 ≤ m < 4136` are their sawtooth word sums. -/
theorem sawtoothRow_range4128 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4128 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4136 ≤ m < 4144` are their sawtooth word sums. -/
theorem sawtoothRow_range4136 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4136 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4144 ≤ m < 4152` are their sawtooth word sums. -/
theorem sawtoothRow_range4144 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4144 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4152 ≤ m < 4160` are their sawtooth word sums. -/
theorem sawtoothRow_range4152 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4152 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4160 ≤ m < 4168` are their sawtooth word sums. -/
theorem sawtoothRow_range4160 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4160 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4168 ≤ m < 4176` are their sawtooth word sums. -/
theorem sawtoothRow_range4168 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4168 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4176 ≤ m < 4184` are their sawtooth word sums. -/
theorem sawtoothRow_range4176 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4176 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4184 ≤ m < 4192` are their sawtooth word sums. -/
theorem sawtoothRow_range4184 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4184 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4192 ≤ m < 4200` are their sawtooth word sums. -/
theorem sawtoothRow_range4192 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4192 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4200 ≤ m < 4208` are their sawtooth word sums. -/
theorem sawtoothRow_range4200 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4200 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4208 ≤ m < 4216` are their sawtooth word sums. -/
theorem sawtoothRow_range4208 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4208 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4216 ≤ m < 4224` are their sawtooth word sums. -/
theorem sawtoothRow_range4216 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4216 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4224 ≤ m < 4232` are their sawtooth word sums. -/
theorem sawtoothRow_range4224 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4224 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4232 ≤ m < 4240` are their sawtooth word sums. -/
theorem sawtoothRow_range4232 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4232 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4240 ≤ m < 4248` are their sawtooth word sums. -/
theorem sawtoothRow_range4240 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4240 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4248 ≤ m < 4256` are their sawtooth word sums. -/
theorem sawtoothRow_range4248 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4248 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4256 ≤ m < 4264` are their sawtooth word sums. -/
theorem sawtoothRow_range4256 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4256 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4264 ≤ m < 4272` are their sawtooth word sums. -/
theorem sawtoothRow_range4264 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4264 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4272 ≤ m < 4280` are their sawtooth word sums. -/
theorem sawtoothRow_range4272 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4272 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4280 ≤ m < 4288` are their sawtooth word sums. -/
theorem sawtoothRow_range4280 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4280 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4288 ≤ m < 4296` are their sawtooth word sums. -/
theorem sawtoothRow_range4288 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4288 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4296 ≤ m < 4304` are their sawtooth word sums. -/
theorem sawtoothRow_range4296 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4296 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4304 ≤ m < 4312` are their sawtooth word sums. -/
theorem sawtoothRow_range4304 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4304 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4312 ≤ m < 4320` are their sawtooth word sums. -/
theorem sawtoothRow_range4312 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4312 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4320 ≤ m < 4328` are their sawtooth word sums. -/
theorem sawtoothRow_range4320 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4320 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4328 ≤ m < 4336` are their sawtooth word sums. -/
theorem sawtoothRow_range4328 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4328 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4336 ≤ m < 4344` are their sawtooth word sums. -/
theorem sawtoothRow_range4336 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4336 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4344 ≤ m < 4352` are their sawtooth word sums. -/
theorem sawtoothRow_range4344 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4344 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4352 ≤ m < 4360` are their sawtooth word sums. -/
theorem sawtoothRow_range4352 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4352 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4360 ≤ m < 4368` are their sawtooth word sums. -/
theorem sawtoothRow_range4360 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4360 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4368 ≤ m < 4376` are their sawtooth word sums. -/
theorem sawtoothRow_range4368 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4368 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4376 ≤ m < 4384` are their sawtooth word sums. -/
theorem sawtoothRow_range4376 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4376 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4384 ≤ m < 4392` are their sawtooth word sums. -/
theorem sawtoothRow_range4384 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4384 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4392 ≤ m < 4400` are their sawtooth word sums. -/
theorem sawtoothRow_range4392 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4392 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4400 ≤ m < 4408` are their sawtooth word sums. -/
theorem sawtoothRow_range4400 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4400 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4408 ≤ m < 4416` are their sawtooth word sums. -/
theorem sawtoothRow_range4408 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4408 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4416 ≤ m < 4424` are their sawtooth word sums. -/
theorem sawtoothRow_range4416 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4416 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4424 ≤ m < 4432` are their sawtooth word sums. -/
theorem sawtoothRow_range4424 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4424 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4432 ≤ m < 4440` are their sawtooth word sums. -/
theorem sawtoothRow_range4432 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4432 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4440 ≤ m < 4448` are their sawtooth word sums. -/
theorem sawtoothRow_range4440 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4440 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4448 ≤ m < 4456` are their sawtooth word sums. -/
theorem sawtoothRow_range4448 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4448 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4456 ≤ m < 4464` are their sawtooth word sums. -/
theorem sawtoothRow_range4456 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4456 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4464 ≤ m < 4472` are their sawtooth word sums. -/
theorem sawtoothRow_range4464 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4464 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4472 ≤ m < 4480` are their sawtooth word sums. -/
theorem sawtoothRow_range4472 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4472 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4480 ≤ m < 4488` are their sawtooth word sums. -/
theorem sawtoothRow_range4480 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4480 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4488 ≤ m < 4496` are their sawtooth word sums. -/
theorem sawtoothRow_range4488 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4488 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4496 ≤ m < 4504` are their sawtooth word sums. -/
theorem sawtoothRow_range4496 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4496 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4504 ≤ m < 4512` are their sawtooth word sums. -/
theorem sawtoothRow_range4504 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4504 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4512 ≤ m < 4520` are their sawtooth word sums. -/
theorem sawtoothRow_range4512 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4512 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4520 ≤ m < 4528` are their sawtooth word sums. -/
theorem sawtoothRow_range4520 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4520 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4528 ≤ m < 4536` are their sawtooth word sums. -/
theorem sawtoothRow_range4528 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4528 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4536 ≤ m < 4544` are their sawtooth word sums. -/
theorem sawtoothRow_range4536 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4536 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4544 ≤ m < 4552` are their sawtooth word sums. -/
theorem sawtoothRow_range4544 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4544 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4552 ≤ m < 4560` are their sawtooth word sums. -/
theorem sawtoothRow_range4552 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4552 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4560 ≤ m < 4568` are their sawtooth word sums. -/
theorem sawtoothRow_range4560 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4560 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4568 ≤ m < 4576` are their sawtooth word sums. -/
theorem sawtoothRow_range4568 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4568 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4576 ≤ m < 4584` are their sawtooth word sums. -/
theorem sawtoothRow_range4576 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4576 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4584 ≤ m < 4592` are their sawtooth word sums. -/
theorem sawtoothRow_range4584 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4584 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4592 ≤ m < 4600` are their sawtooth word sums. -/
theorem sawtoothRow_range4592 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4592 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4600 ≤ m < 4608` are their sawtooth word sums. -/
theorem sawtoothRow_range4600 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4600 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4608 ≤ m < 4616` are their sawtooth word sums. -/
theorem sawtoothRow_range4608 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4608 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4616 ≤ m < 4624` are their sawtooth word sums. -/
theorem sawtoothRow_range4616 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4616 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4624 ≤ m < 4632` are their sawtooth word sums. -/
theorem sawtoothRow_range4624 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4624 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4632 ≤ m < 4640` are their sawtooth word sums. -/
theorem sawtoothRow_range4632 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4632 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4640 ≤ m < 4648` are their sawtooth word sums. -/
theorem sawtoothRow_range4640 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4640 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4648 ≤ m < 4656` are their sawtooth word sums. -/
theorem sawtoothRow_range4648 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4648 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4656 ≤ m < 4664` are their sawtooth word sums. -/
theorem sawtoothRow_range4656 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4656 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4664 ≤ m < 4672` are their sawtooth word sums. -/
theorem sawtoothRow_range4664 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4664 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4672 ≤ m < 4680` are their sawtooth word sums. -/
theorem sawtoothRow_range4672 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4672 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4680 ≤ m < 4688` are their sawtooth word sums. -/
theorem sawtoothRow_range4680 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4680 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4688 ≤ m < 4696` are their sawtooth word sums. -/
theorem sawtoothRow_range4688 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4688 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4696 ≤ m < 4704` are their sawtooth word sums. -/
theorem sawtoothRow_range4696 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4696 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4704 ≤ m < 4712` are their sawtooth word sums. -/
theorem sawtoothRow_range4704 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4704 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4712 ≤ m < 4720` are their sawtooth word sums. -/
theorem sawtoothRow_range4712 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4712 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4720 ≤ m < 4728` are their sawtooth word sums. -/
theorem sawtoothRow_range4720 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4720 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4728 ≤ m < 4736` are their sawtooth word sums. -/
theorem sawtoothRow_range4728 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4728 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4736 ≤ m < 4744` are their sawtooth word sums. -/
theorem sawtoothRow_range4736 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4736 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4744 ≤ m < 4752` are their sawtooth word sums. -/
theorem sawtoothRow_range4744 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4744 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4752 ≤ m < 4760` are their sawtooth word sums. -/
theorem sawtoothRow_range4752 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4752 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4760 ≤ m < 4768` are their sawtooth word sums. -/
theorem sawtoothRow_range4760 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4760 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4768 ≤ m < 4776` are their sawtooth word sums. -/
theorem sawtoothRow_range4768 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4768 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4776 ≤ m < 4784` are their sawtooth word sums. -/
theorem sawtoothRow_range4776 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4776 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4784 ≤ m < 4792` are their sawtooth word sums. -/
theorem sawtoothRow_range4784 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4784 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4792 ≤ m < 4800` are their sawtooth word sums. -/
theorem sawtoothRow_range4792 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4792 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4800 ≤ m < 4808` are their sawtooth word sums. -/
theorem sawtoothRow_range4800 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4800 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4808 ≤ m < 4816` are their sawtooth word sums. -/
theorem sawtoothRow_range4808 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4808 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4816 ≤ m < 4824` are their sawtooth word sums. -/
theorem sawtoothRow_range4816 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4816 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4824 ≤ m < 4832` are their sawtooth word sums. -/
theorem sawtoothRow_range4824 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4824 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4832 ≤ m < 4840` are their sawtooth word sums. -/
theorem sawtoothRow_range4832 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4832 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4840 ≤ m < 4848` are their sawtooth word sums. -/
theorem sawtoothRow_range4840 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4840 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4848 ≤ m < 4856` are their sawtooth word sums. -/
theorem sawtoothRow_range4848 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4848 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4856 ≤ m < 4864` are their sawtooth word sums. -/
theorem sawtoothRow_range4856 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4856 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4864 ≤ m < 4872` are their sawtooth word sums. -/
theorem sawtoothRow_range4864 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4864 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4872 ≤ m < 4880` are their sawtooth word sums. -/
theorem sawtoothRow_range4872 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4872 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4880 ≤ m < 4888` are their sawtooth word sums. -/
theorem sawtoothRow_range4880 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4880 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4888 ≤ m < 4896` are their sawtooth word sums. -/
theorem sawtoothRow_range4888 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4888 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4896 ≤ m < 4904` are their sawtooth word sums. -/
theorem sawtoothRow_range4896 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4896 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4904 ≤ m < 4912` are their sawtooth word sums. -/
theorem sawtoothRow_range4904 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4904 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4912 ≤ m < 4920` are their sawtooth word sums. -/
theorem sawtoothRow_range4912 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4912 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4920 ≤ m < 4928` are their sawtooth word sums. -/
theorem sawtoothRow_range4920 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4920 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4928 ≤ m < 4936` are their sawtooth word sums. -/
theorem sawtoothRow_range4928 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4928 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4936 ≤ m < 4944` are their sawtooth word sums. -/
theorem sawtoothRow_range4936 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4936 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4944 ≤ m < 4952` are their sawtooth word sums. -/
theorem sawtoothRow_range4944 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4944 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4952 ≤ m < 4960` are their sawtooth word sums. -/
theorem sawtoothRow_range4952 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4952 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4960 ≤ m < 4968` are their sawtooth word sums. -/
theorem sawtoothRow_range4960 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4960 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4968 ≤ m < 4976` are their sawtooth word sums. -/
theorem sawtoothRow_range4968 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4968 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4976 ≤ m < 4984` are their sawtooth word sums. -/
theorem sawtoothRow_range4976 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4976 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4984 ≤ m < 4992` are their sawtooth word sums. -/
theorem sawtoothRow_range4984 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4984 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4992 ≤ m < 5000` are their sawtooth word sums. -/
theorem sawtoothRow_range4992 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4992 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5000 ≤ m < 5008` are their sawtooth word sums. -/
theorem sawtoothRow_range5000 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5000 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5008 ≤ m < 5016` are their sawtooth word sums. -/
theorem sawtoothRow_range5008 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5008 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5016 ≤ m < 5020` are their sawtooth word sums. -/
theorem sawtoothRow_range5016 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5016 4 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4016 ≤ m < 5020` are their sawtooth word sums. -/
theorem sawtoothRow_block4 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4016 1004 := by
  have h0 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4016 16 := rangeAll_append sawtoothRow_range4016 sawtoothRow_range4024
  have h1 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4032 16 := rangeAll_append sawtoothRow_range4032 sawtoothRow_range4040
  have h2 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4048 16 := rangeAll_append sawtoothRow_range4048 sawtoothRow_range4056
  have h3 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4064 16 := rangeAll_append sawtoothRow_range4064 sawtoothRow_range4072
  have h4 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4080 16 := rangeAll_append sawtoothRow_range4080 sawtoothRow_range4088
  have h5 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4096 16 := rangeAll_append sawtoothRow_range4096 sawtoothRow_range4104
  have h6 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4112 16 := rangeAll_append sawtoothRow_range4112 sawtoothRow_range4120
  have h7 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4128 16 := rangeAll_append sawtoothRow_range4128 sawtoothRow_range4136
  have h8 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4144 16 := rangeAll_append sawtoothRow_range4144 sawtoothRow_range4152
  have h9 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4160 16 := rangeAll_append sawtoothRow_range4160 sawtoothRow_range4168
  have h10 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4176 16 := rangeAll_append sawtoothRow_range4176 sawtoothRow_range4184
  have h11 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4192 16 := rangeAll_append sawtoothRow_range4192 sawtoothRow_range4200
  have h12 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4208 16 := rangeAll_append sawtoothRow_range4208 sawtoothRow_range4216
  have h13 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4224 16 := rangeAll_append sawtoothRow_range4224 sawtoothRow_range4232
  have h14 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4240 16 := rangeAll_append sawtoothRow_range4240 sawtoothRow_range4248
  have h15 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4256 16 := rangeAll_append sawtoothRow_range4256 sawtoothRow_range4264
  have h16 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4272 16 := rangeAll_append sawtoothRow_range4272 sawtoothRow_range4280
  have h17 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4288 16 := rangeAll_append sawtoothRow_range4288 sawtoothRow_range4296
  have h18 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4304 16 := rangeAll_append sawtoothRow_range4304 sawtoothRow_range4312
  have h19 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4320 16 := rangeAll_append sawtoothRow_range4320 sawtoothRow_range4328
  have h20 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4336 16 := rangeAll_append sawtoothRow_range4336 sawtoothRow_range4344
  have h21 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4352 16 := rangeAll_append sawtoothRow_range4352 sawtoothRow_range4360
  have h22 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4368 16 := rangeAll_append sawtoothRow_range4368 sawtoothRow_range4376
  have h23 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4384 16 := rangeAll_append sawtoothRow_range4384 sawtoothRow_range4392
  have h24 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4400 16 := rangeAll_append sawtoothRow_range4400 sawtoothRow_range4408
  have h25 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4416 16 := rangeAll_append sawtoothRow_range4416 sawtoothRow_range4424
  have h26 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4432 16 := rangeAll_append sawtoothRow_range4432 sawtoothRow_range4440
  have h27 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4448 16 := rangeAll_append sawtoothRow_range4448 sawtoothRow_range4456
  have h28 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4464 16 := rangeAll_append sawtoothRow_range4464 sawtoothRow_range4472
  have h29 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4480 16 := rangeAll_append sawtoothRow_range4480 sawtoothRow_range4488
  have h30 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4496 16 := rangeAll_append sawtoothRow_range4496 sawtoothRow_range4504
  have h31 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4512 16 := rangeAll_append sawtoothRow_range4512 sawtoothRow_range4520
  have h32 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4528 16 := rangeAll_append sawtoothRow_range4528 sawtoothRow_range4536
  have h33 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4544 16 := rangeAll_append sawtoothRow_range4544 sawtoothRow_range4552
  have h34 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4560 16 := rangeAll_append sawtoothRow_range4560 sawtoothRow_range4568
  have h35 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4576 16 := rangeAll_append sawtoothRow_range4576 sawtoothRow_range4584
  have h36 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4592 16 := rangeAll_append sawtoothRow_range4592 sawtoothRow_range4600
  have h37 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4608 16 := rangeAll_append sawtoothRow_range4608 sawtoothRow_range4616
  have h38 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4624 16 := rangeAll_append sawtoothRow_range4624 sawtoothRow_range4632
  have h39 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4640 16 := rangeAll_append sawtoothRow_range4640 sawtoothRow_range4648
  have h40 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4656 16 := rangeAll_append sawtoothRow_range4656 sawtoothRow_range4664
  have h41 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4672 16 := rangeAll_append sawtoothRow_range4672 sawtoothRow_range4680
  have h42 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4688 16 := rangeAll_append sawtoothRow_range4688 sawtoothRow_range4696
  have h43 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4704 16 := rangeAll_append sawtoothRow_range4704 sawtoothRow_range4712
  have h44 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4720 16 := rangeAll_append sawtoothRow_range4720 sawtoothRow_range4728
  have h45 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4736 16 := rangeAll_append sawtoothRow_range4736 sawtoothRow_range4744
  have h46 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4752 16 := rangeAll_append sawtoothRow_range4752 sawtoothRow_range4760
  have h47 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4768 16 := rangeAll_append sawtoothRow_range4768 sawtoothRow_range4776
  have h48 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4784 16 := rangeAll_append sawtoothRow_range4784 sawtoothRow_range4792
  have h49 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4800 16 := rangeAll_append sawtoothRow_range4800 sawtoothRow_range4808
  have h50 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4816 16 := rangeAll_append sawtoothRow_range4816 sawtoothRow_range4824
  have h51 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4832 16 := rangeAll_append sawtoothRow_range4832 sawtoothRow_range4840
  have h52 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4848 16 := rangeAll_append sawtoothRow_range4848 sawtoothRow_range4856
  have h53 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4864 16 := rangeAll_append sawtoothRow_range4864 sawtoothRow_range4872
  have h54 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4880 16 := rangeAll_append sawtoothRow_range4880 sawtoothRow_range4888
  have h55 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4896 16 := rangeAll_append sawtoothRow_range4896 sawtoothRow_range4904
  have h56 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4912 16 := rangeAll_append sawtoothRow_range4912 sawtoothRow_range4920
  have h57 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4928 16 := rangeAll_append sawtoothRow_range4928 sawtoothRow_range4936
  have h58 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4944 16 := rangeAll_append sawtoothRow_range4944 sawtoothRow_range4952
  have h59 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4960 16 := rangeAll_append sawtoothRow_range4960 sawtoothRow_range4968
  have h60 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4976 16 := rangeAll_append sawtoothRow_range4976 sawtoothRow_range4984
  have h61 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4992 16 := rangeAll_append sawtoothRow_range4992 sawtoothRow_range5000
  have h62 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5008 12 := rangeAll_append sawtoothRow_range5008 sawtoothRow_range5016
  have h63 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4016 32 := rangeAll_append h0 h1
  have h64 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4048 32 := rangeAll_append h2 h3
  have h65 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4080 32 := rangeAll_append h4 h5
  have h66 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4112 32 := rangeAll_append h6 h7
  have h67 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4144 32 := rangeAll_append h8 h9
  have h68 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4176 32 := rangeAll_append h10 h11
  have h69 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4208 32 := rangeAll_append h12 h13
  have h70 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4240 32 := rangeAll_append h14 h15
  have h71 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4272 32 := rangeAll_append h16 h17
  have h72 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4304 32 := rangeAll_append h18 h19
  have h73 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4336 32 := rangeAll_append h20 h21
  have h74 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4368 32 := rangeAll_append h22 h23
  have h75 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4400 32 := rangeAll_append h24 h25
  have h76 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4432 32 := rangeAll_append h26 h27
  have h77 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4464 32 := rangeAll_append h28 h29
  have h78 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4496 32 := rangeAll_append h30 h31
  have h79 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4528 32 := rangeAll_append h32 h33
  have h80 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4560 32 := rangeAll_append h34 h35
  have h81 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4592 32 := rangeAll_append h36 h37
  have h82 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4624 32 := rangeAll_append h38 h39
  have h83 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4656 32 := rangeAll_append h40 h41
  have h84 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4688 32 := rangeAll_append h42 h43
  have h85 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4720 32 := rangeAll_append h44 h45
  have h86 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4752 32 := rangeAll_append h46 h47
  have h87 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4784 32 := rangeAll_append h48 h49
  have h88 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4816 32 := rangeAll_append h50 h51
  have h89 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4848 32 := rangeAll_append h52 h53
  have h90 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4880 32 := rangeAll_append h54 h55
  have h91 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4912 32 := rangeAll_append h56 h57
  have h92 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4944 32 := rangeAll_append h58 h59
  have h93 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4976 32 := rangeAll_append h60 h61
  have h94 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4016 64 := rangeAll_append h63 h64
  have h95 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4080 64 := rangeAll_append h65 h66
  have h96 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4144 64 := rangeAll_append h67 h68
  have h97 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4208 64 := rangeAll_append h69 h70
  have h98 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4272 64 := rangeAll_append h71 h72
  have h99 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4336 64 := rangeAll_append h73 h74
  have h100 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4400 64 := rangeAll_append h75 h76
  have h101 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4464 64 := rangeAll_append h77 h78
  have h102 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4528 64 := rangeAll_append h79 h80
  have h103 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4592 64 := rangeAll_append h81 h82
  have h104 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4656 64 := rangeAll_append h83 h84
  have h105 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4720 64 := rangeAll_append h85 h86
  have h106 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4784 64 := rangeAll_append h87 h88
  have h107 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4848 64 := rangeAll_append h89 h90
  have h108 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4912 64 := rangeAll_append h91 h92
  have h109 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4976 44 := rangeAll_append h93 h62
  have h110 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4016 128 := rangeAll_append h94 h95
  have h111 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4144 128 := rangeAll_append h96 h97
  have h112 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4272 128 := rangeAll_append h98 h99
  have h113 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4400 128 := rangeAll_append h100 h101
  have h114 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4528 128 := rangeAll_append h102 h103
  have h115 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4656 128 := rangeAll_append h104 h105
  have h116 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4784 128 := rangeAll_append h106 h107
  have h117 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4912 108 := rangeAll_append h108 h109
  have h118 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4016 256 := rangeAll_append h110 h111
  have h119 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4272 256 := rangeAll_append h112 h113
  have h120 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4528 256 := rangeAll_append h114 h115
  have h121 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4784 236 := rangeAll_append h116 h117
  have h122 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4016 512 := rangeAll_append h118 h119
  have h123 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4528 492 := rangeAll_append h120 h121
  have h124 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4016 1004 := rangeAll_append h122 h123
  exact h124

end NavierStokes.Nonuniqueness.Exact.OddPairing
