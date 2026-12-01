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
# The stored sawtooth word sums are checked, points 5020 to 6023

## Motivation

Are the stored numbers of the points 5020 to 6023 the sawtooth word sums of these points?

## The idea

Yes. For each point the kernel evaluates `sawtoothWordSum` from the table of the mesh `2008`, a
sum of 4016 rounded quotients, and compares it with the stored number. One declaration tests
8 points, each point in a kernel statement of its own (`cega [fast, batch := 1]`).

## Main results

* `sawtoothRow_range5020` (one example): the points `5020` to `5027`.
* `sawtoothRow_range5028` (one example): the points `5028` to `5035`.
* `sawtoothRow_range5036` (one example): the points `5036` to `5043`.
* `sawtoothRow_range5044` (one example): the points `5044` to `5051`.
* `sawtoothRow_range5052` (one example): the points `5052` to `5059`.
* `sawtoothRow_range5060` (one example): the points `5060` to `5067`.
* `sawtoothRow_range5068` (one example): the points `5068` to `5075`.
* `sawtoothRow_range5076` (one example): the points `5076` to `5083`.
* `sawtoothRow_range5084` (one example): the points `5084` to `5091`.
* `sawtoothRow_range5092` (one example): the points `5092` to `5099`.
* `sawtoothRow_range5100` (one example): the points `5100` to `5107`.
* `sawtoothRow_range5108` (one example): the points `5108` to `5115`.
* `sawtoothRow_range5116` (one example): the points `5116` to `5123`.
* `sawtoothRow_range5124` (one example): the points `5124` to `5131`.
* `sawtoothRow_range5132` (one example): the points `5132` to `5139`.
* `sawtoothRow_range5140` (one example): the points `5140` to `5147`.
* `sawtoothRow_range5148` (one example): the points `5148` to `5155`.
* `sawtoothRow_range5156` (one example): the points `5156` to `5163`.
* `sawtoothRow_range5164` (one example): the points `5164` to `5171`.
* `sawtoothRow_range5172` (one example): the points `5172` to `5179`.
* `sawtoothRow_range5180` (one example): the points `5180` to `5187`.
* `sawtoothRow_range5188` (one example): the points `5188` to `5195`.
* `sawtoothRow_range5196` (one example): the points `5196` to `5203`.
* `sawtoothRow_range5204` (one example): the points `5204` to `5211`.
* `sawtoothRow_range5212` (one example): the points `5212` to `5219`.
* `sawtoothRow_range5220` (one example): the points `5220` to `5227`.
* `sawtoothRow_range5228` (one example): the points `5228` to `5235`.
* `sawtoothRow_range5236` (one example): the points `5236` to `5243`.
* `sawtoothRow_range5244` (one example): the points `5244` to `5251`.
* `sawtoothRow_range5252` (one example): the points `5252` to `5259`.
* `sawtoothRow_range5260` (one example): the points `5260` to `5267`.
* `sawtoothRow_range5268` (one example): the points `5268` to `5275`.
* `sawtoothRow_range5276` (one example): the points `5276` to `5283`.
* `sawtoothRow_range5284` (one example): the points `5284` to `5291`.
* `sawtoothRow_range5292` (one example): the points `5292` to `5299`.
* `sawtoothRow_range5300` (one example): the points `5300` to `5307`.
* `sawtoothRow_range5308` (one example): the points `5308` to `5315`.
* `sawtoothRow_range5316` (one example): the points `5316` to `5323`.
* `sawtoothRow_range5324` (one example): the points `5324` to `5331`.
* `sawtoothRow_range5332` (one example): the points `5332` to `5339`.
* `sawtoothRow_range5340` (one example): the points `5340` to `5347`.
* `sawtoothRow_range5348` (one example): the points `5348` to `5355`.
* `sawtoothRow_range5356` (one example): the points `5356` to `5363`.
* `sawtoothRow_range5364` (one example): the points `5364` to `5371`.
* `sawtoothRow_range5372` (one example): the points `5372` to `5379`.
* `sawtoothRow_range5380` (one example): the points `5380` to `5387`.
* `sawtoothRow_range5388` (one example): the points `5388` to `5395`.
* `sawtoothRow_range5396` (one example): the points `5396` to `5403`.
* `sawtoothRow_range5404` (one example): the points `5404` to `5411`.
* `sawtoothRow_range5412` (one example): the points `5412` to `5419`.
* `sawtoothRow_range5420` (one example): the points `5420` to `5427`.
* `sawtoothRow_range5428` (one example): the points `5428` to `5435`.
* `sawtoothRow_range5436` (one example): the points `5436` to `5443`.
* `sawtoothRow_range5444` (one example): the points `5444` to `5451`.
* `sawtoothRow_range5452` (one example): the points `5452` to `5459`.
* `sawtoothRow_range5460` (one example): the points `5460` to `5467`.
* `sawtoothRow_range5468` (one example): the points `5468` to `5475`.
* `sawtoothRow_range5476` (one example): the points `5476` to `5483`.
* `sawtoothRow_range5484` (one example): the points `5484` to `5491`.
* `sawtoothRow_range5492` (one example): the points `5492` to `5499`.
* `sawtoothRow_range5500` (one example): the points `5500` to `5507`.
* `sawtoothRow_range5508` (one example): the points `5508` to `5515`.
* `sawtoothRow_range5516` (one example): the points `5516` to `5523`.
* `sawtoothRow_range5524` (one example): the points `5524` to `5531`.
* `sawtoothRow_range5532` (one example): the points `5532` to `5539`.
* `sawtoothRow_range5540` (one example): the points `5540` to `5547`.
* `sawtoothRow_range5548` (one example): the points `5548` to `5555`.
* `sawtoothRow_range5556` (one example): the points `5556` to `5563`.
* `sawtoothRow_range5564` (one example): the points `5564` to `5571`.
* `sawtoothRow_range5572` (one example): the points `5572` to `5579`.
* `sawtoothRow_range5580` (one example): the points `5580` to `5587`.
* `sawtoothRow_range5588` (one example): the points `5588` to `5595`.
* `sawtoothRow_range5596` (one example): the points `5596` to `5603`.
* `sawtoothRow_range5604` (one example): the points `5604` to `5611`.
* `sawtoothRow_range5612` (one example): the points `5612` to `5619`.
* `sawtoothRow_range5620` (one example): the points `5620` to `5627`.
* `sawtoothRow_range5628` (one example): the points `5628` to `5635`.
* `sawtoothRow_range5636` (one example): the points `5636` to `5643`.
* `sawtoothRow_range5644` (one example): the points `5644` to `5651`.
* `sawtoothRow_range5652` (one example): the points `5652` to `5659`.
* `sawtoothRow_range5660` (one example): the points `5660` to `5667`.
* `sawtoothRow_range5668` (one example): the points `5668` to `5675`.
* `sawtoothRow_range5676` (one example): the points `5676` to `5683`.
* `sawtoothRow_range5684` (one example): the points `5684` to `5691`.
* `sawtoothRow_range5692` (one example): the points `5692` to `5699`.
* `sawtoothRow_range5700` (one example): the points `5700` to `5707`.
* `sawtoothRow_range5708` (one example): the points `5708` to `5715`.
* `sawtoothRow_range5716` (one example): the points `5716` to `5723`.
* `sawtoothRow_range5724` (one example): the points `5724` to `5731`.
* `sawtoothRow_range5732` (one example): the points `5732` to `5739`.
* `sawtoothRow_range5740` (one example): the points `5740` to `5747`.
* `sawtoothRow_range5748` (one example): the points `5748` to `5755`.
* `sawtoothRow_range5756` (one example): the points `5756` to `5763`.
* `sawtoothRow_range5764` (one example): the points `5764` to `5771`.
* `sawtoothRow_range5772` (one example): the points `5772` to `5779`.
* `sawtoothRow_range5780` (one example): the points `5780` to `5787`.
* `sawtoothRow_range5788` (one example): the points `5788` to `5795`.
* `sawtoothRow_range5796` (one example): the points `5796` to `5803`.
* `sawtoothRow_range5804` (one example): the points `5804` to `5811`.
* `sawtoothRow_range5812` (one example): the points `5812` to `5819`.
* `sawtoothRow_range5820` (one example): the points `5820` to `5827`.
* `sawtoothRow_range5828` (one example): the points `5828` to `5835`.
* `sawtoothRow_range5836` (one example): the points `5836` to `5843`.
* `sawtoothRow_range5844` (one example): the points `5844` to `5851`.
* `sawtoothRow_range5852` (one example): the points `5852` to `5859`.
* `sawtoothRow_range5860` (one example): the points `5860` to `5867`.
* `sawtoothRow_range5868` (one example): the points `5868` to `5875`.
* `sawtoothRow_range5876` (one example): the points `5876` to `5883`.
* `sawtoothRow_range5884` (one example): the points `5884` to `5891`.
* `sawtoothRow_range5892` (one example): the points `5892` to `5899`.
* `sawtoothRow_range5900` (one example): the points `5900` to `5907`.
* `sawtoothRow_range5908` (one example): the points `5908` to `5915`.
* `sawtoothRow_range5916` (one example): the points `5916` to `5923`.
* `sawtoothRow_range5924` (one example): the points `5924` to `5931`.
* `sawtoothRow_range5932` (one example): the points `5932` to `5939`.
* `sawtoothRow_range5940` (one example): the points `5940` to `5947`.
* `sawtoothRow_range5948` (one example): the points `5948` to `5955`.
* `sawtoothRow_range5956` (one example): the points `5956` to `5963`.
* `sawtoothRow_range5964` (one example): the points `5964` to `5971`.
* `sawtoothRow_range5972` (one example): the points `5972` to `5979`.
* `sawtoothRow_range5980` (one example): the points `5980` to `5987`.
* `sawtoothRow_range5988` (one example): the points `5988` to `5995`.
* `sawtoothRow_range5996` (one example): the points `5996` to `6003`.
* `sawtoothRow_range6004` (one example): the points `6004` to `6011`.
* `sawtoothRow_range6012` (one example): the points `6012` to `6019`.
* `sawtoothRow_range6020` (one example): the points `6020` to `6023`.
* `sawtoothRow_block5` (one example): the points `5020` to `6023` together.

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

/-- The stored numbers of the points `5020 ≤ m < 5028` are their sawtooth word sums. -/
theorem sawtoothRow_range5020 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5020 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5028 ≤ m < 5036` are their sawtooth word sums. -/
theorem sawtoothRow_range5028 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5028 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5036 ≤ m < 5044` are their sawtooth word sums. -/
theorem sawtoothRow_range5036 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5036 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5044 ≤ m < 5052` are their sawtooth word sums. -/
theorem sawtoothRow_range5044 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5044 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5052 ≤ m < 5060` are their sawtooth word sums. -/
theorem sawtoothRow_range5052 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5052 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5060 ≤ m < 5068` are their sawtooth word sums. -/
theorem sawtoothRow_range5060 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5060 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5068 ≤ m < 5076` are their sawtooth word sums. -/
theorem sawtoothRow_range5068 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5068 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5076 ≤ m < 5084` are their sawtooth word sums. -/
theorem sawtoothRow_range5076 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5076 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5084 ≤ m < 5092` are their sawtooth word sums. -/
theorem sawtoothRow_range5084 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5084 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5092 ≤ m < 5100` are their sawtooth word sums. -/
theorem sawtoothRow_range5092 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5092 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5100 ≤ m < 5108` are their sawtooth word sums. -/
theorem sawtoothRow_range5100 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5100 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5108 ≤ m < 5116` are their sawtooth word sums. -/
theorem sawtoothRow_range5108 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5108 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5116 ≤ m < 5124` are their sawtooth word sums. -/
theorem sawtoothRow_range5116 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5116 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5124 ≤ m < 5132` are their sawtooth word sums. -/
theorem sawtoothRow_range5124 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5124 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5132 ≤ m < 5140` are their sawtooth word sums. -/
theorem sawtoothRow_range5132 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5132 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5140 ≤ m < 5148` are their sawtooth word sums. -/
theorem sawtoothRow_range5140 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5140 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5148 ≤ m < 5156` are their sawtooth word sums. -/
theorem sawtoothRow_range5148 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5148 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5156 ≤ m < 5164` are their sawtooth word sums. -/
theorem sawtoothRow_range5156 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5156 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5164 ≤ m < 5172` are their sawtooth word sums. -/
theorem sawtoothRow_range5164 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5164 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5172 ≤ m < 5180` are their sawtooth word sums. -/
theorem sawtoothRow_range5172 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5172 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5180 ≤ m < 5188` are their sawtooth word sums. -/
theorem sawtoothRow_range5180 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5180 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5188 ≤ m < 5196` are their sawtooth word sums. -/
theorem sawtoothRow_range5188 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5188 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5196 ≤ m < 5204` are their sawtooth word sums. -/
theorem sawtoothRow_range5196 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5196 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5204 ≤ m < 5212` are their sawtooth word sums. -/
theorem sawtoothRow_range5204 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5204 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5212 ≤ m < 5220` are their sawtooth word sums. -/
theorem sawtoothRow_range5212 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5212 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5220 ≤ m < 5228` are their sawtooth word sums. -/
theorem sawtoothRow_range5220 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5220 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5228 ≤ m < 5236` are their sawtooth word sums. -/
theorem sawtoothRow_range5228 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5228 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5236 ≤ m < 5244` are their sawtooth word sums. -/
theorem sawtoothRow_range5236 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5236 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5244 ≤ m < 5252` are their sawtooth word sums. -/
theorem sawtoothRow_range5244 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5244 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5252 ≤ m < 5260` are their sawtooth word sums. -/
theorem sawtoothRow_range5252 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5252 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5260 ≤ m < 5268` are their sawtooth word sums. -/
theorem sawtoothRow_range5260 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5260 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5268 ≤ m < 5276` are their sawtooth word sums. -/
theorem sawtoothRow_range5268 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5268 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5276 ≤ m < 5284` are their sawtooth word sums. -/
theorem sawtoothRow_range5276 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5276 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5284 ≤ m < 5292` are their sawtooth word sums. -/
theorem sawtoothRow_range5284 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5284 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5292 ≤ m < 5300` are their sawtooth word sums. -/
theorem sawtoothRow_range5292 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5292 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5300 ≤ m < 5308` are their sawtooth word sums. -/
theorem sawtoothRow_range5300 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5300 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5308 ≤ m < 5316` are their sawtooth word sums. -/
theorem sawtoothRow_range5308 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5308 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5316 ≤ m < 5324` are their sawtooth word sums. -/
theorem sawtoothRow_range5316 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5316 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5324 ≤ m < 5332` are their sawtooth word sums. -/
theorem sawtoothRow_range5324 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5324 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5332 ≤ m < 5340` are their sawtooth word sums. -/
theorem sawtoothRow_range5332 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5332 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5340 ≤ m < 5348` are their sawtooth word sums. -/
theorem sawtoothRow_range5340 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5340 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5348 ≤ m < 5356` are their sawtooth word sums. -/
theorem sawtoothRow_range5348 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5348 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5356 ≤ m < 5364` are their sawtooth word sums. -/
theorem sawtoothRow_range5356 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5356 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5364 ≤ m < 5372` are their sawtooth word sums. -/
theorem sawtoothRow_range5364 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5364 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5372 ≤ m < 5380` are their sawtooth word sums. -/
theorem sawtoothRow_range5372 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5372 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5380 ≤ m < 5388` are their sawtooth word sums. -/
theorem sawtoothRow_range5380 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5380 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5388 ≤ m < 5396` are their sawtooth word sums. -/
theorem sawtoothRow_range5388 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5388 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5396 ≤ m < 5404` are their sawtooth word sums. -/
theorem sawtoothRow_range5396 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5396 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5404 ≤ m < 5412` are their sawtooth word sums. -/
theorem sawtoothRow_range5404 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5404 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5412 ≤ m < 5420` are their sawtooth word sums. -/
theorem sawtoothRow_range5412 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5412 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5420 ≤ m < 5428` are their sawtooth word sums. -/
theorem sawtoothRow_range5420 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5420 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5428 ≤ m < 5436` are their sawtooth word sums. -/
theorem sawtoothRow_range5428 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5428 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5436 ≤ m < 5444` are their sawtooth word sums. -/
theorem sawtoothRow_range5436 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5436 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5444 ≤ m < 5452` are their sawtooth word sums. -/
theorem sawtoothRow_range5444 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5444 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5452 ≤ m < 5460` are their sawtooth word sums. -/
theorem sawtoothRow_range5452 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5452 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5460 ≤ m < 5468` are their sawtooth word sums. -/
theorem sawtoothRow_range5460 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5460 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5468 ≤ m < 5476` are their sawtooth word sums. -/
theorem sawtoothRow_range5468 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5468 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5476 ≤ m < 5484` are their sawtooth word sums. -/
theorem sawtoothRow_range5476 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5476 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5484 ≤ m < 5492` are their sawtooth word sums. -/
theorem sawtoothRow_range5484 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5484 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5492 ≤ m < 5500` are their sawtooth word sums. -/
theorem sawtoothRow_range5492 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5492 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5500 ≤ m < 5508` are their sawtooth word sums. -/
theorem sawtoothRow_range5500 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5500 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5508 ≤ m < 5516` are their sawtooth word sums. -/
theorem sawtoothRow_range5508 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5508 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5516 ≤ m < 5524` are their sawtooth word sums. -/
theorem sawtoothRow_range5516 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5516 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5524 ≤ m < 5532` are their sawtooth word sums. -/
theorem sawtoothRow_range5524 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5524 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5532 ≤ m < 5540` are their sawtooth word sums. -/
theorem sawtoothRow_range5532 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5532 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5540 ≤ m < 5548` are their sawtooth word sums. -/
theorem sawtoothRow_range5540 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5540 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5548 ≤ m < 5556` are their sawtooth word sums. -/
theorem sawtoothRow_range5548 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5548 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5556 ≤ m < 5564` are their sawtooth word sums. -/
theorem sawtoothRow_range5556 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5556 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5564 ≤ m < 5572` are their sawtooth word sums. -/
theorem sawtoothRow_range5564 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5564 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5572 ≤ m < 5580` are their sawtooth word sums. -/
theorem sawtoothRow_range5572 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5572 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5580 ≤ m < 5588` are their sawtooth word sums. -/
theorem sawtoothRow_range5580 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5580 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5588 ≤ m < 5596` are their sawtooth word sums. -/
theorem sawtoothRow_range5588 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5588 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5596 ≤ m < 5604` are their sawtooth word sums. -/
theorem sawtoothRow_range5596 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5596 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5604 ≤ m < 5612` are their sawtooth word sums. -/
theorem sawtoothRow_range5604 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5604 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5612 ≤ m < 5620` are their sawtooth word sums. -/
theorem sawtoothRow_range5612 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5612 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5620 ≤ m < 5628` are their sawtooth word sums. -/
theorem sawtoothRow_range5620 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5620 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5628 ≤ m < 5636` are their sawtooth word sums. -/
theorem sawtoothRow_range5628 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5628 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5636 ≤ m < 5644` are their sawtooth word sums. -/
theorem sawtoothRow_range5636 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5636 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5644 ≤ m < 5652` are their sawtooth word sums. -/
theorem sawtoothRow_range5644 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5644 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5652 ≤ m < 5660` are their sawtooth word sums. -/
theorem sawtoothRow_range5652 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5652 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5660 ≤ m < 5668` are their sawtooth word sums. -/
theorem sawtoothRow_range5660 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5660 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5668 ≤ m < 5676` are their sawtooth word sums. -/
theorem sawtoothRow_range5668 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5668 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5676 ≤ m < 5684` are their sawtooth word sums. -/
theorem sawtoothRow_range5676 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5676 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5684 ≤ m < 5692` are their sawtooth word sums. -/
theorem sawtoothRow_range5684 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5684 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5692 ≤ m < 5700` are their sawtooth word sums. -/
theorem sawtoothRow_range5692 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5692 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5700 ≤ m < 5708` are their sawtooth word sums. -/
theorem sawtoothRow_range5700 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5700 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5708 ≤ m < 5716` are their sawtooth word sums. -/
theorem sawtoothRow_range5708 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5708 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5716 ≤ m < 5724` are their sawtooth word sums. -/
theorem sawtoothRow_range5716 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5716 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5724 ≤ m < 5732` are their sawtooth word sums. -/
theorem sawtoothRow_range5724 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5724 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5732 ≤ m < 5740` are their sawtooth word sums. -/
theorem sawtoothRow_range5732 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5732 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5740 ≤ m < 5748` are their sawtooth word sums. -/
theorem sawtoothRow_range5740 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5740 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5748 ≤ m < 5756` are their sawtooth word sums. -/
theorem sawtoothRow_range5748 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5748 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5756 ≤ m < 5764` are their sawtooth word sums. -/
theorem sawtoothRow_range5756 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5756 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5764 ≤ m < 5772` are their sawtooth word sums. -/
theorem sawtoothRow_range5764 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5764 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5772 ≤ m < 5780` are their sawtooth word sums. -/
theorem sawtoothRow_range5772 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5772 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5780 ≤ m < 5788` are their sawtooth word sums. -/
theorem sawtoothRow_range5780 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5780 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5788 ≤ m < 5796` are their sawtooth word sums. -/
theorem sawtoothRow_range5788 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5788 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5796 ≤ m < 5804` are their sawtooth word sums. -/
theorem sawtoothRow_range5796 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5796 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5804 ≤ m < 5812` are their sawtooth word sums. -/
theorem sawtoothRow_range5804 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5804 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5812 ≤ m < 5820` are their sawtooth word sums. -/
theorem sawtoothRow_range5812 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5812 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5820 ≤ m < 5828` are their sawtooth word sums. -/
theorem sawtoothRow_range5820 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5820 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5828 ≤ m < 5836` are their sawtooth word sums. -/
theorem sawtoothRow_range5828 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5828 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5836 ≤ m < 5844` are their sawtooth word sums. -/
theorem sawtoothRow_range5836 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5836 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5844 ≤ m < 5852` are their sawtooth word sums. -/
theorem sawtoothRow_range5844 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5844 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5852 ≤ m < 5860` are their sawtooth word sums. -/
theorem sawtoothRow_range5852 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5852 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5860 ≤ m < 5868` are their sawtooth word sums. -/
theorem sawtoothRow_range5860 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5860 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5868 ≤ m < 5876` are their sawtooth word sums. -/
theorem sawtoothRow_range5868 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5868 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5876 ≤ m < 5884` are their sawtooth word sums. -/
theorem sawtoothRow_range5876 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5876 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5884 ≤ m < 5892` are their sawtooth word sums. -/
theorem sawtoothRow_range5884 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5884 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5892 ≤ m < 5900` are their sawtooth word sums. -/
theorem sawtoothRow_range5892 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5892 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5900 ≤ m < 5908` are their sawtooth word sums. -/
theorem sawtoothRow_range5900 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5900 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5908 ≤ m < 5916` are their sawtooth word sums. -/
theorem sawtoothRow_range5908 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5908 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5916 ≤ m < 5924` are their sawtooth word sums. -/
theorem sawtoothRow_range5916 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5916 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5924 ≤ m < 5932` are their sawtooth word sums. -/
theorem sawtoothRow_range5924 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5924 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5932 ≤ m < 5940` are their sawtooth word sums. -/
theorem sawtoothRow_range5932 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5932 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5940 ≤ m < 5948` are their sawtooth word sums. -/
theorem sawtoothRow_range5940 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5940 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5948 ≤ m < 5956` are their sawtooth word sums. -/
theorem sawtoothRow_range5948 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5948 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5956 ≤ m < 5964` are their sawtooth word sums. -/
theorem sawtoothRow_range5956 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5956 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5964 ≤ m < 5972` are their sawtooth word sums. -/
theorem sawtoothRow_range5964 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5964 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5972 ≤ m < 5980` are their sawtooth word sums. -/
theorem sawtoothRow_range5972 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5972 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5980 ≤ m < 5988` are their sawtooth word sums. -/
theorem sawtoothRow_range5980 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5980 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5988 ≤ m < 5996` are their sawtooth word sums. -/
theorem sawtoothRow_range5988 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5988 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5996 ≤ m < 6004` are their sawtooth word sums. -/
theorem sawtoothRow_range5996 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5996 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6004 ≤ m < 6012` are their sawtooth word sums. -/
theorem sawtoothRow_range6004 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6004 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6012 ≤ m < 6020` are their sawtooth word sums. -/
theorem sawtoothRow_range6012 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6012 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6020 ≤ m < 6024` are their sawtooth word sums. -/
theorem sawtoothRow_range6020 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6020 4 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `5020 ≤ m < 6024` are their sawtooth word sums. -/
theorem sawtoothRow_block5 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 5020 1004 := by
  have h0 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5020 16 := rangeAll_append sawtoothRow_range5020 sawtoothRow_range5028
  have h1 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5036 16 := rangeAll_append sawtoothRow_range5036 sawtoothRow_range5044
  have h2 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5052 16 := rangeAll_append sawtoothRow_range5052 sawtoothRow_range5060
  have h3 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5068 16 := rangeAll_append sawtoothRow_range5068 sawtoothRow_range5076
  have h4 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5084 16 := rangeAll_append sawtoothRow_range5084 sawtoothRow_range5092
  have h5 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5100 16 := rangeAll_append sawtoothRow_range5100 sawtoothRow_range5108
  have h6 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5116 16 := rangeAll_append sawtoothRow_range5116 sawtoothRow_range5124
  have h7 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5132 16 := rangeAll_append sawtoothRow_range5132 sawtoothRow_range5140
  have h8 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5148 16 := rangeAll_append sawtoothRow_range5148 sawtoothRow_range5156
  have h9 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5164 16 := rangeAll_append sawtoothRow_range5164 sawtoothRow_range5172
  have h10 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5180 16 := rangeAll_append sawtoothRow_range5180 sawtoothRow_range5188
  have h11 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5196 16 := rangeAll_append sawtoothRow_range5196 sawtoothRow_range5204
  have h12 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5212 16 := rangeAll_append sawtoothRow_range5212 sawtoothRow_range5220
  have h13 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5228 16 := rangeAll_append sawtoothRow_range5228 sawtoothRow_range5236
  have h14 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5244 16 := rangeAll_append sawtoothRow_range5244 sawtoothRow_range5252
  have h15 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5260 16 := rangeAll_append sawtoothRow_range5260 sawtoothRow_range5268
  have h16 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5276 16 := rangeAll_append sawtoothRow_range5276 sawtoothRow_range5284
  have h17 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5292 16 := rangeAll_append sawtoothRow_range5292 sawtoothRow_range5300
  have h18 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5308 16 := rangeAll_append sawtoothRow_range5308 sawtoothRow_range5316
  have h19 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5324 16 := rangeAll_append sawtoothRow_range5324 sawtoothRow_range5332
  have h20 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5340 16 := rangeAll_append sawtoothRow_range5340 sawtoothRow_range5348
  have h21 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5356 16 := rangeAll_append sawtoothRow_range5356 sawtoothRow_range5364
  have h22 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5372 16 := rangeAll_append sawtoothRow_range5372 sawtoothRow_range5380
  have h23 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5388 16 := rangeAll_append sawtoothRow_range5388 sawtoothRow_range5396
  have h24 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5404 16 := rangeAll_append sawtoothRow_range5404 sawtoothRow_range5412
  have h25 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5420 16 := rangeAll_append sawtoothRow_range5420 sawtoothRow_range5428
  have h26 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5436 16 := rangeAll_append sawtoothRow_range5436 sawtoothRow_range5444
  have h27 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5452 16 := rangeAll_append sawtoothRow_range5452 sawtoothRow_range5460
  have h28 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5468 16 := rangeAll_append sawtoothRow_range5468 sawtoothRow_range5476
  have h29 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5484 16 := rangeAll_append sawtoothRow_range5484 sawtoothRow_range5492
  have h30 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5500 16 := rangeAll_append sawtoothRow_range5500 sawtoothRow_range5508
  have h31 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5516 16 := rangeAll_append sawtoothRow_range5516 sawtoothRow_range5524
  have h32 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5532 16 := rangeAll_append sawtoothRow_range5532 sawtoothRow_range5540
  have h33 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5548 16 := rangeAll_append sawtoothRow_range5548 sawtoothRow_range5556
  have h34 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5564 16 := rangeAll_append sawtoothRow_range5564 sawtoothRow_range5572
  have h35 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5580 16 := rangeAll_append sawtoothRow_range5580 sawtoothRow_range5588
  have h36 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5596 16 := rangeAll_append sawtoothRow_range5596 sawtoothRow_range5604
  have h37 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5612 16 := rangeAll_append sawtoothRow_range5612 sawtoothRow_range5620
  have h38 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5628 16 := rangeAll_append sawtoothRow_range5628 sawtoothRow_range5636
  have h39 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5644 16 := rangeAll_append sawtoothRow_range5644 sawtoothRow_range5652
  have h40 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5660 16 := rangeAll_append sawtoothRow_range5660 sawtoothRow_range5668
  have h41 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5676 16 := rangeAll_append sawtoothRow_range5676 sawtoothRow_range5684
  have h42 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5692 16 := rangeAll_append sawtoothRow_range5692 sawtoothRow_range5700
  have h43 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5708 16 := rangeAll_append sawtoothRow_range5708 sawtoothRow_range5716
  have h44 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5724 16 := rangeAll_append sawtoothRow_range5724 sawtoothRow_range5732
  have h45 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5740 16 := rangeAll_append sawtoothRow_range5740 sawtoothRow_range5748
  have h46 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5756 16 := rangeAll_append sawtoothRow_range5756 sawtoothRow_range5764
  have h47 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5772 16 := rangeAll_append sawtoothRow_range5772 sawtoothRow_range5780
  have h48 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5788 16 := rangeAll_append sawtoothRow_range5788 sawtoothRow_range5796
  have h49 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5804 16 := rangeAll_append sawtoothRow_range5804 sawtoothRow_range5812
  have h50 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5820 16 := rangeAll_append sawtoothRow_range5820 sawtoothRow_range5828
  have h51 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5836 16 := rangeAll_append sawtoothRow_range5836 sawtoothRow_range5844
  have h52 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5852 16 := rangeAll_append sawtoothRow_range5852 sawtoothRow_range5860
  have h53 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5868 16 := rangeAll_append sawtoothRow_range5868 sawtoothRow_range5876
  have h54 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5884 16 := rangeAll_append sawtoothRow_range5884 sawtoothRow_range5892
  have h55 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5900 16 := rangeAll_append sawtoothRow_range5900 sawtoothRow_range5908
  have h56 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5916 16 := rangeAll_append sawtoothRow_range5916 sawtoothRow_range5924
  have h57 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5932 16 := rangeAll_append sawtoothRow_range5932 sawtoothRow_range5940
  have h58 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5948 16 := rangeAll_append sawtoothRow_range5948 sawtoothRow_range5956
  have h59 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5964 16 := rangeAll_append sawtoothRow_range5964 sawtoothRow_range5972
  have h60 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5980 16 := rangeAll_append sawtoothRow_range5980 sawtoothRow_range5988
  have h61 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5996 16 := rangeAll_append sawtoothRow_range5996 sawtoothRow_range6004
  have h62 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6012 12 := rangeAll_append sawtoothRow_range6012 sawtoothRow_range6020
  have h63 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5020 32 := rangeAll_append h0 h1
  have h64 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5052 32 := rangeAll_append h2 h3
  have h65 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5084 32 := rangeAll_append h4 h5
  have h66 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5116 32 := rangeAll_append h6 h7
  have h67 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5148 32 := rangeAll_append h8 h9
  have h68 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5180 32 := rangeAll_append h10 h11
  have h69 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5212 32 := rangeAll_append h12 h13
  have h70 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5244 32 := rangeAll_append h14 h15
  have h71 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5276 32 := rangeAll_append h16 h17
  have h72 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5308 32 := rangeAll_append h18 h19
  have h73 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5340 32 := rangeAll_append h20 h21
  have h74 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5372 32 := rangeAll_append h22 h23
  have h75 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5404 32 := rangeAll_append h24 h25
  have h76 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5436 32 := rangeAll_append h26 h27
  have h77 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5468 32 := rangeAll_append h28 h29
  have h78 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5500 32 := rangeAll_append h30 h31
  have h79 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5532 32 := rangeAll_append h32 h33
  have h80 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5564 32 := rangeAll_append h34 h35
  have h81 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5596 32 := rangeAll_append h36 h37
  have h82 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5628 32 := rangeAll_append h38 h39
  have h83 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5660 32 := rangeAll_append h40 h41
  have h84 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5692 32 := rangeAll_append h42 h43
  have h85 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5724 32 := rangeAll_append h44 h45
  have h86 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5756 32 := rangeAll_append h46 h47
  have h87 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5788 32 := rangeAll_append h48 h49
  have h88 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5820 32 := rangeAll_append h50 h51
  have h89 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5852 32 := rangeAll_append h52 h53
  have h90 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5884 32 := rangeAll_append h54 h55
  have h91 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5916 32 := rangeAll_append h56 h57
  have h92 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5948 32 := rangeAll_append h58 h59
  have h93 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5980 32 := rangeAll_append h60 h61
  have h94 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5020 64 := rangeAll_append h63 h64
  have h95 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5084 64 := rangeAll_append h65 h66
  have h96 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5148 64 := rangeAll_append h67 h68
  have h97 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5212 64 := rangeAll_append h69 h70
  have h98 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5276 64 := rangeAll_append h71 h72
  have h99 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5340 64 := rangeAll_append h73 h74
  have h100 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5404 64 := rangeAll_append h75 h76
  have h101 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5468 64 := rangeAll_append h77 h78
  have h102 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5532 64 := rangeAll_append h79 h80
  have h103 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5596 64 := rangeAll_append h81 h82
  have h104 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5660 64 := rangeAll_append h83 h84
  have h105 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5724 64 := rangeAll_append h85 h86
  have h106 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5788 64 := rangeAll_append h87 h88
  have h107 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5852 64 := rangeAll_append h89 h90
  have h108 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5916 64 := rangeAll_append h91 h92
  have h109 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5980 44 := rangeAll_append h93 h62
  have h110 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5020 128 := rangeAll_append h94 h95
  have h111 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5148 128 := rangeAll_append h96 h97
  have h112 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5276 128 := rangeAll_append h98 h99
  have h113 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5404 128 := rangeAll_append h100 h101
  have h114 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5532 128 := rangeAll_append h102 h103
  have h115 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5660 128 := rangeAll_append h104 h105
  have h116 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5788 128 := rangeAll_append h106 h107
  have h117 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5916 108 := rangeAll_append h108 h109
  have h118 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5020 256 := rangeAll_append h110 h111
  have h119 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5276 256 := rangeAll_append h112 h113
  have h120 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5532 256 := rangeAll_append h114 h115
  have h121 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5788 236 := rangeAll_append h116 h117
  have h122 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5020 512 := rangeAll_append h118 h119
  have h123 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5532 492 := rangeAll_append h120 h121
  have h124 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      5020 1004 := rangeAll_append h122 h123
  exact h124

end NavierStokes.Nonuniqueness.Exact.OddPairing
