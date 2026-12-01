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
# The stored sawtooth word sums are checked, points 0 to 1003

## Motivation

Are the stored numbers of the points 0 to 1003 the sawtooth word sums of these points?

## The idea

Yes. For each point the kernel evaluates `sawtoothWordSum` from the table of the mesh `2008`, a
sum of 4016 rounded quotients, and compares it with the stored number. One declaration tests
8 points, each point in a kernel statement of its own (`cega [fast, batch := 1]`).

## Main results

* `sawtoothRow_range0` (one example): the points `0` to `7`.
* `sawtoothRow_range8` (one example): the points `8` to `15`.
* `sawtoothRow_range16` (one example): the points `16` to `23`.
* `sawtoothRow_range24` (one example): the points `24` to `31`.
* `sawtoothRow_range32` (one example): the points `32` to `39`.
* `sawtoothRow_range40` (one example): the points `40` to `47`.
* `sawtoothRow_range48` (one example): the points `48` to `55`.
* `sawtoothRow_range56` (one example): the points `56` to `63`.
* `sawtoothRow_range64` (one example): the points `64` to `71`.
* `sawtoothRow_range72` (one example): the points `72` to `79`.
* `sawtoothRow_range80` (one example): the points `80` to `87`.
* `sawtoothRow_range88` (one example): the points `88` to `95`.
* `sawtoothRow_range96` (one example): the points `96` to `103`.
* `sawtoothRow_range104` (one example): the points `104` to `111`.
* `sawtoothRow_range112` (one example): the points `112` to `119`.
* `sawtoothRow_range120` (one example): the points `120` to `127`.
* `sawtoothRow_range128` (one example): the points `128` to `135`.
* `sawtoothRow_range136` (one example): the points `136` to `143`.
* `sawtoothRow_range144` (one example): the points `144` to `151`.
* `sawtoothRow_range152` (one example): the points `152` to `159`.
* `sawtoothRow_range160` (one example): the points `160` to `167`.
* `sawtoothRow_range168` (one example): the points `168` to `175`.
* `sawtoothRow_range176` (one example): the points `176` to `183`.
* `sawtoothRow_range184` (one example): the points `184` to `191`.
* `sawtoothRow_range192` (one example): the points `192` to `199`.
* `sawtoothRow_range200` (one example): the points `200` to `207`.
* `sawtoothRow_range208` (one example): the points `208` to `215`.
* `sawtoothRow_range216` (one example): the points `216` to `223`.
* `sawtoothRow_range224` (one example): the points `224` to `231`.
* `sawtoothRow_range232` (one example): the points `232` to `239`.
* `sawtoothRow_range240` (one example): the points `240` to `247`.
* `sawtoothRow_range248` (one example): the points `248` to `255`.
* `sawtoothRow_range256` (one example): the points `256` to `263`.
* `sawtoothRow_range264` (one example): the points `264` to `271`.
* `sawtoothRow_range272` (one example): the points `272` to `279`.
* `sawtoothRow_range280` (one example): the points `280` to `287`.
* `sawtoothRow_range288` (one example): the points `288` to `295`.
* `sawtoothRow_range296` (one example): the points `296` to `303`.
* `sawtoothRow_range304` (one example): the points `304` to `311`.
* `sawtoothRow_range312` (one example): the points `312` to `319`.
* `sawtoothRow_range320` (one example): the points `320` to `327`.
* `sawtoothRow_range328` (one example): the points `328` to `335`.
* `sawtoothRow_range336` (one example): the points `336` to `343`.
* `sawtoothRow_range344` (one example): the points `344` to `351`.
* `sawtoothRow_range352` (one example): the points `352` to `359`.
* `sawtoothRow_range360` (one example): the points `360` to `367`.
* `sawtoothRow_range368` (one example): the points `368` to `375`.
* `sawtoothRow_range376` (one example): the points `376` to `383`.
* `sawtoothRow_range384` (one example): the points `384` to `391`.
* `sawtoothRow_range392` (one example): the points `392` to `399`.
* `sawtoothRow_range400` (one example): the points `400` to `407`.
* `sawtoothRow_range408` (one example): the points `408` to `415`.
* `sawtoothRow_range416` (one example): the points `416` to `423`.
* `sawtoothRow_range424` (one example): the points `424` to `431`.
* `sawtoothRow_range432` (one example): the points `432` to `439`.
* `sawtoothRow_range440` (one example): the points `440` to `447`.
* `sawtoothRow_range448` (one example): the points `448` to `455`.
* `sawtoothRow_range456` (one example): the points `456` to `463`.
* `sawtoothRow_range464` (one example): the points `464` to `471`.
* `sawtoothRow_range472` (one example): the points `472` to `479`.
* `sawtoothRow_range480` (one example): the points `480` to `487`.
* `sawtoothRow_range488` (one example): the points `488` to `495`.
* `sawtoothRow_range496` (one example): the points `496` to `503`.
* `sawtoothRow_range504` (one example): the points `504` to `511`.
* `sawtoothRow_range512` (one example): the points `512` to `519`.
* `sawtoothRow_range520` (one example): the points `520` to `527`.
* `sawtoothRow_range528` (one example): the points `528` to `535`.
* `sawtoothRow_range536` (one example): the points `536` to `543`.
* `sawtoothRow_range544` (one example): the points `544` to `551`.
* `sawtoothRow_range552` (one example): the points `552` to `559`.
* `sawtoothRow_range560` (one example): the points `560` to `567`.
* `sawtoothRow_range568` (one example): the points `568` to `575`.
* `sawtoothRow_range576` (one example): the points `576` to `583`.
* `sawtoothRow_range584` (one example): the points `584` to `591`.
* `sawtoothRow_range592` (one example): the points `592` to `599`.
* `sawtoothRow_range600` (one example): the points `600` to `607`.
* `sawtoothRow_range608` (one example): the points `608` to `615`.
* `sawtoothRow_range616` (one example): the points `616` to `623`.
* `sawtoothRow_range624` (one example): the points `624` to `631`.
* `sawtoothRow_range632` (one example): the points `632` to `639`.
* `sawtoothRow_range640` (one example): the points `640` to `647`.
* `sawtoothRow_range648` (one example): the points `648` to `655`.
* `sawtoothRow_range656` (one example): the points `656` to `663`.
* `sawtoothRow_range664` (one example): the points `664` to `671`.
* `sawtoothRow_range672` (one example): the points `672` to `679`.
* `sawtoothRow_range680` (one example): the points `680` to `687`.
* `sawtoothRow_range688` (one example): the points `688` to `695`.
* `sawtoothRow_range696` (one example): the points `696` to `703`.
* `sawtoothRow_range704` (one example): the points `704` to `711`.
* `sawtoothRow_range712` (one example): the points `712` to `719`.
* `sawtoothRow_range720` (one example): the points `720` to `727`.
* `sawtoothRow_range728` (one example): the points `728` to `735`.
* `sawtoothRow_range736` (one example): the points `736` to `743`.
* `sawtoothRow_range744` (one example): the points `744` to `751`.
* `sawtoothRow_range752` (one example): the points `752` to `759`.
* `sawtoothRow_range760` (one example): the points `760` to `767`.
* `sawtoothRow_range768` (one example): the points `768` to `775`.
* `sawtoothRow_range776` (one example): the points `776` to `783`.
* `sawtoothRow_range784` (one example): the points `784` to `791`.
* `sawtoothRow_range792` (one example): the points `792` to `799`.
* `sawtoothRow_range800` (one example): the points `800` to `807`.
* `sawtoothRow_range808` (one example): the points `808` to `815`.
* `sawtoothRow_range816` (one example): the points `816` to `823`.
* `sawtoothRow_range824` (one example): the points `824` to `831`.
* `sawtoothRow_range832` (one example): the points `832` to `839`.
* `sawtoothRow_range840` (one example): the points `840` to `847`.
* `sawtoothRow_range848` (one example): the points `848` to `855`.
* `sawtoothRow_range856` (one example): the points `856` to `863`.
* `sawtoothRow_range864` (one example): the points `864` to `871`.
* `sawtoothRow_range872` (one example): the points `872` to `879`.
* `sawtoothRow_range880` (one example): the points `880` to `887`.
* `sawtoothRow_range888` (one example): the points `888` to `895`.
* `sawtoothRow_range896` (one example): the points `896` to `903`.
* `sawtoothRow_range904` (one example): the points `904` to `911`.
* `sawtoothRow_range912` (one example): the points `912` to `919`.
* `sawtoothRow_range920` (one example): the points `920` to `927`.
* `sawtoothRow_range928` (one example): the points `928` to `935`.
* `sawtoothRow_range936` (one example): the points `936` to `943`.
* `sawtoothRow_range944` (one example): the points `944` to `951`.
* `sawtoothRow_range952` (one example): the points `952` to `959`.
* `sawtoothRow_range960` (one example): the points `960` to `967`.
* `sawtoothRow_range968` (one example): the points `968` to `975`.
* `sawtoothRow_range976` (one example): the points `976` to `983`.
* `sawtoothRow_range984` (one example): the points `984` to `991`.
* `sawtoothRow_range992` (one example): the points `992` to `999`.
* `sawtoothRow_range1000` (one example): the points `1000` to `1003`.
* `sawtoothRow_block0` (one example): the points `0` to `1003` together.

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

/-- The stored numbers of the points `0 ≤ m < 8` are their sawtooth word sums. -/
theorem sawtoothRow_range0 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 0 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `8 ≤ m < 16` are their sawtooth word sums. -/
theorem sawtoothRow_range8 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 8 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `16 ≤ m < 24` are their sawtooth word sums. -/
theorem sawtoothRow_range16 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 16 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `24 ≤ m < 32` are their sawtooth word sums. -/
theorem sawtoothRow_range24 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 24 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `32 ≤ m < 40` are their sawtooth word sums. -/
theorem sawtoothRow_range32 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 32 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `40 ≤ m < 48` are their sawtooth word sums. -/
theorem sawtoothRow_range40 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 40 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `48 ≤ m < 56` are their sawtooth word sums. -/
theorem sawtoothRow_range48 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 48 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `56 ≤ m < 64` are their sawtooth word sums. -/
theorem sawtoothRow_range56 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 56 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `64 ≤ m < 72` are their sawtooth word sums. -/
theorem sawtoothRow_range64 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 64 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `72 ≤ m < 80` are their sawtooth word sums. -/
theorem sawtoothRow_range72 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 72 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `80 ≤ m < 88` are their sawtooth word sums. -/
theorem sawtoothRow_range80 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 80 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `88 ≤ m < 96` are their sawtooth word sums. -/
theorem sawtoothRow_range88 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 88 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `96 ≤ m < 104` are their sawtooth word sums. -/
theorem sawtoothRow_range96 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 96 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `104 ≤ m < 112` are their sawtooth word sums. -/
theorem sawtoothRow_range104 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 104 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `112 ≤ m < 120` are their sawtooth word sums. -/
theorem sawtoothRow_range112 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 112 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `120 ≤ m < 128` are their sawtooth word sums. -/
theorem sawtoothRow_range120 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 120 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `128 ≤ m < 136` are their sawtooth word sums. -/
theorem sawtoothRow_range128 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 128 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `136 ≤ m < 144` are their sawtooth word sums. -/
theorem sawtoothRow_range136 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 136 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `144 ≤ m < 152` are their sawtooth word sums. -/
theorem sawtoothRow_range144 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 144 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `152 ≤ m < 160` are their sawtooth word sums. -/
theorem sawtoothRow_range152 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 152 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `160 ≤ m < 168` are their sawtooth word sums. -/
theorem sawtoothRow_range160 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 160 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `168 ≤ m < 176` are their sawtooth word sums. -/
theorem sawtoothRow_range168 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 168 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `176 ≤ m < 184` are their sawtooth word sums. -/
theorem sawtoothRow_range176 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 176 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `184 ≤ m < 192` are their sawtooth word sums. -/
theorem sawtoothRow_range184 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 184 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `192 ≤ m < 200` are their sawtooth word sums. -/
theorem sawtoothRow_range192 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 192 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `200 ≤ m < 208` are their sawtooth word sums. -/
theorem sawtoothRow_range200 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 200 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `208 ≤ m < 216` are their sawtooth word sums. -/
theorem sawtoothRow_range208 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 208 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `216 ≤ m < 224` are their sawtooth word sums. -/
theorem sawtoothRow_range216 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 216 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `224 ≤ m < 232` are their sawtooth word sums. -/
theorem sawtoothRow_range224 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 224 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `232 ≤ m < 240` are their sawtooth word sums. -/
theorem sawtoothRow_range232 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 232 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `240 ≤ m < 248` are their sawtooth word sums. -/
theorem sawtoothRow_range240 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 240 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `248 ≤ m < 256` are their sawtooth word sums. -/
theorem sawtoothRow_range248 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 248 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `256 ≤ m < 264` are their sawtooth word sums. -/
theorem sawtoothRow_range256 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 256 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `264 ≤ m < 272` are their sawtooth word sums. -/
theorem sawtoothRow_range264 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 264 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `272 ≤ m < 280` are their sawtooth word sums. -/
theorem sawtoothRow_range272 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 272 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `280 ≤ m < 288` are their sawtooth word sums. -/
theorem sawtoothRow_range280 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 280 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `288 ≤ m < 296` are their sawtooth word sums. -/
theorem sawtoothRow_range288 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 288 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `296 ≤ m < 304` are their sawtooth word sums. -/
theorem sawtoothRow_range296 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 296 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `304 ≤ m < 312` are their sawtooth word sums. -/
theorem sawtoothRow_range304 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 304 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `312 ≤ m < 320` are their sawtooth word sums. -/
theorem sawtoothRow_range312 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 312 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `320 ≤ m < 328` are their sawtooth word sums. -/
theorem sawtoothRow_range320 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 320 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `328 ≤ m < 336` are their sawtooth word sums. -/
theorem sawtoothRow_range328 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 328 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `336 ≤ m < 344` are their sawtooth word sums. -/
theorem sawtoothRow_range336 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 336 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `344 ≤ m < 352` are their sawtooth word sums. -/
theorem sawtoothRow_range344 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 344 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `352 ≤ m < 360` are their sawtooth word sums. -/
theorem sawtoothRow_range352 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 352 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `360 ≤ m < 368` are their sawtooth word sums. -/
theorem sawtoothRow_range360 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 360 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `368 ≤ m < 376` are their sawtooth word sums. -/
theorem sawtoothRow_range368 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 368 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `376 ≤ m < 384` are their sawtooth word sums. -/
theorem sawtoothRow_range376 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 376 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `384 ≤ m < 392` are their sawtooth word sums. -/
theorem sawtoothRow_range384 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 384 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `392 ≤ m < 400` are their sawtooth word sums. -/
theorem sawtoothRow_range392 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 392 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `400 ≤ m < 408` are their sawtooth word sums. -/
theorem sawtoothRow_range400 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 400 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `408 ≤ m < 416` are their sawtooth word sums. -/
theorem sawtoothRow_range408 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 408 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `416 ≤ m < 424` are their sawtooth word sums. -/
theorem sawtoothRow_range416 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 416 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `424 ≤ m < 432` are their sawtooth word sums. -/
theorem sawtoothRow_range424 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 424 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `432 ≤ m < 440` are their sawtooth word sums. -/
theorem sawtoothRow_range432 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 432 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `440 ≤ m < 448` are their sawtooth word sums. -/
theorem sawtoothRow_range440 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 440 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `448 ≤ m < 456` are their sawtooth word sums. -/
theorem sawtoothRow_range448 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 448 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `456 ≤ m < 464` are their sawtooth word sums. -/
theorem sawtoothRow_range456 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 456 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `464 ≤ m < 472` are their sawtooth word sums. -/
theorem sawtoothRow_range464 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 464 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `472 ≤ m < 480` are their sawtooth word sums. -/
theorem sawtoothRow_range472 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 472 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `480 ≤ m < 488` are their sawtooth word sums. -/
theorem sawtoothRow_range480 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 480 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `488 ≤ m < 496` are their sawtooth word sums. -/
theorem sawtoothRow_range488 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 488 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `496 ≤ m < 504` are their sawtooth word sums. -/
theorem sawtoothRow_range496 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 496 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `504 ≤ m < 512` are their sawtooth word sums. -/
theorem sawtoothRow_range504 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 504 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `512 ≤ m < 520` are their sawtooth word sums. -/
theorem sawtoothRow_range512 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 512 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `520 ≤ m < 528` are their sawtooth word sums. -/
theorem sawtoothRow_range520 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 520 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `528 ≤ m < 536` are their sawtooth word sums. -/
theorem sawtoothRow_range528 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 528 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `536 ≤ m < 544` are their sawtooth word sums. -/
theorem sawtoothRow_range536 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 536 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `544 ≤ m < 552` are their sawtooth word sums. -/
theorem sawtoothRow_range544 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 544 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `552 ≤ m < 560` are their sawtooth word sums. -/
theorem sawtoothRow_range552 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 552 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `560 ≤ m < 568` are their sawtooth word sums. -/
theorem sawtoothRow_range560 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 560 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `568 ≤ m < 576` are their sawtooth word sums. -/
theorem sawtoothRow_range568 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 568 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `576 ≤ m < 584` are their sawtooth word sums. -/
theorem sawtoothRow_range576 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 576 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `584 ≤ m < 592` are their sawtooth word sums. -/
theorem sawtoothRow_range584 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 584 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `592 ≤ m < 600` are their sawtooth word sums. -/
theorem sawtoothRow_range592 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 592 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `600 ≤ m < 608` are their sawtooth word sums. -/
theorem sawtoothRow_range600 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 600 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `608 ≤ m < 616` are their sawtooth word sums. -/
theorem sawtoothRow_range608 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 608 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `616 ≤ m < 624` are their sawtooth word sums. -/
theorem sawtoothRow_range616 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 616 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `624 ≤ m < 632` are their sawtooth word sums. -/
theorem sawtoothRow_range624 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 624 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `632 ≤ m < 640` are their sawtooth word sums. -/
theorem sawtoothRow_range632 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 632 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `640 ≤ m < 648` are their sawtooth word sums. -/
theorem sawtoothRow_range640 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 640 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `648 ≤ m < 656` are their sawtooth word sums. -/
theorem sawtoothRow_range648 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 648 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `656 ≤ m < 664` are their sawtooth word sums. -/
theorem sawtoothRow_range656 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 656 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `664 ≤ m < 672` are their sawtooth word sums. -/
theorem sawtoothRow_range664 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 664 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `672 ≤ m < 680` are their sawtooth word sums. -/
theorem sawtoothRow_range672 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 672 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `680 ≤ m < 688` are their sawtooth word sums. -/
theorem sawtoothRow_range680 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 680 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `688 ≤ m < 696` are their sawtooth word sums. -/
theorem sawtoothRow_range688 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 688 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `696 ≤ m < 704` are their sawtooth word sums. -/
theorem sawtoothRow_range696 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 696 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `704 ≤ m < 712` are their sawtooth word sums. -/
theorem sawtoothRow_range704 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 704 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `712 ≤ m < 720` are their sawtooth word sums. -/
theorem sawtoothRow_range712 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 712 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `720 ≤ m < 728` are their sawtooth word sums. -/
theorem sawtoothRow_range720 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 720 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `728 ≤ m < 736` are their sawtooth word sums. -/
theorem sawtoothRow_range728 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 728 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `736 ≤ m < 744` are their sawtooth word sums. -/
theorem sawtoothRow_range736 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 736 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `744 ≤ m < 752` are their sawtooth word sums. -/
theorem sawtoothRow_range744 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 744 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `752 ≤ m < 760` are their sawtooth word sums. -/
theorem sawtoothRow_range752 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 752 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `760 ≤ m < 768` are their sawtooth word sums. -/
theorem sawtoothRow_range760 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 760 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `768 ≤ m < 776` are their sawtooth word sums. -/
theorem sawtoothRow_range768 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 768 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `776 ≤ m < 784` are their sawtooth word sums. -/
theorem sawtoothRow_range776 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 776 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `784 ≤ m < 792` are their sawtooth word sums. -/
theorem sawtoothRow_range784 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 784 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `792 ≤ m < 800` are their sawtooth word sums. -/
theorem sawtoothRow_range792 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 792 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `800 ≤ m < 808` are their sawtooth word sums. -/
theorem sawtoothRow_range800 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 800 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `808 ≤ m < 816` are their sawtooth word sums. -/
theorem sawtoothRow_range808 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 808 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `816 ≤ m < 824` are their sawtooth word sums. -/
theorem sawtoothRow_range816 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 816 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `824 ≤ m < 832` are their sawtooth word sums. -/
theorem sawtoothRow_range824 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 824 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `832 ≤ m < 840` are their sawtooth word sums. -/
theorem sawtoothRow_range832 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 832 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `840 ≤ m < 848` are their sawtooth word sums. -/
theorem sawtoothRow_range840 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 840 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `848 ≤ m < 856` are their sawtooth word sums. -/
theorem sawtoothRow_range848 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 848 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `856 ≤ m < 864` are their sawtooth word sums. -/
theorem sawtoothRow_range856 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 856 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `864 ≤ m < 872` are their sawtooth word sums. -/
theorem sawtoothRow_range864 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 864 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `872 ≤ m < 880` are their sawtooth word sums. -/
theorem sawtoothRow_range872 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 872 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `880 ≤ m < 888` are their sawtooth word sums. -/
theorem sawtoothRow_range880 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 880 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `888 ≤ m < 896` are their sawtooth word sums. -/
theorem sawtoothRow_range888 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 888 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `896 ≤ m < 904` are their sawtooth word sums. -/
theorem sawtoothRow_range896 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 896 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `904 ≤ m < 912` are their sawtooth word sums. -/
theorem sawtoothRow_range904 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 904 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `912 ≤ m < 920` are their sawtooth word sums. -/
theorem sawtoothRow_range912 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 912 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `920 ≤ m < 928` are their sawtooth word sums. -/
theorem sawtoothRow_range920 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 920 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `928 ≤ m < 936` are their sawtooth word sums. -/
theorem sawtoothRow_range928 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 928 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `936 ≤ m < 944` are their sawtooth word sums. -/
theorem sawtoothRow_range936 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 936 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `944 ≤ m < 952` are their sawtooth word sums. -/
theorem sawtoothRow_range944 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 944 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `952 ≤ m < 960` are their sawtooth word sums. -/
theorem sawtoothRow_range952 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 952 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `960 ≤ m < 968` are their sawtooth word sums. -/
theorem sawtoothRow_range960 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 960 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `968 ≤ m < 976` are their sawtooth word sums. -/
theorem sawtoothRow_range968 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 968 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `976 ≤ m < 984` are their sawtooth word sums. -/
theorem sawtoothRow_range976 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 976 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `984 ≤ m < 992` are their sawtooth word sums. -/
theorem sawtoothRow_range984 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 984 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `992 ≤ m < 1000` are their sawtooth word sums. -/
theorem sawtoothRow_range992 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 992 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1000 ≤ m < 1004` are their sawtooth word sums. -/
theorem sawtoothRow_range1000 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1000 4 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `0 ≤ m < 1004` are their sawtooth word sums. -/
theorem sawtoothRow_block0 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 0 1004 := by
  have h0 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      0 16 := rangeAll_append sawtoothRow_range0 sawtoothRow_range8
  have h1 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      16 16 := rangeAll_append sawtoothRow_range16 sawtoothRow_range24
  have h2 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      32 16 := rangeAll_append sawtoothRow_range32 sawtoothRow_range40
  have h3 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      48 16 := rangeAll_append sawtoothRow_range48 sawtoothRow_range56
  have h4 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      64 16 := rangeAll_append sawtoothRow_range64 sawtoothRow_range72
  have h5 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      80 16 := rangeAll_append sawtoothRow_range80 sawtoothRow_range88
  have h6 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      96 16 := rangeAll_append sawtoothRow_range96 sawtoothRow_range104
  have h7 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      112 16 := rangeAll_append sawtoothRow_range112 sawtoothRow_range120
  have h8 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      128 16 := rangeAll_append sawtoothRow_range128 sawtoothRow_range136
  have h9 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      144 16 := rangeAll_append sawtoothRow_range144 sawtoothRow_range152
  have h10 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      160 16 := rangeAll_append sawtoothRow_range160 sawtoothRow_range168
  have h11 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      176 16 := rangeAll_append sawtoothRow_range176 sawtoothRow_range184
  have h12 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      192 16 := rangeAll_append sawtoothRow_range192 sawtoothRow_range200
  have h13 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      208 16 := rangeAll_append sawtoothRow_range208 sawtoothRow_range216
  have h14 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      224 16 := rangeAll_append sawtoothRow_range224 sawtoothRow_range232
  have h15 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      240 16 := rangeAll_append sawtoothRow_range240 sawtoothRow_range248
  have h16 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      256 16 := rangeAll_append sawtoothRow_range256 sawtoothRow_range264
  have h17 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      272 16 := rangeAll_append sawtoothRow_range272 sawtoothRow_range280
  have h18 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      288 16 := rangeAll_append sawtoothRow_range288 sawtoothRow_range296
  have h19 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      304 16 := rangeAll_append sawtoothRow_range304 sawtoothRow_range312
  have h20 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      320 16 := rangeAll_append sawtoothRow_range320 sawtoothRow_range328
  have h21 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      336 16 := rangeAll_append sawtoothRow_range336 sawtoothRow_range344
  have h22 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      352 16 := rangeAll_append sawtoothRow_range352 sawtoothRow_range360
  have h23 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      368 16 := rangeAll_append sawtoothRow_range368 sawtoothRow_range376
  have h24 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      384 16 := rangeAll_append sawtoothRow_range384 sawtoothRow_range392
  have h25 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      400 16 := rangeAll_append sawtoothRow_range400 sawtoothRow_range408
  have h26 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      416 16 := rangeAll_append sawtoothRow_range416 sawtoothRow_range424
  have h27 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      432 16 := rangeAll_append sawtoothRow_range432 sawtoothRow_range440
  have h28 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      448 16 := rangeAll_append sawtoothRow_range448 sawtoothRow_range456
  have h29 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      464 16 := rangeAll_append sawtoothRow_range464 sawtoothRow_range472
  have h30 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      480 16 := rangeAll_append sawtoothRow_range480 sawtoothRow_range488
  have h31 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      496 16 := rangeAll_append sawtoothRow_range496 sawtoothRow_range504
  have h32 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      512 16 := rangeAll_append sawtoothRow_range512 sawtoothRow_range520
  have h33 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      528 16 := rangeAll_append sawtoothRow_range528 sawtoothRow_range536
  have h34 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      544 16 := rangeAll_append sawtoothRow_range544 sawtoothRow_range552
  have h35 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      560 16 := rangeAll_append sawtoothRow_range560 sawtoothRow_range568
  have h36 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      576 16 := rangeAll_append sawtoothRow_range576 sawtoothRow_range584
  have h37 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      592 16 := rangeAll_append sawtoothRow_range592 sawtoothRow_range600
  have h38 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      608 16 := rangeAll_append sawtoothRow_range608 sawtoothRow_range616
  have h39 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      624 16 := rangeAll_append sawtoothRow_range624 sawtoothRow_range632
  have h40 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      640 16 := rangeAll_append sawtoothRow_range640 sawtoothRow_range648
  have h41 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      656 16 := rangeAll_append sawtoothRow_range656 sawtoothRow_range664
  have h42 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      672 16 := rangeAll_append sawtoothRow_range672 sawtoothRow_range680
  have h43 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      688 16 := rangeAll_append sawtoothRow_range688 sawtoothRow_range696
  have h44 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      704 16 := rangeAll_append sawtoothRow_range704 sawtoothRow_range712
  have h45 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      720 16 := rangeAll_append sawtoothRow_range720 sawtoothRow_range728
  have h46 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      736 16 := rangeAll_append sawtoothRow_range736 sawtoothRow_range744
  have h47 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      752 16 := rangeAll_append sawtoothRow_range752 sawtoothRow_range760
  have h48 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      768 16 := rangeAll_append sawtoothRow_range768 sawtoothRow_range776
  have h49 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      784 16 := rangeAll_append sawtoothRow_range784 sawtoothRow_range792
  have h50 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      800 16 := rangeAll_append sawtoothRow_range800 sawtoothRow_range808
  have h51 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      816 16 := rangeAll_append sawtoothRow_range816 sawtoothRow_range824
  have h52 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      832 16 := rangeAll_append sawtoothRow_range832 sawtoothRow_range840
  have h53 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      848 16 := rangeAll_append sawtoothRow_range848 sawtoothRow_range856
  have h54 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      864 16 := rangeAll_append sawtoothRow_range864 sawtoothRow_range872
  have h55 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      880 16 := rangeAll_append sawtoothRow_range880 sawtoothRow_range888
  have h56 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      896 16 := rangeAll_append sawtoothRow_range896 sawtoothRow_range904
  have h57 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      912 16 := rangeAll_append sawtoothRow_range912 sawtoothRow_range920
  have h58 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      928 16 := rangeAll_append sawtoothRow_range928 sawtoothRow_range936
  have h59 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      944 16 := rangeAll_append sawtoothRow_range944 sawtoothRow_range952
  have h60 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      960 16 := rangeAll_append sawtoothRow_range960 sawtoothRow_range968
  have h61 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      976 16 := rangeAll_append sawtoothRow_range976 sawtoothRow_range984
  have h62 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      992 12 := rangeAll_append sawtoothRow_range992 sawtoothRow_range1000
  have h63 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      0 32 := rangeAll_append h0 h1
  have h64 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      32 32 := rangeAll_append h2 h3
  have h65 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      64 32 := rangeAll_append h4 h5
  have h66 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      96 32 := rangeAll_append h6 h7
  have h67 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      128 32 := rangeAll_append h8 h9
  have h68 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      160 32 := rangeAll_append h10 h11
  have h69 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      192 32 := rangeAll_append h12 h13
  have h70 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      224 32 := rangeAll_append h14 h15
  have h71 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      256 32 := rangeAll_append h16 h17
  have h72 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      288 32 := rangeAll_append h18 h19
  have h73 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      320 32 := rangeAll_append h20 h21
  have h74 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      352 32 := rangeAll_append h22 h23
  have h75 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      384 32 := rangeAll_append h24 h25
  have h76 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      416 32 := rangeAll_append h26 h27
  have h77 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      448 32 := rangeAll_append h28 h29
  have h78 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      480 32 := rangeAll_append h30 h31
  have h79 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      512 32 := rangeAll_append h32 h33
  have h80 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      544 32 := rangeAll_append h34 h35
  have h81 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      576 32 := rangeAll_append h36 h37
  have h82 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      608 32 := rangeAll_append h38 h39
  have h83 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      640 32 := rangeAll_append h40 h41
  have h84 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      672 32 := rangeAll_append h42 h43
  have h85 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      704 32 := rangeAll_append h44 h45
  have h86 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      736 32 := rangeAll_append h46 h47
  have h87 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      768 32 := rangeAll_append h48 h49
  have h88 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      800 32 := rangeAll_append h50 h51
  have h89 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      832 32 := rangeAll_append h52 h53
  have h90 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      864 32 := rangeAll_append h54 h55
  have h91 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      896 32 := rangeAll_append h56 h57
  have h92 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      928 32 := rangeAll_append h58 h59
  have h93 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      960 32 := rangeAll_append h60 h61
  have h94 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      0 64 := rangeAll_append h63 h64
  have h95 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      64 64 := rangeAll_append h65 h66
  have h96 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      128 64 := rangeAll_append h67 h68
  have h97 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      192 64 := rangeAll_append h69 h70
  have h98 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      256 64 := rangeAll_append h71 h72
  have h99 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      320 64 := rangeAll_append h73 h74
  have h100 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      384 64 := rangeAll_append h75 h76
  have h101 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      448 64 := rangeAll_append h77 h78
  have h102 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      512 64 := rangeAll_append h79 h80
  have h103 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      576 64 := rangeAll_append h81 h82
  have h104 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      640 64 := rangeAll_append h83 h84
  have h105 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      704 64 := rangeAll_append h85 h86
  have h106 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      768 64 := rangeAll_append h87 h88
  have h107 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      832 64 := rangeAll_append h89 h90
  have h108 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      896 64 := rangeAll_append h91 h92
  have h109 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      960 44 := rangeAll_append h93 h62
  have h110 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      0 128 := rangeAll_append h94 h95
  have h111 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      128 128 := rangeAll_append h96 h97
  have h112 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      256 128 := rangeAll_append h98 h99
  have h113 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      384 128 := rangeAll_append h100 h101
  have h114 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      512 128 := rangeAll_append h102 h103
  have h115 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      640 128 := rangeAll_append h104 h105
  have h116 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      768 128 := rangeAll_append h106 h107
  have h117 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      896 108 := rangeAll_append h108 h109
  have h118 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      0 256 := rangeAll_append h110 h111
  have h119 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      256 256 := rangeAll_append h112 h113
  have h120 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      512 256 := rangeAll_append h114 h115
  have h121 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      768 236 := rangeAll_append h116 h117
  have h122 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      0 512 := rangeAll_append h118 h119
  have h123 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      512 492 := rangeAll_append h120 h121
  have h124 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      0 1004 := rangeAll_append h122 h123
  exact h124

end NavierStokes.Nonuniqueness.Exact.OddPairing
