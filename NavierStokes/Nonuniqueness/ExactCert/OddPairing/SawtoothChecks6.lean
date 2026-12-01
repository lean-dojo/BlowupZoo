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
# The stored sawtooth word sums are checked, points 6024 to 7027

## Motivation

Are the stored numbers of the points 6024 to 7027 the sawtooth word sums of these points?

## The idea

Yes. For each point the kernel evaluates `sawtoothWordSum` from the table of the mesh `2008`, a
sum of 4016 rounded quotients, and compares it with the stored number. One declaration tests
8 points, each point in a kernel statement of its own (`cega [fast, batch := 1]`).

## Main results

* `sawtoothRow_range6024` (one example): the points `6024` to `6031`.
* `sawtoothRow_range6032` (one example): the points `6032` to `6039`.
* `sawtoothRow_range6040` (one example): the points `6040` to `6047`.
* `sawtoothRow_range6048` (one example): the points `6048` to `6055`.
* `sawtoothRow_range6056` (one example): the points `6056` to `6063`.
* `sawtoothRow_range6064` (one example): the points `6064` to `6071`.
* `sawtoothRow_range6072` (one example): the points `6072` to `6079`.
* `sawtoothRow_range6080` (one example): the points `6080` to `6087`.
* `sawtoothRow_range6088` (one example): the points `6088` to `6095`.
* `sawtoothRow_range6096` (one example): the points `6096` to `6103`.
* `sawtoothRow_range6104` (one example): the points `6104` to `6111`.
* `sawtoothRow_range6112` (one example): the points `6112` to `6119`.
* `sawtoothRow_range6120` (one example): the points `6120` to `6127`.
* `sawtoothRow_range6128` (one example): the points `6128` to `6135`.
* `sawtoothRow_range6136` (one example): the points `6136` to `6143`.
* `sawtoothRow_range6144` (one example): the points `6144` to `6151`.
* `sawtoothRow_range6152` (one example): the points `6152` to `6159`.
* `sawtoothRow_range6160` (one example): the points `6160` to `6167`.
* `sawtoothRow_range6168` (one example): the points `6168` to `6175`.
* `sawtoothRow_range6176` (one example): the points `6176` to `6183`.
* `sawtoothRow_range6184` (one example): the points `6184` to `6191`.
* `sawtoothRow_range6192` (one example): the points `6192` to `6199`.
* `sawtoothRow_range6200` (one example): the points `6200` to `6207`.
* `sawtoothRow_range6208` (one example): the points `6208` to `6215`.
* `sawtoothRow_range6216` (one example): the points `6216` to `6223`.
* `sawtoothRow_range6224` (one example): the points `6224` to `6231`.
* `sawtoothRow_range6232` (one example): the points `6232` to `6239`.
* `sawtoothRow_range6240` (one example): the points `6240` to `6247`.
* `sawtoothRow_range6248` (one example): the points `6248` to `6255`.
* `sawtoothRow_range6256` (one example): the points `6256` to `6263`.
* `sawtoothRow_range6264` (one example): the points `6264` to `6271`.
* `sawtoothRow_range6272` (one example): the points `6272` to `6279`.
* `sawtoothRow_range6280` (one example): the points `6280` to `6287`.
* `sawtoothRow_range6288` (one example): the points `6288` to `6295`.
* `sawtoothRow_range6296` (one example): the points `6296` to `6303`.
* `sawtoothRow_range6304` (one example): the points `6304` to `6311`.
* `sawtoothRow_range6312` (one example): the points `6312` to `6319`.
* `sawtoothRow_range6320` (one example): the points `6320` to `6327`.
* `sawtoothRow_range6328` (one example): the points `6328` to `6335`.
* `sawtoothRow_range6336` (one example): the points `6336` to `6343`.
* `sawtoothRow_range6344` (one example): the points `6344` to `6351`.
* `sawtoothRow_range6352` (one example): the points `6352` to `6359`.
* `sawtoothRow_range6360` (one example): the points `6360` to `6367`.
* `sawtoothRow_range6368` (one example): the points `6368` to `6375`.
* `sawtoothRow_range6376` (one example): the points `6376` to `6383`.
* `sawtoothRow_range6384` (one example): the points `6384` to `6391`.
* `sawtoothRow_range6392` (one example): the points `6392` to `6399`.
* `sawtoothRow_range6400` (one example): the points `6400` to `6407`.
* `sawtoothRow_range6408` (one example): the points `6408` to `6415`.
* `sawtoothRow_range6416` (one example): the points `6416` to `6423`.
* `sawtoothRow_range6424` (one example): the points `6424` to `6431`.
* `sawtoothRow_range6432` (one example): the points `6432` to `6439`.
* `sawtoothRow_range6440` (one example): the points `6440` to `6447`.
* `sawtoothRow_range6448` (one example): the points `6448` to `6455`.
* `sawtoothRow_range6456` (one example): the points `6456` to `6463`.
* `sawtoothRow_range6464` (one example): the points `6464` to `6471`.
* `sawtoothRow_range6472` (one example): the points `6472` to `6479`.
* `sawtoothRow_range6480` (one example): the points `6480` to `6487`.
* `sawtoothRow_range6488` (one example): the points `6488` to `6495`.
* `sawtoothRow_range6496` (one example): the points `6496` to `6503`.
* `sawtoothRow_range6504` (one example): the points `6504` to `6511`.
* `sawtoothRow_range6512` (one example): the points `6512` to `6519`.
* `sawtoothRow_range6520` (one example): the points `6520` to `6527`.
* `sawtoothRow_range6528` (one example): the points `6528` to `6535`.
* `sawtoothRow_range6536` (one example): the points `6536` to `6543`.
* `sawtoothRow_range6544` (one example): the points `6544` to `6551`.
* `sawtoothRow_range6552` (one example): the points `6552` to `6559`.
* `sawtoothRow_range6560` (one example): the points `6560` to `6567`.
* `sawtoothRow_range6568` (one example): the points `6568` to `6575`.
* `sawtoothRow_range6576` (one example): the points `6576` to `6583`.
* `sawtoothRow_range6584` (one example): the points `6584` to `6591`.
* `sawtoothRow_range6592` (one example): the points `6592` to `6599`.
* `sawtoothRow_range6600` (one example): the points `6600` to `6607`.
* `sawtoothRow_range6608` (one example): the points `6608` to `6615`.
* `sawtoothRow_range6616` (one example): the points `6616` to `6623`.
* `sawtoothRow_range6624` (one example): the points `6624` to `6631`.
* `sawtoothRow_range6632` (one example): the points `6632` to `6639`.
* `sawtoothRow_range6640` (one example): the points `6640` to `6647`.
* `sawtoothRow_range6648` (one example): the points `6648` to `6655`.
* `sawtoothRow_range6656` (one example): the points `6656` to `6663`.
* `sawtoothRow_range6664` (one example): the points `6664` to `6671`.
* `sawtoothRow_range6672` (one example): the points `6672` to `6679`.
* `sawtoothRow_range6680` (one example): the points `6680` to `6687`.
* `sawtoothRow_range6688` (one example): the points `6688` to `6695`.
* `sawtoothRow_range6696` (one example): the points `6696` to `6703`.
* `sawtoothRow_range6704` (one example): the points `6704` to `6711`.
* `sawtoothRow_range6712` (one example): the points `6712` to `6719`.
* `sawtoothRow_range6720` (one example): the points `6720` to `6727`.
* `sawtoothRow_range6728` (one example): the points `6728` to `6735`.
* `sawtoothRow_range6736` (one example): the points `6736` to `6743`.
* `sawtoothRow_range6744` (one example): the points `6744` to `6751`.
* `sawtoothRow_range6752` (one example): the points `6752` to `6759`.
* `sawtoothRow_range6760` (one example): the points `6760` to `6767`.
* `sawtoothRow_range6768` (one example): the points `6768` to `6775`.
* `sawtoothRow_range6776` (one example): the points `6776` to `6783`.
* `sawtoothRow_range6784` (one example): the points `6784` to `6791`.
* `sawtoothRow_range6792` (one example): the points `6792` to `6799`.
* `sawtoothRow_range6800` (one example): the points `6800` to `6807`.
* `sawtoothRow_range6808` (one example): the points `6808` to `6815`.
* `sawtoothRow_range6816` (one example): the points `6816` to `6823`.
* `sawtoothRow_range6824` (one example): the points `6824` to `6831`.
* `sawtoothRow_range6832` (one example): the points `6832` to `6839`.
* `sawtoothRow_range6840` (one example): the points `6840` to `6847`.
* `sawtoothRow_range6848` (one example): the points `6848` to `6855`.
* `sawtoothRow_range6856` (one example): the points `6856` to `6863`.
* `sawtoothRow_range6864` (one example): the points `6864` to `6871`.
* `sawtoothRow_range6872` (one example): the points `6872` to `6879`.
* `sawtoothRow_range6880` (one example): the points `6880` to `6887`.
* `sawtoothRow_range6888` (one example): the points `6888` to `6895`.
* `sawtoothRow_range6896` (one example): the points `6896` to `6903`.
* `sawtoothRow_range6904` (one example): the points `6904` to `6911`.
* `sawtoothRow_range6912` (one example): the points `6912` to `6919`.
* `sawtoothRow_range6920` (one example): the points `6920` to `6927`.
* `sawtoothRow_range6928` (one example): the points `6928` to `6935`.
* `sawtoothRow_range6936` (one example): the points `6936` to `6943`.
* `sawtoothRow_range6944` (one example): the points `6944` to `6951`.
* `sawtoothRow_range6952` (one example): the points `6952` to `6959`.
* `sawtoothRow_range6960` (one example): the points `6960` to `6967`.
* `sawtoothRow_range6968` (one example): the points `6968` to `6975`.
* `sawtoothRow_range6976` (one example): the points `6976` to `6983`.
* `sawtoothRow_range6984` (one example): the points `6984` to `6991`.
* `sawtoothRow_range6992` (one example): the points `6992` to `6999`.
* `sawtoothRow_range7000` (one example): the points `7000` to `7007`.
* `sawtoothRow_range7008` (one example): the points `7008` to `7015`.
* `sawtoothRow_range7016` (one example): the points `7016` to `7023`.
* `sawtoothRow_range7024` (one example): the points `7024` to `7027`.
* `sawtoothRow_block6` (one example): the points `6024` to `7027` together.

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

/-- The stored numbers of the points `6024 ≤ m < 6032` are their sawtooth word sums. -/
theorem sawtoothRow_range6024 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6024 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6032 ≤ m < 6040` are their sawtooth word sums. -/
theorem sawtoothRow_range6032 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6032 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6040 ≤ m < 6048` are their sawtooth word sums. -/
theorem sawtoothRow_range6040 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6040 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6048 ≤ m < 6056` are their sawtooth word sums. -/
theorem sawtoothRow_range6048 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6048 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6056 ≤ m < 6064` are their sawtooth word sums. -/
theorem sawtoothRow_range6056 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6056 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6064 ≤ m < 6072` are their sawtooth word sums. -/
theorem sawtoothRow_range6064 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6064 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6072 ≤ m < 6080` are their sawtooth word sums. -/
theorem sawtoothRow_range6072 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6072 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6080 ≤ m < 6088` are their sawtooth word sums. -/
theorem sawtoothRow_range6080 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6080 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6088 ≤ m < 6096` are their sawtooth word sums. -/
theorem sawtoothRow_range6088 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6088 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6096 ≤ m < 6104` are their sawtooth word sums. -/
theorem sawtoothRow_range6096 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6096 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6104 ≤ m < 6112` are their sawtooth word sums. -/
theorem sawtoothRow_range6104 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6104 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6112 ≤ m < 6120` are their sawtooth word sums. -/
theorem sawtoothRow_range6112 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6112 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6120 ≤ m < 6128` are their sawtooth word sums. -/
theorem sawtoothRow_range6120 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6120 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6128 ≤ m < 6136` are their sawtooth word sums. -/
theorem sawtoothRow_range6128 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6128 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6136 ≤ m < 6144` are their sawtooth word sums. -/
theorem sawtoothRow_range6136 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6136 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6144 ≤ m < 6152` are their sawtooth word sums. -/
theorem sawtoothRow_range6144 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6144 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6152 ≤ m < 6160` are their sawtooth word sums. -/
theorem sawtoothRow_range6152 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6152 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6160 ≤ m < 6168` are their sawtooth word sums. -/
theorem sawtoothRow_range6160 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6160 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6168 ≤ m < 6176` are their sawtooth word sums. -/
theorem sawtoothRow_range6168 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6168 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6176 ≤ m < 6184` are their sawtooth word sums. -/
theorem sawtoothRow_range6176 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6176 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6184 ≤ m < 6192` are their sawtooth word sums. -/
theorem sawtoothRow_range6184 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6184 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6192 ≤ m < 6200` are their sawtooth word sums. -/
theorem sawtoothRow_range6192 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6192 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6200 ≤ m < 6208` are their sawtooth word sums. -/
theorem sawtoothRow_range6200 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6200 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6208 ≤ m < 6216` are their sawtooth word sums. -/
theorem sawtoothRow_range6208 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6208 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6216 ≤ m < 6224` are their sawtooth word sums. -/
theorem sawtoothRow_range6216 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6216 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6224 ≤ m < 6232` are their sawtooth word sums. -/
theorem sawtoothRow_range6224 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6224 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6232 ≤ m < 6240` are their sawtooth word sums. -/
theorem sawtoothRow_range6232 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6232 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6240 ≤ m < 6248` are their sawtooth word sums. -/
theorem sawtoothRow_range6240 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6240 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6248 ≤ m < 6256` are their sawtooth word sums. -/
theorem sawtoothRow_range6248 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6248 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6256 ≤ m < 6264` are their sawtooth word sums. -/
theorem sawtoothRow_range6256 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6256 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6264 ≤ m < 6272` are their sawtooth word sums. -/
theorem sawtoothRow_range6264 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6264 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6272 ≤ m < 6280` are their sawtooth word sums. -/
theorem sawtoothRow_range6272 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6272 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6280 ≤ m < 6288` are their sawtooth word sums. -/
theorem sawtoothRow_range6280 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6280 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6288 ≤ m < 6296` are their sawtooth word sums. -/
theorem sawtoothRow_range6288 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6288 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6296 ≤ m < 6304` are their sawtooth word sums. -/
theorem sawtoothRow_range6296 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6296 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6304 ≤ m < 6312` are their sawtooth word sums. -/
theorem sawtoothRow_range6304 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6304 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6312 ≤ m < 6320` are their sawtooth word sums. -/
theorem sawtoothRow_range6312 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6312 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6320 ≤ m < 6328` are their sawtooth word sums. -/
theorem sawtoothRow_range6320 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6320 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6328 ≤ m < 6336` are their sawtooth word sums. -/
theorem sawtoothRow_range6328 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6328 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6336 ≤ m < 6344` are their sawtooth word sums. -/
theorem sawtoothRow_range6336 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6336 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6344 ≤ m < 6352` are their sawtooth word sums. -/
theorem sawtoothRow_range6344 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6344 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6352 ≤ m < 6360` are their sawtooth word sums. -/
theorem sawtoothRow_range6352 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6352 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6360 ≤ m < 6368` are their sawtooth word sums. -/
theorem sawtoothRow_range6360 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6360 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6368 ≤ m < 6376` are their sawtooth word sums. -/
theorem sawtoothRow_range6368 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6368 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6376 ≤ m < 6384` are their sawtooth word sums. -/
theorem sawtoothRow_range6376 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6376 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6384 ≤ m < 6392` are their sawtooth word sums. -/
theorem sawtoothRow_range6384 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6384 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6392 ≤ m < 6400` are their sawtooth word sums. -/
theorem sawtoothRow_range6392 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6392 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6400 ≤ m < 6408` are their sawtooth word sums. -/
theorem sawtoothRow_range6400 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6400 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6408 ≤ m < 6416` are their sawtooth word sums. -/
theorem sawtoothRow_range6408 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6408 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6416 ≤ m < 6424` are their sawtooth word sums. -/
theorem sawtoothRow_range6416 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6416 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6424 ≤ m < 6432` are their sawtooth word sums. -/
theorem sawtoothRow_range6424 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6424 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6432 ≤ m < 6440` are their sawtooth word sums. -/
theorem sawtoothRow_range6432 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6432 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6440 ≤ m < 6448` are their sawtooth word sums. -/
theorem sawtoothRow_range6440 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6440 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6448 ≤ m < 6456` are their sawtooth word sums. -/
theorem sawtoothRow_range6448 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6448 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6456 ≤ m < 6464` are their sawtooth word sums. -/
theorem sawtoothRow_range6456 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6456 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6464 ≤ m < 6472` are their sawtooth word sums. -/
theorem sawtoothRow_range6464 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6464 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6472 ≤ m < 6480` are their sawtooth word sums. -/
theorem sawtoothRow_range6472 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6472 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6480 ≤ m < 6488` are their sawtooth word sums. -/
theorem sawtoothRow_range6480 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6480 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6488 ≤ m < 6496` are their sawtooth word sums. -/
theorem sawtoothRow_range6488 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6488 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6496 ≤ m < 6504` are their sawtooth word sums. -/
theorem sawtoothRow_range6496 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6496 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6504 ≤ m < 6512` are their sawtooth word sums. -/
theorem sawtoothRow_range6504 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6504 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6512 ≤ m < 6520` are their sawtooth word sums. -/
theorem sawtoothRow_range6512 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6512 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6520 ≤ m < 6528` are their sawtooth word sums. -/
theorem sawtoothRow_range6520 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6520 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6528 ≤ m < 6536` are their sawtooth word sums. -/
theorem sawtoothRow_range6528 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6528 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6536 ≤ m < 6544` are their sawtooth word sums. -/
theorem sawtoothRow_range6536 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6536 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6544 ≤ m < 6552` are their sawtooth word sums. -/
theorem sawtoothRow_range6544 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6544 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6552 ≤ m < 6560` are their sawtooth word sums. -/
theorem sawtoothRow_range6552 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6552 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6560 ≤ m < 6568` are their sawtooth word sums. -/
theorem sawtoothRow_range6560 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6560 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6568 ≤ m < 6576` are their sawtooth word sums. -/
theorem sawtoothRow_range6568 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6568 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6576 ≤ m < 6584` are their sawtooth word sums. -/
theorem sawtoothRow_range6576 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6576 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6584 ≤ m < 6592` are their sawtooth word sums. -/
theorem sawtoothRow_range6584 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6584 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6592 ≤ m < 6600` are their sawtooth word sums. -/
theorem sawtoothRow_range6592 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6592 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6600 ≤ m < 6608` are their sawtooth word sums. -/
theorem sawtoothRow_range6600 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6600 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6608 ≤ m < 6616` are their sawtooth word sums. -/
theorem sawtoothRow_range6608 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6608 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6616 ≤ m < 6624` are their sawtooth word sums. -/
theorem sawtoothRow_range6616 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6616 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6624 ≤ m < 6632` are their sawtooth word sums. -/
theorem sawtoothRow_range6624 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6624 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6632 ≤ m < 6640` are their sawtooth word sums. -/
theorem sawtoothRow_range6632 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6632 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6640 ≤ m < 6648` are their sawtooth word sums. -/
theorem sawtoothRow_range6640 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6640 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6648 ≤ m < 6656` are their sawtooth word sums. -/
theorem sawtoothRow_range6648 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6648 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6656 ≤ m < 6664` are their sawtooth word sums. -/
theorem sawtoothRow_range6656 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6656 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6664 ≤ m < 6672` are their sawtooth word sums. -/
theorem sawtoothRow_range6664 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6664 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6672 ≤ m < 6680` are their sawtooth word sums. -/
theorem sawtoothRow_range6672 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6672 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6680 ≤ m < 6688` are their sawtooth word sums. -/
theorem sawtoothRow_range6680 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6680 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6688 ≤ m < 6696` are their sawtooth word sums. -/
theorem sawtoothRow_range6688 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6688 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6696 ≤ m < 6704` are their sawtooth word sums. -/
theorem sawtoothRow_range6696 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6696 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6704 ≤ m < 6712` are their sawtooth word sums. -/
theorem sawtoothRow_range6704 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6704 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6712 ≤ m < 6720` are their sawtooth word sums. -/
theorem sawtoothRow_range6712 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6712 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6720 ≤ m < 6728` are their sawtooth word sums. -/
theorem sawtoothRow_range6720 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6720 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6728 ≤ m < 6736` are their sawtooth word sums. -/
theorem sawtoothRow_range6728 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6728 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6736 ≤ m < 6744` are their sawtooth word sums. -/
theorem sawtoothRow_range6736 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6736 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6744 ≤ m < 6752` are their sawtooth word sums. -/
theorem sawtoothRow_range6744 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6744 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6752 ≤ m < 6760` are their sawtooth word sums. -/
theorem sawtoothRow_range6752 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6752 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6760 ≤ m < 6768` are their sawtooth word sums. -/
theorem sawtoothRow_range6760 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6760 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6768 ≤ m < 6776` are their sawtooth word sums. -/
theorem sawtoothRow_range6768 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6768 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6776 ≤ m < 6784` are their sawtooth word sums. -/
theorem sawtoothRow_range6776 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6776 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6784 ≤ m < 6792` are their sawtooth word sums. -/
theorem sawtoothRow_range6784 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6784 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6792 ≤ m < 6800` are their sawtooth word sums. -/
theorem sawtoothRow_range6792 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6792 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6800 ≤ m < 6808` are their sawtooth word sums. -/
theorem sawtoothRow_range6800 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6800 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6808 ≤ m < 6816` are their sawtooth word sums. -/
theorem sawtoothRow_range6808 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6808 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6816 ≤ m < 6824` are their sawtooth word sums. -/
theorem sawtoothRow_range6816 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6816 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6824 ≤ m < 6832` are their sawtooth word sums. -/
theorem sawtoothRow_range6824 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6824 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6832 ≤ m < 6840` are their sawtooth word sums. -/
theorem sawtoothRow_range6832 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6832 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6840 ≤ m < 6848` are their sawtooth word sums. -/
theorem sawtoothRow_range6840 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6840 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6848 ≤ m < 6856` are their sawtooth word sums. -/
theorem sawtoothRow_range6848 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6848 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6856 ≤ m < 6864` are their sawtooth word sums. -/
theorem sawtoothRow_range6856 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6856 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6864 ≤ m < 6872` are their sawtooth word sums. -/
theorem sawtoothRow_range6864 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6864 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6872 ≤ m < 6880` are their sawtooth word sums. -/
theorem sawtoothRow_range6872 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6872 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6880 ≤ m < 6888` are their sawtooth word sums. -/
theorem sawtoothRow_range6880 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6880 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6888 ≤ m < 6896` are their sawtooth word sums. -/
theorem sawtoothRow_range6888 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6888 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6896 ≤ m < 6904` are their sawtooth word sums. -/
theorem sawtoothRow_range6896 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6896 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6904 ≤ m < 6912` are their sawtooth word sums. -/
theorem sawtoothRow_range6904 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6904 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6912 ≤ m < 6920` are their sawtooth word sums. -/
theorem sawtoothRow_range6912 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6912 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6920 ≤ m < 6928` are their sawtooth word sums. -/
theorem sawtoothRow_range6920 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6920 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6928 ≤ m < 6936` are their sawtooth word sums. -/
theorem sawtoothRow_range6928 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6928 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6936 ≤ m < 6944` are their sawtooth word sums. -/
theorem sawtoothRow_range6936 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6936 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6944 ≤ m < 6952` are their sawtooth word sums. -/
theorem sawtoothRow_range6944 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6944 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6952 ≤ m < 6960` are their sawtooth word sums. -/
theorem sawtoothRow_range6952 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6952 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6960 ≤ m < 6968` are their sawtooth word sums. -/
theorem sawtoothRow_range6960 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6960 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6968 ≤ m < 6976` are their sawtooth word sums. -/
theorem sawtoothRow_range6968 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6968 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6976 ≤ m < 6984` are their sawtooth word sums. -/
theorem sawtoothRow_range6976 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6976 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6984 ≤ m < 6992` are their sawtooth word sums. -/
theorem sawtoothRow_range6984 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6984 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6992 ≤ m < 7000` are their sawtooth word sums. -/
theorem sawtoothRow_range6992 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6992 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7000 ≤ m < 7008` are their sawtooth word sums. -/
theorem sawtoothRow_range7000 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7000 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7008 ≤ m < 7016` are their sawtooth word sums. -/
theorem sawtoothRow_range7008 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7008 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7016 ≤ m < 7024` are their sawtooth word sums. -/
theorem sawtoothRow_range7016 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7016 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7024 ≤ m < 7028` are their sawtooth word sums. -/
theorem sawtoothRow_range7024 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7024 4 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `6024 ≤ m < 7028` are their sawtooth word sums. -/
theorem sawtoothRow_block6 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 6024 1004 := by
  have h0 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6024 16 := rangeAll_append sawtoothRow_range6024 sawtoothRow_range6032
  have h1 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6040 16 := rangeAll_append sawtoothRow_range6040 sawtoothRow_range6048
  have h2 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6056 16 := rangeAll_append sawtoothRow_range6056 sawtoothRow_range6064
  have h3 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6072 16 := rangeAll_append sawtoothRow_range6072 sawtoothRow_range6080
  have h4 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6088 16 := rangeAll_append sawtoothRow_range6088 sawtoothRow_range6096
  have h5 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6104 16 := rangeAll_append sawtoothRow_range6104 sawtoothRow_range6112
  have h6 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6120 16 := rangeAll_append sawtoothRow_range6120 sawtoothRow_range6128
  have h7 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6136 16 := rangeAll_append sawtoothRow_range6136 sawtoothRow_range6144
  have h8 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6152 16 := rangeAll_append sawtoothRow_range6152 sawtoothRow_range6160
  have h9 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6168 16 := rangeAll_append sawtoothRow_range6168 sawtoothRow_range6176
  have h10 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6184 16 := rangeAll_append sawtoothRow_range6184 sawtoothRow_range6192
  have h11 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6200 16 := rangeAll_append sawtoothRow_range6200 sawtoothRow_range6208
  have h12 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6216 16 := rangeAll_append sawtoothRow_range6216 sawtoothRow_range6224
  have h13 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6232 16 := rangeAll_append sawtoothRow_range6232 sawtoothRow_range6240
  have h14 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6248 16 := rangeAll_append sawtoothRow_range6248 sawtoothRow_range6256
  have h15 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6264 16 := rangeAll_append sawtoothRow_range6264 sawtoothRow_range6272
  have h16 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6280 16 := rangeAll_append sawtoothRow_range6280 sawtoothRow_range6288
  have h17 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6296 16 := rangeAll_append sawtoothRow_range6296 sawtoothRow_range6304
  have h18 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6312 16 := rangeAll_append sawtoothRow_range6312 sawtoothRow_range6320
  have h19 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6328 16 := rangeAll_append sawtoothRow_range6328 sawtoothRow_range6336
  have h20 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6344 16 := rangeAll_append sawtoothRow_range6344 sawtoothRow_range6352
  have h21 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6360 16 := rangeAll_append sawtoothRow_range6360 sawtoothRow_range6368
  have h22 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6376 16 := rangeAll_append sawtoothRow_range6376 sawtoothRow_range6384
  have h23 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6392 16 := rangeAll_append sawtoothRow_range6392 sawtoothRow_range6400
  have h24 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6408 16 := rangeAll_append sawtoothRow_range6408 sawtoothRow_range6416
  have h25 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6424 16 := rangeAll_append sawtoothRow_range6424 sawtoothRow_range6432
  have h26 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6440 16 := rangeAll_append sawtoothRow_range6440 sawtoothRow_range6448
  have h27 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6456 16 := rangeAll_append sawtoothRow_range6456 sawtoothRow_range6464
  have h28 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6472 16 := rangeAll_append sawtoothRow_range6472 sawtoothRow_range6480
  have h29 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6488 16 := rangeAll_append sawtoothRow_range6488 sawtoothRow_range6496
  have h30 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6504 16 := rangeAll_append sawtoothRow_range6504 sawtoothRow_range6512
  have h31 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6520 16 := rangeAll_append sawtoothRow_range6520 sawtoothRow_range6528
  have h32 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6536 16 := rangeAll_append sawtoothRow_range6536 sawtoothRow_range6544
  have h33 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6552 16 := rangeAll_append sawtoothRow_range6552 sawtoothRow_range6560
  have h34 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6568 16 := rangeAll_append sawtoothRow_range6568 sawtoothRow_range6576
  have h35 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6584 16 := rangeAll_append sawtoothRow_range6584 sawtoothRow_range6592
  have h36 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6600 16 := rangeAll_append sawtoothRow_range6600 sawtoothRow_range6608
  have h37 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6616 16 := rangeAll_append sawtoothRow_range6616 sawtoothRow_range6624
  have h38 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6632 16 := rangeAll_append sawtoothRow_range6632 sawtoothRow_range6640
  have h39 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6648 16 := rangeAll_append sawtoothRow_range6648 sawtoothRow_range6656
  have h40 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6664 16 := rangeAll_append sawtoothRow_range6664 sawtoothRow_range6672
  have h41 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6680 16 := rangeAll_append sawtoothRow_range6680 sawtoothRow_range6688
  have h42 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6696 16 := rangeAll_append sawtoothRow_range6696 sawtoothRow_range6704
  have h43 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6712 16 := rangeAll_append sawtoothRow_range6712 sawtoothRow_range6720
  have h44 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6728 16 := rangeAll_append sawtoothRow_range6728 sawtoothRow_range6736
  have h45 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6744 16 := rangeAll_append sawtoothRow_range6744 sawtoothRow_range6752
  have h46 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6760 16 := rangeAll_append sawtoothRow_range6760 sawtoothRow_range6768
  have h47 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6776 16 := rangeAll_append sawtoothRow_range6776 sawtoothRow_range6784
  have h48 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6792 16 := rangeAll_append sawtoothRow_range6792 sawtoothRow_range6800
  have h49 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6808 16 := rangeAll_append sawtoothRow_range6808 sawtoothRow_range6816
  have h50 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6824 16 := rangeAll_append sawtoothRow_range6824 sawtoothRow_range6832
  have h51 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6840 16 := rangeAll_append sawtoothRow_range6840 sawtoothRow_range6848
  have h52 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6856 16 := rangeAll_append sawtoothRow_range6856 sawtoothRow_range6864
  have h53 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6872 16 := rangeAll_append sawtoothRow_range6872 sawtoothRow_range6880
  have h54 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6888 16 := rangeAll_append sawtoothRow_range6888 sawtoothRow_range6896
  have h55 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6904 16 := rangeAll_append sawtoothRow_range6904 sawtoothRow_range6912
  have h56 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6920 16 := rangeAll_append sawtoothRow_range6920 sawtoothRow_range6928
  have h57 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6936 16 := rangeAll_append sawtoothRow_range6936 sawtoothRow_range6944
  have h58 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6952 16 := rangeAll_append sawtoothRow_range6952 sawtoothRow_range6960
  have h59 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6968 16 := rangeAll_append sawtoothRow_range6968 sawtoothRow_range6976
  have h60 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6984 16 := rangeAll_append sawtoothRow_range6984 sawtoothRow_range6992
  have h61 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7000 16 := rangeAll_append sawtoothRow_range7000 sawtoothRow_range7008
  have h62 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7016 12 := rangeAll_append sawtoothRow_range7016 sawtoothRow_range7024
  have h63 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6024 32 := rangeAll_append h0 h1
  have h64 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6056 32 := rangeAll_append h2 h3
  have h65 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6088 32 := rangeAll_append h4 h5
  have h66 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6120 32 := rangeAll_append h6 h7
  have h67 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6152 32 := rangeAll_append h8 h9
  have h68 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6184 32 := rangeAll_append h10 h11
  have h69 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6216 32 := rangeAll_append h12 h13
  have h70 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6248 32 := rangeAll_append h14 h15
  have h71 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6280 32 := rangeAll_append h16 h17
  have h72 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6312 32 := rangeAll_append h18 h19
  have h73 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6344 32 := rangeAll_append h20 h21
  have h74 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6376 32 := rangeAll_append h22 h23
  have h75 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6408 32 := rangeAll_append h24 h25
  have h76 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6440 32 := rangeAll_append h26 h27
  have h77 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6472 32 := rangeAll_append h28 h29
  have h78 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6504 32 := rangeAll_append h30 h31
  have h79 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6536 32 := rangeAll_append h32 h33
  have h80 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6568 32 := rangeAll_append h34 h35
  have h81 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6600 32 := rangeAll_append h36 h37
  have h82 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6632 32 := rangeAll_append h38 h39
  have h83 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6664 32 := rangeAll_append h40 h41
  have h84 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6696 32 := rangeAll_append h42 h43
  have h85 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6728 32 := rangeAll_append h44 h45
  have h86 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6760 32 := rangeAll_append h46 h47
  have h87 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6792 32 := rangeAll_append h48 h49
  have h88 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6824 32 := rangeAll_append h50 h51
  have h89 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6856 32 := rangeAll_append h52 h53
  have h90 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6888 32 := rangeAll_append h54 h55
  have h91 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6920 32 := rangeAll_append h56 h57
  have h92 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6952 32 := rangeAll_append h58 h59
  have h93 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6984 32 := rangeAll_append h60 h61
  have h94 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6024 64 := rangeAll_append h63 h64
  have h95 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6088 64 := rangeAll_append h65 h66
  have h96 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6152 64 := rangeAll_append h67 h68
  have h97 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6216 64 := rangeAll_append h69 h70
  have h98 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6280 64 := rangeAll_append h71 h72
  have h99 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6344 64 := rangeAll_append h73 h74
  have h100 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6408 64 := rangeAll_append h75 h76
  have h101 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6472 64 := rangeAll_append h77 h78
  have h102 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6536 64 := rangeAll_append h79 h80
  have h103 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6600 64 := rangeAll_append h81 h82
  have h104 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6664 64 := rangeAll_append h83 h84
  have h105 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6728 64 := rangeAll_append h85 h86
  have h106 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6792 64 := rangeAll_append h87 h88
  have h107 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6856 64 := rangeAll_append h89 h90
  have h108 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6920 64 := rangeAll_append h91 h92
  have h109 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6984 44 := rangeAll_append h93 h62
  have h110 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6024 128 := rangeAll_append h94 h95
  have h111 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6152 128 := rangeAll_append h96 h97
  have h112 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6280 128 := rangeAll_append h98 h99
  have h113 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6408 128 := rangeAll_append h100 h101
  have h114 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6536 128 := rangeAll_append h102 h103
  have h115 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6664 128 := rangeAll_append h104 h105
  have h116 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6792 128 := rangeAll_append h106 h107
  have h117 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6920 108 := rangeAll_append h108 h109
  have h118 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6024 256 := rangeAll_append h110 h111
  have h119 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6280 256 := rangeAll_append h112 h113
  have h120 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6536 256 := rangeAll_append h114 h115
  have h121 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6792 236 := rangeAll_append h116 h117
  have h122 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6024 512 := rangeAll_append h118 h119
  have h123 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6536 492 := rangeAll_append h120 h121
  have h124 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      6024 1004 := rangeAll_append h122 h123
  exact h124

end NavierStokes.Nonuniqueness.Exact.OddPairing
