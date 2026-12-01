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
# The stored sawtooth word sums are checked, points 7028 to 8031

## Motivation

Are the stored numbers of the points 7028 to 8031 the sawtooth word sums of these points?

## The idea

Yes. For each point the kernel evaluates `sawtoothWordSum` from the table of the mesh `2008`, a
sum of 4016 rounded quotients, and compares it with the stored number. One declaration tests
8 points, each point in a kernel statement of its own (`cega [fast, batch := 1]`).

## Main results

* `sawtoothRow_range7028` (one example): the points `7028` to `7035`.
* `sawtoothRow_range7036` (one example): the points `7036` to `7043`.
* `sawtoothRow_range7044` (one example): the points `7044` to `7051`.
* `sawtoothRow_range7052` (one example): the points `7052` to `7059`.
* `sawtoothRow_range7060` (one example): the points `7060` to `7067`.
* `sawtoothRow_range7068` (one example): the points `7068` to `7075`.
* `sawtoothRow_range7076` (one example): the points `7076` to `7083`.
* `sawtoothRow_range7084` (one example): the points `7084` to `7091`.
* `sawtoothRow_range7092` (one example): the points `7092` to `7099`.
* `sawtoothRow_range7100` (one example): the points `7100` to `7107`.
* `sawtoothRow_range7108` (one example): the points `7108` to `7115`.
* `sawtoothRow_range7116` (one example): the points `7116` to `7123`.
* `sawtoothRow_range7124` (one example): the points `7124` to `7131`.
* `sawtoothRow_range7132` (one example): the points `7132` to `7139`.
* `sawtoothRow_range7140` (one example): the points `7140` to `7147`.
* `sawtoothRow_range7148` (one example): the points `7148` to `7155`.
* `sawtoothRow_range7156` (one example): the points `7156` to `7163`.
* `sawtoothRow_range7164` (one example): the points `7164` to `7171`.
* `sawtoothRow_range7172` (one example): the points `7172` to `7179`.
* `sawtoothRow_range7180` (one example): the points `7180` to `7187`.
* `sawtoothRow_range7188` (one example): the points `7188` to `7195`.
* `sawtoothRow_range7196` (one example): the points `7196` to `7203`.
* `sawtoothRow_range7204` (one example): the points `7204` to `7211`.
* `sawtoothRow_range7212` (one example): the points `7212` to `7219`.
* `sawtoothRow_range7220` (one example): the points `7220` to `7227`.
* `sawtoothRow_range7228` (one example): the points `7228` to `7235`.
* `sawtoothRow_range7236` (one example): the points `7236` to `7243`.
* `sawtoothRow_range7244` (one example): the points `7244` to `7251`.
* `sawtoothRow_range7252` (one example): the points `7252` to `7259`.
* `sawtoothRow_range7260` (one example): the points `7260` to `7267`.
* `sawtoothRow_range7268` (one example): the points `7268` to `7275`.
* `sawtoothRow_range7276` (one example): the points `7276` to `7283`.
* `sawtoothRow_range7284` (one example): the points `7284` to `7291`.
* `sawtoothRow_range7292` (one example): the points `7292` to `7299`.
* `sawtoothRow_range7300` (one example): the points `7300` to `7307`.
* `sawtoothRow_range7308` (one example): the points `7308` to `7315`.
* `sawtoothRow_range7316` (one example): the points `7316` to `7323`.
* `sawtoothRow_range7324` (one example): the points `7324` to `7331`.
* `sawtoothRow_range7332` (one example): the points `7332` to `7339`.
* `sawtoothRow_range7340` (one example): the points `7340` to `7347`.
* `sawtoothRow_range7348` (one example): the points `7348` to `7355`.
* `sawtoothRow_range7356` (one example): the points `7356` to `7363`.
* `sawtoothRow_range7364` (one example): the points `7364` to `7371`.
* `sawtoothRow_range7372` (one example): the points `7372` to `7379`.
* `sawtoothRow_range7380` (one example): the points `7380` to `7387`.
* `sawtoothRow_range7388` (one example): the points `7388` to `7395`.
* `sawtoothRow_range7396` (one example): the points `7396` to `7403`.
* `sawtoothRow_range7404` (one example): the points `7404` to `7411`.
* `sawtoothRow_range7412` (one example): the points `7412` to `7419`.
* `sawtoothRow_range7420` (one example): the points `7420` to `7427`.
* `sawtoothRow_range7428` (one example): the points `7428` to `7435`.
* `sawtoothRow_range7436` (one example): the points `7436` to `7443`.
* `sawtoothRow_range7444` (one example): the points `7444` to `7451`.
* `sawtoothRow_range7452` (one example): the points `7452` to `7459`.
* `sawtoothRow_range7460` (one example): the points `7460` to `7467`.
* `sawtoothRow_range7468` (one example): the points `7468` to `7475`.
* `sawtoothRow_range7476` (one example): the points `7476` to `7483`.
* `sawtoothRow_range7484` (one example): the points `7484` to `7491`.
* `sawtoothRow_range7492` (one example): the points `7492` to `7499`.
* `sawtoothRow_range7500` (one example): the points `7500` to `7507`.
* `sawtoothRow_range7508` (one example): the points `7508` to `7515`.
* `sawtoothRow_range7516` (one example): the points `7516` to `7523`.
* `sawtoothRow_range7524` (one example): the points `7524` to `7531`.
* `sawtoothRow_range7532` (one example): the points `7532` to `7539`.
* `sawtoothRow_range7540` (one example): the points `7540` to `7547`.
* `sawtoothRow_range7548` (one example): the points `7548` to `7555`.
* `sawtoothRow_range7556` (one example): the points `7556` to `7563`.
* `sawtoothRow_range7564` (one example): the points `7564` to `7571`.
* `sawtoothRow_range7572` (one example): the points `7572` to `7579`.
* `sawtoothRow_range7580` (one example): the points `7580` to `7587`.
* `sawtoothRow_range7588` (one example): the points `7588` to `7595`.
* `sawtoothRow_range7596` (one example): the points `7596` to `7603`.
* `sawtoothRow_range7604` (one example): the points `7604` to `7611`.
* `sawtoothRow_range7612` (one example): the points `7612` to `7619`.
* `sawtoothRow_range7620` (one example): the points `7620` to `7627`.
* `sawtoothRow_range7628` (one example): the points `7628` to `7635`.
* `sawtoothRow_range7636` (one example): the points `7636` to `7643`.
* `sawtoothRow_range7644` (one example): the points `7644` to `7651`.
* `sawtoothRow_range7652` (one example): the points `7652` to `7659`.
* `sawtoothRow_range7660` (one example): the points `7660` to `7667`.
* `sawtoothRow_range7668` (one example): the points `7668` to `7675`.
* `sawtoothRow_range7676` (one example): the points `7676` to `7683`.
* `sawtoothRow_range7684` (one example): the points `7684` to `7691`.
* `sawtoothRow_range7692` (one example): the points `7692` to `7699`.
* `sawtoothRow_range7700` (one example): the points `7700` to `7707`.
* `sawtoothRow_range7708` (one example): the points `7708` to `7715`.
* `sawtoothRow_range7716` (one example): the points `7716` to `7723`.
* `sawtoothRow_range7724` (one example): the points `7724` to `7731`.
* `sawtoothRow_range7732` (one example): the points `7732` to `7739`.
* `sawtoothRow_range7740` (one example): the points `7740` to `7747`.
* `sawtoothRow_range7748` (one example): the points `7748` to `7755`.
* `sawtoothRow_range7756` (one example): the points `7756` to `7763`.
* `sawtoothRow_range7764` (one example): the points `7764` to `7771`.
* `sawtoothRow_range7772` (one example): the points `7772` to `7779`.
* `sawtoothRow_range7780` (one example): the points `7780` to `7787`.
* `sawtoothRow_range7788` (one example): the points `7788` to `7795`.
* `sawtoothRow_range7796` (one example): the points `7796` to `7803`.
* `sawtoothRow_range7804` (one example): the points `7804` to `7811`.
* `sawtoothRow_range7812` (one example): the points `7812` to `7819`.
* `sawtoothRow_range7820` (one example): the points `7820` to `7827`.
* `sawtoothRow_range7828` (one example): the points `7828` to `7835`.
* `sawtoothRow_range7836` (one example): the points `7836` to `7843`.
* `sawtoothRow_range7844` (one example): the points `7844` to `7851`.
* `sawtoothRow_range7852` (one example): the points `7852` to `7859`.
* `sawtoothRow_range7860` (one example): the points `7860` to `7867`.
* `sawtoothRow_range7868` (one example): the points `7868` to `7875`.
* `sawtoothRow_range7876` (one example): the points `7876` to `7883`.
* `sawtoothRow_range7884` (one example): the points `7884` to `7891`.
* `sawtoothRow_range7892` (one example): the points `7892` to `7899`.
* `sawtoothRow_range7900` (one example): the points `7900` to `7907`.
* `sawtoothRow_range7908` (one example): the points `7908` to `7915`.
* `sawtoothRow_range7916` (one example): the points `7916` to `7923`.
* `sawtoothRow_range7924` (one example): the points `7924` to `7931`.
* `sawtoothRow_range7932` (one example): the points `7932` to `7939`.
* `sawtoothRow_range7940` (one example): the points `7940` to `7947`.
* `sawtoothRow_range7948` (one example): the points `7948` to `7955`.
* `sawtoothRow_range7956` (one example): the points `7956` to `7963`.
* `sawtoothRow_range7964` (one example): the points `7964` to `7971`.
* `sawtoothRow_range7972` (one example): the points `7972` to `7979`.
* `sawtoothRow_range7980` (one example): the points `7980` to `7987`.
* `sawtoothRow_range7988` (one example): the points `7988` to `7995`.
* `sawtoothRow_range7996` (one example): the points `7996` to `8003`.
* `sawtoothRow_range8004` (one example): the points `8004` to `8011`.
* `sawtoothRow_range8012` (one example): the points `8012` to `8019`.
* `sawtoothRow_range8020` (one example): the points `8020` to `8027`.
* `sawtoothRow_range8028` (one example): the points `8028` to `8031`.
* `sawtoothRow_block7` (one example): the points `7028` to `8031` together.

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

/-- The stored numbers of the points `7028 ≤ m < 7036` are their sawtooth word sums. -/
theorem sawtoothRow_range7028 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7028 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7036 ≤ m < 7044` are their sawtooth word sums. -/
theorem sawtoothRow_range7036 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7036 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7044 ≤ m < 7052` are their sawtooth word sums. -/
theorem sawtoothRow_range7044 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7044 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7052 ≤ m < 7060` are their sawtooth word sums. -/
theorem sawtoothRow_range7052 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7052 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7060 ≤ m < 7068` are their sawtooth word sums. -/
theorem sawtoothRow_range7060 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7060 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7068 ≤ m < 7076` are their sawtooth word sums. -/
theorem sawtoothRow_range7068 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7068 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7076 ≤ m < 7084` are their sawtooth word sums. -/
theorem sawtoothRow_range7076 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7076 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7084 ≤ m < 7092` are their sawtooth word sums. -/
theorem sawtoothRow_range7084 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7084 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7092 ≤ m < 7100` are their sawtooth word sums. -/
theorem sawtoothRow_range7092 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7092 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7100 ≤ m < 7108` are their sawtooth word sums. -/
theorem sawtoothRow_range7100 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7100 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7108 ≤ m < 7116` are their sawtooth word sums. -/
theorem sawtoothRow_range7108 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7108 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7116 ≤ m < 7124` are their sawtooth word sums. -/
theorem sawtoothRow_range7116 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7116 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7124 ≤ m < 7132` are their sawtooth word sums. -/
theorem sawtoothRow_range7124 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7124 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7132 ≤ m < 7140` are their sawtooth word sums. -/
theorem sawtoothRow_range7132 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7132 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7140 ≤ m < 7148` are their sawtooth word sums. -/
theorem sawtoothRow_range7140 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7140 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7148 ≤ m < 7156` are their sawtooth word sums. -/
theorem sawtoothRow_range7148 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7148 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7156 ≤ m < 7164` are their sawtooth word sums. -/
theorem sawtoothRow_range7156 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7156 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7164 ≤ m < 7172` are their sawtooth word sums. -/
theorem sawtoothRow_range7164 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7164 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7172 ≤ m < 7180` are their sawtooth word sums. -/
theorem sawtoothRow_range7172 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7172 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7180 ≤ m < 7188` are their sawtooth word sums. -/
theorem sawtoothRow_range7180 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7180 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7188 ≤ m < 7196` are their sawtooth word sums. -/
theorem sawtoothRow_range7188 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7188 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7196 ≤ m < 7204` are their sawtooth word sums. -/
theorem sawtoothRow_range7196 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7196 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7204 ≤ m < 7212` are their sawtooth word sums. -/
theorem sawtoothRow_range7204 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7204 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7212 ≤ m < 7220` are their sawtooth word sums. -/
theorem sawtoothRow_range7212 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7212 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7220 ≤ m < 7228` are their sawtooth word sums. -/
theorem sawtoothRow_range7220 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7220 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7228 ≤ m < 7236` are their sawtooth word sums. -/
theorem sawtoothRow_range7228 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7228 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7236 ≤ m < 7244` are their sawtooth word sums. -/
theorem sawtoothRow_range7236 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7236 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7244 ≤ m < 7252` are their sawtooth word sums. -/
theorem sawtoothRow_range7244 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7244 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7252 ≤ m < 7260` are their sawtooth word sums. -/
theorem sawtoothRow_range7252 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7252 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7260 ≤ m < 7268` are their sawtooth word sums. -/
theorem sawtoothRow_range7260 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7260 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7268 ≤ m < 7276` are their sawtooth word sums. -/
theorem sawtoothRow_range7268 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7268 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7276 ≤ m < 7284` are their sawtooth word sums. -/
theorem sawtoothRow_range7276 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7276 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7284 ≤ m < 7292` are their sawtooth word sums. -/
theorem sawtoothRow_range7284 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7284 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7292 ≤ m < 7300` are their sawtooth word sums. -/
theorem sawtoothRow_range7292 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7292 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7300 ≤ m < 7308` are their sawtooth word sums. -/
theorem sawtoothRow_range7300 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7300 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7308 ≤ m < 7316` are their sawtooth word sums. -/
theorem sawtoothRow_range7308 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7308 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7316 ≤ m < 7324` are their sawtooth word sums. -/
theorem sawtoothRow_range7316 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7316 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7324 ≤ m < 7332` are their sawtooth word sums. -/
theorem sawtoothRow_range7324 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7324 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7332 ≤ m < 7340` are their sawtooth word sums. -/
theorem sawtoothRow_range7332 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7332 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7340 ≤ m < 7348` are their sawtooth word sums. -/
theorem sawtoothRow_range7340 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7340 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7348 ≤ m < 7356` are their sawtooth word sums. -/
theorem sawtoothRow_range7348 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7348 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7356 ≤ m < 7364` are their sawtooth word sums. -/
theorem sawtoothRow_range7356 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7356 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7364 ≤ m < 7372` are their sawtooth word sums. -/
theorem sawtoothRow_range7364 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7364 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7372 ≤ m < 7380` are their sawtooth word sums. -/
theorem sawtoothRow_range7372 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7372 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7380 ≤ m < 7388` are their sawtooth word sums. -/
theorem sawtoothRow_range7380 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7380 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7388 ≤ m < 7396` are their sawtooth word sums. -/
theorem sawtoothRow_range7388 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7388 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7396 ≤ m < 7404` are their sawtooth word sums. -/
theorem sawtoothRow_range7396 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7396 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7404 ≤ m < 7412` are their sawtooth word sums. -/
theorem sawtoothRow_range7404 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7404 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7412 ≤ m < 7420` are their sawtooth word sums. -/
theorem sawtoothRow_range7412 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7412 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7420 ≤ m < 7428` are their sawtooth word sums. -/
theorem sawtoothRow_range7420 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7420 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7428 ≤ m < 7436` are their sawtooth word sums. -/
theorem sawtoothRow_range7428 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7428 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7436 ≤ m < 7444` are their sawtooth word sums. -/
theorem sawtoothRow_range7436 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7436 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7444 ≤ m < 7452` are their sawtooth word sums. -/
theorem sawtoothRow_range7444 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7444 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7452 ≤ m < 7460` are their sawtooth word sums. -/
theorem sawtoothRow_range7452 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7452 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7460 ≤ m < 7468` are their sawtooth word sums. -/
theorem sawtoothRow_range7460 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7460 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7468 ≤ m < 7476` are their sawtooth word sums. -/
theorem sawtoothRow_range7468 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7468 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7476 ≤ m < 7484` are their sawtooth word sums. -/
theorem sawtoothRow_range7476 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7476 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7484 ≤ m < 7492` are their sawtooth word sums. -/
theorem sawtoothRow_range7484 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7484 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7492 ≤ m < 7500` are their sawtooth word sums. -/
theorem sawtoothRow_range7492 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7492 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7500 ≤ m < 7508` are their sawtooth word sums. -/
theorem sawtoothRow_range7500 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7500 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7508 ≤ m < 7516` are their sawtooth word sums. -/
theorem sawtoothRow_range7508 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7508 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7516 ≤ m < 7524` are their sawtooth word sums. -/
theorem sawtoothRow_range7516 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7516 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7524 ≤ m < 7532` are their sawtooth word sums. -/
theorem sawtoothRow_range7524 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7524 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7532 ≤ m < 7540` are their sawtooth word sums. -/
theorem sawtoothRow_range7532 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7532 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7540 ≤ m < 7548` are their sawtooth word sums. -/
theorem sawtoothRow_range7540 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7540 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7548 ≤ m < 7556` are their sawtooth word sums. -/
theorem sawtoothRow_range7548 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7548 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7556 ≤ m < 7564` are their sawtooth word sums. -/
theorem sawtoothRow_range7556 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7556 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7564 ≤ m < 7572` are their sawtooth word sums. -/
theorem sawtoothRow_range7564 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7564 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7572 ≤ m < 7580` are their sawtooth word sums. -/
theorem sawtoothRow_range7572 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7572 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7580 ≤ m < 7588` are their sawtooth word sums. -/
theorem sawtoothRow_range7580 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7580 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7588 ≤ m < 7596` are their sawtooth word sums. -/
theorem sawtoothRow_range7588 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7588 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7596 ≤ m < 7604` are their sawtooth word sums. -/
theorem sawtoothRow_range7596 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7596 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7604 ≤ m < 7612` are their sawtooth word sums. -/
theorem sawtoothRow_range7604 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7604 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7612 ≤ m < 7620` are their sawtooth word sums. -/
theorem sawtoothRow_range7612 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7612 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7620 ≤ m < 7628` are their sawtooth word sums. -/
theorem sawtoothRow_range7620 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7620 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7628 ≤ m < 7636` are their sawtooth word sums. -/
theorem sawtoothRow_range7628 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7628 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7636 ≤ m < 7644` are their sawtooth word sums. -/
theorem sawtoothRow_range7636 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7636 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7644 ≤ m < 7652` are their sawtooth word sums. -/
theorem sawtoothRow_range7644 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7644 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7652 ≤ m < 7660` are their sawtooth word sums. -/
theorem sawtoothRow_range7652 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7652 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7660 ≤ m < 7668` are their sawtooth word sums. -/
theorem sawtoothRow_range7660 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7660 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7668 ≤ m < 7676` are their sawtooth word sums. -/
theorem sawtoothRow_range7668 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7668 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7676 ≤ m < 7684` are their sawtooth word sums. -/
theorem sawtoothRow_range7676 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7676 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7684 ≤ m < 7692` are their sawtooth word sums. -/
theorem sawtoothRow_range7684 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7684 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7692 ≤ m < 7700` are their sawtooth word sums. -/
theorem sawtoothRow_range7692 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7692 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7700 ≤ m < 7708` are their sawtooth word sums. -/
theorem sawtoothRow_range7700 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7700 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7708 ≤ m < 7716` are their sawtooth word sums. -/
theorem sawtoothRow_range7708 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7708 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7716 ≤ m < 7724` are their sawtooth word sums. -/
theorem sawtoothRow_range7716 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7716 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7724 ≤ m < 7732` are their sawtooth word sums. -/
theorem sawtoothRow_range7724 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7724 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7732 ≤ m < 7740` are their sawtooth word sums. -/
theorem sawtoothRow_range7732 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7732 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7740 ≤ m < 7748` are their sawtooth word sums. -/
theorem sawtoothRow_range7740 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7740 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7748 ≤ m < 7756` are their sawtooth word sums. -/
theorem sawtoothRow_range7748 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7748 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7756 ≤ m < 7764` are their sawtooth word sums. -/
theorem sawtoothRow_range7756 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7756 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7764 ≤ m < 7772` are their sawtooth word sums. -/
theorem sawtoothRow_range7764 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7764 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7772 ≤ m < 7780` are their sawtooth word sums. -/
theorem sawtoothRow_range7772 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7772 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7780 ≤ m < 7788` are their sawtooth word sums. -/
theorem sawtoothRow_range7780 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7780 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7788 ≤ m < 7796` are their sawtooth word sums. -/
theorem sawtoothRow_range7788 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7788 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7796 ≤ m < 7804` are their sawtooth word sums. -/
theorem sawtoothRow_range7796 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7796 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7804 ≤ m < 7812` are their sawtooth word sums. -/
theorem sawtoothRow_range7804 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7804 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7812 ≤ m < 7820` are their sawtooth word sums. -/
theorem sawtoothRow_range7812 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7812 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7820 ≤ m < 7828` are their sawtooth word sums. -/
theorem sawtoothRow_range7820 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7820 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7828 ≤ m < 7836` are their sawtooth word sums. -/
theorem sawtoothRow_range7828 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7828 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7836 ≤ m < 7844` are their sawtooth word sums. -/
theorem sawtoothRow_range7836 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7836 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7844 ≤ m < 7852` are their sawtooth word sums. -/
theorem sawtoothRow_range7844 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7844 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7852 ≤ m < 7860` are their sawtooth word sums. -/
theorem sawtoothRow_range7852 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7852 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7860 ≤ m < 7868` are their sawtooth word sums. -/
theorem sawtoothRow_range7860 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7860 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7868 ≤ m < 7876` are their sawtooth word sums. -/
theorem sawtoothRow_range7868 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7868 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7876 ≤ m < 7884` are their sawtooth word sums. -/
theorem sawtoothRow_range7876 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7876 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7884 ≤ m < 7892` are their sawtooth word sums. -/
theorem sawtoothRow_range7884 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7884 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7892 ≤ m < 7900` are their sawtooth word sums. -/
theorem sawtoothRow_range7892 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7892 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7900 ≤ m < 7908` are their sawtooth word sums. -/
theorem sawtoothRow_range7900 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7900 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7908 ≤ m < 7916` are their sawtooth word sums. -/
theorem sawtoothRow_range7908 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7908 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7916 ≤ m < 7924` are their sawtooth word sums. -/
theorem sawtoothRow_range7916 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7916 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7924 ≤ m < 7932` are their sawtooth word sums. -/
theorem sawtoothRow_range7924 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7924 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7932 ≤ m < 7940` are their sawtooth word sums. -/
theorem sawtoothRow_range7932 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7932 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7940 ≤ m < 7948` are their sawtooth word sums. -/
theorem sawtoothRow_range7940 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7940 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7948 ≤ m < 7956` are their sawtooth word sums. -/
theorem sawtoothRow_range7948 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7948 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7956 ≤ m < 7964` are their sawtooth word sums. -/
theorem sawtoothRow_range7956 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7956 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7964 ≤ m < 7972` are their sawtooth word sums. -/
theorem sawtoothRow_range7964 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7964 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7972 ≤ m < 7980` are their sawtooth word sums. -/
theorem sawtoothRow_range7972 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7972 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7980 ≤ m < 7988` are their sawtooth word sums. -/
theorem sawtoothRow_range7980 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7980 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7988 ≤ m < 7996` are their sawtooth word sums. -/
theorem sawtoothRow_range7988 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7988 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7996 ≤ m < 8004` are their sawtooth word sums. -/
theorem sawtoothRow_range7996 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7996 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `8004 ≤ m < 8012` are their sawtooth word sums. -/
theorem sawtoothRow_range8004 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 8004 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `8012 ≤ m < 8020` are their sawtooth word sums. -/
theorem sawtoothRow_range8012 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 8012 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `8020 ≤ m < 8028` are their sawtooth word sums. -/
theorem sawtoothRow_range8020 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 8020 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `8028 ≤ m < 8032` are their sawtooth word sums. -/
theorem sawtoothRow_range8028 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 8028 4 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `7028 ≤ m < 8032` are their sawtooth word sums. -/
theorem sawtoothRow_block7 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 7028 1004 := by
  have h0 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7028 16 := rangeAll_append sawtoothRow_range7028 sawtoothRow_range7036
  have h1 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7044 16 := rangeAll_append sawtoothRow_range7044 sawtoothRow_range7052
  have h2 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7060 16 := rangeAll_append sawtoothRow_range7060 sawtoothRow_range7068
  have h3 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7076 16 := rangeAll_append sawtoothRow_range7076 sawtoothRow_range7084
  have h4 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7092 16 := rangeAll_append sawtoothRow_range7092 sawtoothRow_range7100
  have h5 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7108 16 := rangeAll_append sawtoothRow_range7108 sawtoothRow_range7116
  have h6 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7124 16 := rangeAll_append sawtoothRow_range7124 sawtoothRow_range7132
  have h7 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7140 16 := rangeAll_append sawtoothRow_range7140 sawtoothRow_range7148
  have h8 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7156 16 := rangeAll_append sawtoothRow_range7156 sawtoothRow_range7164
  have h9 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7172 16 := rangeAll_append sawtoothRow_range7172 sawtoothRow_range7180
  have h10 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7188 16 := rangeAll_append sawtoothRow_range7188 sawtoothRow_range7196
  have h11 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7204 16 := rangeAll_append sawtoothRow_range7204 sawtoothRow_range7212
  have h12 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7220 16 := rangeAll_append sawtoothRow_range7220 sawtoothRow_range7228
  have h13 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7236 16 := rangeAll_append sawtoothRow_range7236 sawtoothRow_range7244
  have h14 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7252 16 := rangeAll_append sawtoothRow_range7252 sawtoothRow_range7260
  have h15 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7268 16 := rangeAll_append sawtoothRow_range7268 sawtoothRow_range7276
  have h16 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7284 16 := rangeAll_append sawtoothRow_range7284 sawtoothRow_range7292
  have h17 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7300 16 := rangeAll_append sawtoothRow_range7300 sawtoothRow_range7308
  have h18 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7316 16 := rangeAll_append sawtoothRow_range7316 sawtoothRow_range7324
  have h19 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7332 16 := rangeAll_append sawtoothRow_range7332 sawtoothRow_range7340
  have h20 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7348 16 := rangeAll_append sawtoothRow_range7348 sawtoothRow_range7356
  have h21 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7364 16 := rangeAll_append sawtoothRow_range7364 sawtoothRow_range7372
  have h22 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7380 16 := rangeAll_append sawtoothRow_range7380 sawtoothRow_range7388
  have h23 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7396 16 := rangeAll_append sawtoothRow_range7396 sawtoothRow_range7404
  have h24 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7412 16 := rangeAll_append sawtoothRow_range7412 sawtoothRow_range7420
  have h25 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7428 16 := rangeAll_append sawtoothRow_range7428 sawtoothRow_range7436
  have h26 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7444 16 := rangeAll_append sawtoothRow_range7444 sawtoothRow_range7452
  have h27 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7460 16 := rangeAll_append sawtoothRow_range7460 sawtoothRow_range7468
  have h28 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7476 16 := rangeAll_append sawtoothRow_range7476 sawtoothRow_range7484
  have h29 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7492 16 := rangeAll_append sawtoothRow_range7492 sawtoothRow_range7500
  have h30 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7508 16 := rangeAll_append sawtoothRow_range7508 sawtoothRow_range7516
  have h31 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7524 16 := rangeAll_append sawtoothRow_range7524 sawtoothRow_range7532
  have h32 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7540 16 := rangeAll_append sawtoothRow_range7540 sawtoothRow_range7548
  have h33 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7556 16 := rangeAll_append sawtoothRow_range7556 sawtoothRow_range7564
  have h34 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7572 16 := rangeAll_append sawtoothRow_range7572 sawtoothRow_range7580
  have h35 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7588 16 := rangeAll_append sawtoothRow_range7588 sawtoothRow_range7596
  have h36 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7604 16 := rangeAll_append sawtoothRow_range7604 sawtoothRow_range7612
  have h37 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7620 16 := rangeAll_append sawtoothRow_range7620 sawtoothRow_range7628
  have h38 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7636 16 := rangeAll_append sawtoothRow_range7636 sawtoothRow_range7644
  have h39 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7652 16 := rangeAll_append sawtoothRow_range7652 sawtoothRow_range7660
  have h40 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7668 16 := rangeAll_append sawtoothRow_range7668 sawtoothRow_range7676
  have h41 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7684 16 := rangeAll_append sawtoothRow_range7684 sawtoothRow_range7692
  have h42 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7700 16 := rangeAll_append sawtoothRow_range7700 sawtoothRow_range7708
  have h43 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7716 16 := rangeAll_append sawtoothRow_range7716 sawtoothRow_range7724
  have h44 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7732 16 := rangeAll_append sawtoothRow_range7732 sawtoothRow_range7740
  have h45 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7748 16 := rangeAll_append sawtoothRow_range7748 sawtoothRow_range7756
  have h46 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7764 16 := rangeAll_append sawtoothRow_range7764 sawtoothRow_range7772
  have h47 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7780 16 := rangeAll_append sawtoothRow_range7780 sawtoothRow_range7788
  have h48 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7796 16 := rangeAll_append sawtoothRow_range7796 sawtoothRow_range7804
  have h49 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7812 16 := rangeAll_append sawtoothRow_range7812 sawtoothRow_range7820
  have h50 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7828 16 := rangeAll_append sawtoothRow_range7828 sawtoothRow_range7836
  have h51 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7844 16 := rangeAll_append sawtoothRow_range7844 sawtoothRow_range7852
  have h52 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7860 16 := rangeAll_append sawtoothRow_range7860 sawtoothRow_range7868
  have h53 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7876 16 := rangeAll_append sawtoothRow_range7876 sawtoothRow_range7884
  have h54 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7892 16 := rangeAll_append sawtoothRow_range7892 sawtoothRow_range7900
  have h55 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7908 16 := rangeAll_append sawtoothRow_range7908 sawtoothRow_range7916
  have h56 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7924 16 := rangeAll_append sawtoothRow_range7924 sawtoothRow_range7932
  have h57 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7940 16 := rangeAll_append sawtoothRow_range7940 sawtoothRow_range7948
  have h58 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7956 16 := rangeAll_append sawtoothRow_range7956 sawtoothRow_range7964
  have h59 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7972 16 := rangeAll_append sawtoothRow_range7972 sawtoothRow_range7980
  have h60 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7988 16 := rangeAll_append sawtoothRow_range7988 sawtoothRow_range7996
  have h61 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      8004 16 := rangeAll_append sawtoothRow_range8004 sawtoothRow_range8012
  have h62 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      8020 12 := rangeAll_append sawtoothRow_range8020 sawtoothRow_range8028
  have h63 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7028 32 := rangeAll_append h0 h1
  have h64 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7060 32 := rangeAll_append h2 h3
  have h65 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7092 32 := rangeAll_append h4 h5
  have h66 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7124 32 := rangeAll_append h6 h7
  have h67 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7156 32 := rangeAll_append h8 h9
  have h68 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7188 32 := rangeAll_append h10 h11
  have h69 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7220 32 := rangeAll_append h12 h13
  have h70 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7252 32 := rangeAll_append h14 h15
  have h71 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7284 32 := rangeAll_append h16 h17
  have h72 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7316 32 := rangeAll_append h18 h19
  have h73 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7348 32 := rangeAll_append h20 h21
  have h74 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7380 32 := rangeAll_append h22 h23
  have h75 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7412 32 := rangeAll_append h24 h25
  have h76 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7444 32 := rangeAll_append h26 h27
  have h77 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7476 32 := rangeAll_append h28 h29
  have h78 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7508 32 := rangeAll_append h30 h31
  have h79 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7540 32 := rangeAll_append h32 h33
  have h80 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7572 32 := rangeAll_append h34 h35
  have h81 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7604 32 := rangeAll_append h36 h37
  have h82 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7636 32 := rangeAll_append h38 h39
  have h83 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7668 32 := rangeAll_append h40 h41
  have h84 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7700 32 := rangeAll_append h42 h43
  have h85 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7732 32 := rangeAll_append h44 h45
  have h86 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7764 32 := rangeAll_append h46 h47
  have h87 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7796 32 := rangeAll_append h48 h49
  have h88 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7828 32 := rangeAll_append h50 h51
  have h89 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7860 32 := rangeAll_append h52 h53
  have h90 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7892 32 := rangeAll_append h54 h55
  have h91 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7924 32 := rangeAll_append h56 h57
  have h92 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7956 32 := rangeAll_append h58 h59
  have h93 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7988 32 := rangeAll_append h60 h61
  have h94 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7028 64 := rangeAll_append h63 h64
  have h95 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7092 64 := rangeAll_append h65 h66
  have h96 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7156 64 := rangeAll_append h67 h68
  have h97 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7220 64 := rangeAll_append h69 h70
  have h98 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7284 64 := rangeAll_append h71 h72
  have h99 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7348 64 := rangeAll_append h73 h74
  have h100 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7412 64 := rangeAll_append h75 h76
  have h101 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7476 64 := rangeAll_append h77 h78
  have h102 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7540 64 := rangeAll_append h79 h80
  have h103 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7604 64 := rangeAll_append h81 h82
  have h104 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7668 64 := rangeAll_append h83 h84
  have h105 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7732 64 := rangeAll_append h85 h86
  have h106 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7796 64 := rangeAll_append h87 h88
  have h107 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7860 64 := rangeAll_append h89 h90
  have h108 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7924 64 := rangeAll_append h91 h92
  have h109 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7988 44 := rangeAll_append h93 h62
  have h110 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7028 128 := rangeAll_append h94 h95
  have h111 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7156 128 := rangeAll_append h96 h97
  have h112 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7284 128 := rangeAll_append h98 h99
  have h113 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7412 128 := rangeAll_append h100 h101
  have h114 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7540 128 := rangeAll_append h102 h103
  have h115 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7668 128 := rangeAll_append h104 h105
  have h116 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7796 128 := rangeAll_append h106 h107
  have h117 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7924 108 := rangeAll_append h108 h109
  have h118 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7028 256 := rangeAll_append h110 h111
  have h119 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7284 256 := rangeAll_append h112 h113
  have h120 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7540 256 := rangeAll_append h114 h115
  have h121 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7796 236 := rangeAll_append h116 h117
  have h122 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7028 512 := rangeAll_append h118 h119
  have h123 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7540 492 := rangeAll_append h120 h121
  have h124 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      7028 1004 := rangeAll_append h122 h123
  exact h124

end NavierStokes.Nonuniqueness.Exact.OddPairing
