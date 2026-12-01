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
# The stored sawtooth word sums are checked, points 3012 to 4015

## Motivation

Are the stored numbers of the points 3012 to 4015 the sawtooth word sums of these points?

## The idea

Yes. For each point the kernel evaluates `sawtoothWordSum` from the table of the mesh `2008`, a
sum of 4016 rounded quotients, and compares it with the stored number. One declaration tests
8 points, each point in a kernel statement of its own (`cega [fast, batch := 1]`).

## Main results

* `sawtoothRow_range3012` (one example): the points `3012` to `3019`.
* `sawtoothRow_range3020` (one example): the points `3020` to `3027`.
* `sawtoothRow_range3028` (one example): the points `3028` to `3035`.
* `sawtoothRow_range3036` (one example): the points `3036` to `3043`.
* `sawtoothRow_range3044` (one example): the points `3044` to `3051`.
* `sawtoothRow_range3052` (one example): the points `3052` to `3059`.
* `sawtoothRow_range3060` (one example): the points `3060` to `3067`.
* `sawtoothRow_range3068` (one example): the points `3068` to `3075`.
* `sawtoothRow_range3076` (one example): the points `3076` to `3083`.
* `sawtoothRow_range3084` (one example): the points `3084` to `3091`.
* `sawtoothRow_range3092` (one example): the points `3092` to `3099`.
* `sawtoothRow_range3100` (one example): the points `3100` to `3107`.
* `sawtoothRow_range3108` (one example): the points `3108` to `3115`.
* `sawtoothRow_range3116` (one example): the points `3116` to `3123`.
* `sawtoothRow_range3124` (one example): the points `3124` to `3131`.
* `sawtoothRow_range3132` (one example): the points `3132` to `3139`.
* `sawtoothRow_range3140` (one example): the points `3140` to `3147`.
* `sawtoothRow_range3148` (one example): the points `3148` to `3155`.
* `sawtoothRow_range3156` (one example): the points `3156` to `3163`.
* `sawtoothRow_range3164` (one example): the points `3164` to `3171`.
* `sawtoothRow_range3172` (one example): the points `3172` to `3179`.
* `sawtoothRow_range3180` (one example): the points `3180` to `3187`.
* `sawtoothRow_range3188` (one example): the points `3188` to `3195`.
* `sawtoothRow_range3196` (one example): the points `3196` to `3203`.
* `sawtoothRow_range3204` (one example): the points `3204` to `3211`.
* `sawtoothRow_range3212` (one example): the points `3212` to `3219`.
* `sawtoothRow_range3220` (one example): the points `3220` to `3227`.
* `sawtoothRow_range3228` (one example): the points `3228` to `3235`.
* `sawtoothRow_range3236` (one example): the points `3236` to `3243`.
* `sawtoothRow_range3244` (one example): the points `3244` to `3251`.
* `sawtoothRow_range3252` (one example): the points `3252` to `3259`.
* `sawtoothRow_range3260` (one example): the points `3260` to `3267`.
* `sawtoothRow_range3268` (one example): the points `3268` to `3275`.
* `sawtoothRow_range3276` (one example): the points `3276` to `3283`.
* `sawtoothRow_range3284` (one example): the points `3284` to `3291`.
* `sawtoothRow_range3292` (one example): the points `3292` to `3299`.
* `sawtoothRow_range3300` (one example): the points `3300` to `3307`.
* `sawtoothRow_range3308` (one example): the points `3308` to `3315`.
* `sawtoothRow_range3316` (one example): the points `3316` to `3323`.
* `sawtoothRow_range3324` (one example): the points `3324` to `3331`.
* `sawtoothRow_range3332` (one example): the points `3332` to `3339`.
* `sawtoothRow_range3340` (one example): the points `3340` to `3347`.
* `sawtoothRow_range3348` (one example): the points `3348` to `3355`.
* `sawtoothRow_range3356` (one example): the points `3356` to `3363`.
* `sawtoothRow_range3364` (one example): the points `3364` to `3371`.
* `sawtoothRow_range3372` (one example): the points `3372` to `3379`.
* `sawtoothRow_range3380` (one example): the points `3380` to `3387`.
* `sawtoothRow_range3388` (one example): the points `3388` to `3395`.
* `sawtoothRow_range3396` (one example): the points `3396` to `3403`.
* `sawtoothRow_range3404` (one example): the points `3404` to `3411`.
* `sawtoothRow_range3412` (one example): the points `3412` to `3419`.
* `sawtoothRow_range3420` (one example): the points `3420` to `3427`.
* `sawtoothRow_range3428` (one example): the points `3428` to `3435`.
* `sawtoothRow_range3436` (one example): the points `3436` to `3443`.
* `sawtoothRow_range3444` (one example): the points `3444` to `3451`.
* `sawtoothRow_range3452` (one example): the points `3452` to `3459`.
* `sawtoothRow_range3460` (one example): the points `3460` to `3467`.
* `sawtoothRow_range3468` (one example): the points `3468` to `3475`.
* `sawtoothRow_range3476` (one example): the points `3476` to `3483`.
* `sawtoothRow_range3484` (one example): the points `3484` to `3491`.
* `sawtoothRow_range3492` (one example): the points `3492` to `3499`.
* `sawtoothRow_range3500` (one example): the points `3500` to `3507`.
* `sawtoothRow_range3508` (one example): the points `3508` to `3515`.
* `sawtoothRow_range3516` (one example): the points `3516` to `3523`.
* `sawtoothRow_range3524` (one example): the points `3524` to `3531`.
* `sawtoothRow_range3532` (one example): the points `3532` to `3539`.
* `sawtoothRow_range3540` (one example): the points `3540` to `3547`.
* `sawtoothRow_range3548` (one example): the points `3548` to `3555`.
* `sawtoothRow_range3556` (one example): the points `3556` to `3563`.
* `sawtoothRow_range3564` (one example): the points `3564` to `3571`.
* `sawtoothRow_range3572` (one example): the points `3572` to `3579`.
* `sawtoothRow_range3580` (one example): the points `3580` to `3587`.
* `sawtoothRow_range3588` (one example): the points `3588` to `3595`.
* `sawtoothRow_range3596` (one example): the points `3596` to `3603`.
* `sawtoothRow_range3604` (one example): the points `3604` to `3611`.
* `sawtoothRow_range3612` (one example): the points `3612` to `3619`.
* `sawtoothRow_range3620` (one example): the points `3620` to `3627`.
* `sawtoothRow_range3628` (one example): the points `3628` to `3635`.
* `sawtoothRow_range3636` (one example): the points `3636` to `3643`.
* `sawtoothRow_range3644` (one example): the points `3644` to `3651`.
* `sawtoothRow_range3652` (one example): the points `3652` to `3659`.
* `sawtoothRow_range3660` (one example): the points `3660` to `3667`.
* `sawtoothRow_range3668` (one example): the points `3668` to `3675`.
* `sawtoothRow_range3676` (one example): the points `3676` to `3683`.
* `sawtoothRow_range3684` (one example): the points `3684` to `3691`.
* `sawtoothRow_range3692` (one example): the points `3692` to `3699`.
* `sawtoothRow_range3700` (one example): the points `3700` to `3707`.
* `sawtoothRow_range3708` (one example): the points `3708` to `3715`.
* `sawtoothRow_range3716` (one example): the points `3716` to `3723`.
* `sawtoothRow_range3724` (one example): the points `3724` to `3731`.
* `sawtoothRow_range3732` (one example): the points `3732` to `3739`.
* `sawtoothRow_range3740` (one example): the points `3740` to `3747`.
* `sawtoothRow_range3748` (one example): the points `3748` to `3755`.
* `sawtoothRow_range3756` (one example): the points `3756` to `3763`.
* `sawtoothRow_range3764` (one example): the points `3764` to `3771`.
* `sawtoothRow_range3772` (one example): the points `3772` to `3779`.
* `sawtoothRow_range3780` (one example): the points `3780` to `3787`.
* `sawtoothRow_range3788` (one example): the points `3788` to `3795`.
* `sawtoothRow_range3796` (one example): the points `3796` to `3803`.
* `sawtoothRow_range3804` (one example): the points `3804` to `3811`.
* `sawtoothRow_range3812` (one example): the points `3812` to `3819`.
* `sawtoothRow_range3820` (one example): the points `3820` to `3827`.
* `sawtoothRow_range3828` (one example): the points `3828` to `3835`.
* `sawtoothRow_range3836` (one example): the points `3836` to `3843`.
* `sawtoothRow_range3844` (one example): the points `3844` to `3851`.
* `sawtoothRow_range3852` (one example): the points `3852` to `3859`.
* `sawtoothRow_range3860` (one example): the points `3860` to `3867`.
* `sawtoothRow_range3868` (one example): the points `3868` to `3875`.
* `sawtoothRow_range3876` (one example): the points `3876` to `3883`.
* `sawtoothRow_range3884` (one example): the points `3884` to `3891`.
* `sawtoothRow_range3892` (one example): the points `3892` to `3899`.
* `sawtoothRow_range3900` (one example): the points `3900` to `3907`.
* `sawtoothRow_range3908` (one example): the points `3908` to `3915`.
* `sawtoothRow_range3916` (one example): the points `3916` to `3923`.
* `sawtoothRow_range3924` (one example): the points `3924` to `3931`.
* `sawtoothRow_range3932` (one example): the points `3932` to `3939`.
* `sawtoothRow_range3940` (one example): the points `3940` to `3947`.
* `sawtoothRow_range3948` (one example): the points `3948` to `3955`.
* `sawtoothRow_range3956` (one example): the points `3956` to `3963`.
* `sawtoothRow_range3964` (one example): the points `3964` to `3971`.
* `sawtoothRow_range3972` (one example): the points `3972` to `3979`.
* `sawtoothRow_range3980` (one example): the points `3980` to `3987`.
* `sawtoothRow_range3988` (one example): the points `3988` to `3995`.
* `sawtoothRow_range3996` (one example): the points `3996` to `4003`.
* `sawtoothRow_range4004` (one example): the points `4004` to `4011`.
* `sawtoothRow_range4012` (one example): the points `4012` to `4015`.
* `sawtoothRow_block3` (one example): the points `3012` to `4015` together.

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

/-- The stored numbers of the points `3012 ≤ m < 3020` are their sawtooth word sums. -/
theorem sawtoothRow_range3012 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3012 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3020 ≤ m < 3028` are their sawtooth word sums. -/
theorem sawtoothRow_range3020 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3020 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3028 ≤ m < 3036` are their sawtooth word sums. -/
theorem sawtoothRow_range3028 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3028 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3036 ≤ m < 3044` are their sawtooth word sums. -/
theorem sawtoothRow_range3036 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3036 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3044 ≤ m < 3052` are their sawtooth word sums. -/
theorem sawtoothRow_range3044 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3044 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3052 ≤ m < 3060` are their sawtooth word sums. -/
theorem sawtoothRow_range3052 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3052 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3060 ≤ m < 3068` are their sawtooth word sums. -/
theorem sawtoothRow_range3060 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3060 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3068 ≤ m < 3076` are their sawtooth word sums. -/
theorem sawtoothRow_range3068 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3068 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3076 ≤ m < 3084` are their sawtooth word sums. -/
theorem sawtoothRow_range3076 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3076 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3084 ≤ m < 3092` are their sawtooth word sums. -/
theorem sawtoothRow_range3084 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3084 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3092 ≤ m < 3100` are their sawtooth word sums. -/
theorem sawtoothRow_range3092 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3092 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3100 ≤ m < 3108` are their sawtooth word sums. -/
theorem sawtoothRow_range3100 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3100 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3108 ≤ m < 3116` are their sawtooth word sums. -/
theorem sawtoothRow_range3108 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3108 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3116 ≤ m < 3124` are their sawtooth word sums. -/
theorem sawtoothRow_range3116 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3116 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3124 ≤ m < 3132` are their sawtooth word sums. -/
theorem sawtoothRow_range3124 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3124 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3132 ≤ m < 3140` are their sawtooth word sums. -/
theorem sawtoothRow_range3132 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3132 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3140 ≤ m < 3148` are their sawtooth word sums. -/
theorem sawtoothRow_range3140 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3140 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3148 ≤ m < 3156` are their sawtooth word sums. -/
theorem sawtoothRow_range3148 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3148 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3156 ≤ m < 3164` are their sawtooth word sums. -/
theorem sawtoothRow_range3156 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3156 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3164 ≤ m < 3172` are their sawtooth word sums. -/
theorem sawtoothRow_range3164 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3164 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3172 ≤ m < 3180` are their sawtooth word sums. -/
theorem sawtoothRow_range3172 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3172 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3180 ≤ m < 3188` are their sawtooth word sums. -/
theorem sawtoothRow_range3180 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3180 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3188 ≤ m < 3196` are their sawtooth word sums. -/
theorem sawtoothRow_range3188 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3188 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3196 ≤ m < 3204` are their sawtooth word sums. -/
theorem sawtoothRow_range3196 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3196 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3204 ≤ m < 3212` are their sawtooth word sums. -/
theorem sawtoothRow_range3204 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3204 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3212 ≤ m < 3220` are their sawtooth word sums. -/
theorem sawtoothRow_range3212 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3212 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3220 ≤ m < 3228` are their sawtooth word sums. -/
theorem sawtoothRow_range3220 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3220 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3228 ≤ m < 3236` are their sawtooth word sums. -/
theorem sawtoothRow_range3228 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3228 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3236 ≤ m < 3244` are their sawtooth word sums. -/
theorem sawtoothRow_range3236 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3236 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3244 ≤ m < 3252` are their sawtooth word sums. -/
theorem sawtoothRow_range3244 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3244 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3252 ≤ m < 3260` are their sawtooth word sums. -/
theorem sawtoothRow_range3252 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3252 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3260 ≤ m < 3268` are their sawtooth word sums. -/
theorem sawtoothRow_range3260 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3260 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3268 ≤ m < 3276` are their sawtooth word sums. -/
theorem sawtoothRow_range3268 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3268 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3276 ≤ m < 3284` are their sawtooth word sums. -/
theorem sawtoothRow_range3276 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3276 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3284 ≤ m < 3292` are their sawtooth word sums. -/
theorem sawtoothRow_range3284 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3284 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3292 ≤ m < 3300` are their sawtooth word sums. -/
theorem sawtoothRow_range3292 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3292 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3300 ≤ m < 3308` are their sawtooth word sums. -/
theorem sawtoothRow_range3300 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3300 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3308 ≤ m < 3316` are their sawtooth word sums. -/
theorem sawtoothRow_range3308 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3308 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3316 ≤ m < 3324` are their sawtooth word sums. -/
theorem sawtoothRow_range3316 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3316 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3324 ≤ m < 3332` are their sawtooth word sums. -/
theorem sawtoothRow_range3324 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3324 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3332 ≤ m < 3340` are their sawtooth word sums. -/
theorem sawtoothRow_range3332 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3332 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3340 ≤ m < 3348` are their sawtooth word sums. -/
theorem sawtoothRow_range3340 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3340 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3348 ≤ m < 3356` are their sawtooth word sums. -/
theorem sawtoothRow_range3348 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3348 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3356 ≤ m < 3364` are their sawtooth word sums. -/
theorem sawtoothRow_range3356 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3356 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3364 ≤ m < 3372` are their sawtooth word sums. -/
theorem sawtoothRow_range3364 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3364 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3372 ≤ m < 3380` are their sawtooth word sums. -/
theorem sawtoothRow_range3372 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3372 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3380 ≤ m < 3388` are their sawtooth word sums. -/
theorem sawtoothRow_range3380 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3380 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3388 ≤ m < 3396` are their sawtooth word sums. -/
theorem sawtoothRow_range3388 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3388 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3396 ≤ m < 3404` are their sawtooth word sums. -/
theorem sawtoothRow_range3396 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3396 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3404 ≤ m < 3412` are their sawtooth word sums. -/
theorem sawtoothRow_range3404 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3404 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3412 ≤ m < 3420` are their sawtooth word sums. -/
theorem sawtoothRow_range3412 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3412 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3420 ≤ m < 3428` are their sawtooth word sums. -/
theorem sawtoothRow_range3420 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3420 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3428 ≤ m < 3436` are their sawtooth word sums. -/
theorem sawtoothRow_range3428 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3428 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3436 ≤ m < 3444` are their sawtooth word sums. -/
theorem sawtoothRow_range3436 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3436 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3444 ≤ m < 3452` are their sawtooth word sums. -/
theorem sawtoothRow_range3444 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3444 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3452 ≤ m < 3460` are their sawtooth word sums. -/
theorem sawtoothRow_range3452 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3452 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3460 ≤ m < 3468` are their sawtooth word sums. -/
theorem sawtoothRow_range3460 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3460 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3468 ≤ m < 3476` are their sawtooth word sums. -/
theorem sawtoothRow_range3468 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3468 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3476 ≤ m < 3484` are their sawtooth word sums. -/
theorem sawtoothRow_range3476 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3476 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3484 ≤ m < 3492` are their sawtooth word sums. -/
theorem sawtoothRow_range3484 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3484 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3492 ≤ m < 3500` are their sawtooth word sums. -/
theorem sawtoothRow_range3492 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3492 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3500 ≤ m < 3508` are their sawtooth word sums. -/
theorem sawtoothRow_range3500 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3500 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3508 ≤ m < 3516` are their sawtooth word sums. -/
theorem sawtoothRow_range3508 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3508 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3516 ≤ m < 3524` are their sawtooth word sums. -/
theorem sawtoothRow_range3516 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3516 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3524 ≤ m < 3532` are their sawtooth word sums. -/
theorem sawtoothRow_range3524 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3524 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3532 ≤ m < 3540` are their sawtooth word sums. -/
theorem sawtoothRow_range3532 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3532 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3540 ≤ m < 3548` are their sawtooth word sums. -/
theorem sawtoothRow_range3540 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3540 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3548 ≤ m < 3556` are their sawtooth word sums. -/
theorem sawtoothRow_range3548 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3548 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3556 ≤ m < 3564` are their sawtooth word sums. -/
theorem sawtoothRow_range3556 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3556 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3564 ≤ m < 3572` are their sawtooth word sums. -/
theorem sawtoothRow_range3564 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3564 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3572 ≤ m < 3580` are their sawtooth word sums. -/
theorem sawtoothRow_range3572 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3572 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3580 ≤ m < 3588` are their sawtooth word sums. -/
theorem sawtoothRow_range3580 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3580 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3588 ≤ m < 3596` are their sawtooth word sums. -/
theorem sawtoothRow_range3588 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3588 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3596 ≤ m < 3604` are their sawtooth word sums. -/
theorem sawtoothRow_range3596 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3596 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3604 ≤ m < 3612` are their sawtooth word sums. -/
theorem sawtoothRow_range3604 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3604 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3612 ≤ m < 3620` are their sawtooth word sums. -/
theorem sawtoothRow_range3612 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3612 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3620 ≤ m < 3628` are their sawtooth word sums. -/
theorem sawtoothRow_range3620 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3620 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3628 ≤ m < 3636` are their sawtooth word sums. -/
theorem sawtoothRow_range3628 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3628 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3636 ≤ m < 3644` are their sawtooth word sums. -/
theorem sawtoothRow_range3636 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3636 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3644 ≤ m < 3652` are their sawtooth word sums. -/
theorem sawtoothRow_range3644 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3644 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3652 ≤ m < 3660` are their sawtooth word sums. -/
theorem sawtoothRow_range3652 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3652 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3660 ≤ m < 3668` are their sawtooth word sums. -/
theorem sawtoothRow_range3660 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3660 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3668 ≤ m < 3676` are their sawtooth word sums. -/
theorem sawtoothRow_range3668 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3668 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3676 ≤ m < 3684` are their sawtooth word sums. -/
theorem sawtoothRow_range3676 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3676 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3684 ≤ m < 3692` are their sawtooth word sums. -/
theorem sawtoothRow_range3684 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3684 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3692 ≤ m < 3700` are their sawtooth word sums. -/
theorem sawtoothRow_range3692 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3692 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3700 ≤ m < 3708` are their sawtooth word sums. -/
theorem sawtoothRow_range3700 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3700 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3708 ≤ m < 3716` are their sawtooth word sums. -/
theorem sawtoothRow_range3708 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3708 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3716 ≤ m < 3724` are their sawtooth word sums. -/
theorem sawtoothRow_range3716 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3716 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3724 ≤ m < 3732` are their sawtooth word sums. -/
theorem sawtoothRow_range3724 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3724 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3732 ≤ m < 3740` are their sawtooth word sums. -/
theorem sawtoothRow_range3732 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3732 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3740 ≤ m < 3748` are their sawtooth word sums. -/
theorem sawtoothRow_range3740 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3740 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3748 ≤ m < 3756` are their sawtooth word sums. -/
theorem sawtoothRow_range3748 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3748 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3756 ≤ m < 3764` are their sawtooth word sums. -/
theorem sawtoothRow_range3756 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3756 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3764 ≤ m < 3772` are their sawtooth word sums. -/
theorem sawtoothRow_range3764 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3764 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3772 ≤ m < 3780` are their sawtooth word sums. -/
theorem sawtoothRow_range3772 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3772 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3780 ≤ m < 3788` are their sawtooth word sums. -/
theorem sawtoothRow_range3780 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3780 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3788 ≤ m < 3796` are their sawtooth word sums. -/
theorem sawtoothRow_range3788 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3788 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3796 ≤ m < 3804` are their sawtooth word sums. -/
theorem sawtoothRow_range3796 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3796 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3804 ≤ m < 3812` are their sawtooth word sums. -/
theorem sawtoothRow_range3804 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3804 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3812 ≤ m < 3820` are their sawtooth word sums. -/
theorem sawtoothRow_range3812 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3812 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3820 ≤ m < 3828` are their sawtooth word sums. -/
theorem sawtoothRow_range3820 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3820 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3828 ≤ m < 3836` are their sawtooth word sums. -/
theorem sawtoothRow_range3828 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3828 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3836 ≤ m < 3844` are their sawtooth word sums. -/
theorem sawtoothRow_range3836 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3836 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3844 ≤ m < 3852` are their sawtooth word sums. -/
theorem sawtoothRow_range3844 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3844 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3852 ≤ m < 3860` are their sawtooth word sums. -/
theorem sawtoothRow_range3852 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3852 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3860 ≤ m < 3868` are their sawtooth word sums. -/
theorem sawtoothRow_range3860 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3860 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3868 ≤ m < 3876` are their sawtooth word sums. -/
theorem sawtoothRow_range3868 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3868 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3876 ≤ m < 3884` are their sawtooth word sums. -/
theorem sawtoothRow_range3876 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3876 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3884 ≤ m < 3892` are their sawtooth word sums. -/
theorem sawtoothRow_range3884 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3884 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3892 ≤ m < 3900` are their sawtooth word sums. -/
theorem sawtoothRow_range3892 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3892 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3900 ≤ m < 3908` are their sawtooth word sums. -/
theorem sawtoothRow_range3900 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3900 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3908 ≤ m < 3916` are their sawtooth word sums. -/
theorem sawtoothRow_range3908 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3908 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3916 ≤ m < 3924` are their sawtooth word sums. -/
theorem sawtoothRow_range3916 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3916 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3924 ≤ m < 3932` are their sawtooth word sums. -/
theorem sawtoothRow_range3924 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3924 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3932 ≤ m < 3940` are their sawtooth word sums. -/
theorem sawtoothRow_range3932 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3932 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3940 ≤ m < 3948` are their sawtooth word sums. -/
theorem sawtoothRow_range3940 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3940 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3948 ≤ m < 3956` are their sawtooth word sums. -/
theorem sawtoothRow_range3948 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3948 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3956 ≤ m < 3964` are their sawtooth word sums. -/
theorem sawtoothRow_range3956 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3956 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3964 ≤ m < 3972` are their sawtooth word sums. -/
theorem sawtoothRow_range3964 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3964 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3972 ≤ m < 3980` are their sawtooth word sums. -/
theorem sawtoothRow_range3972 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3972 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3980 ≤ m < 3988` are their sawtooth word sums. -/
theorem sawtoothRow_range3980 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3980 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3988 ≤ m < 3996` are their sawtooth word sums. -/
theorem sawtoothRow_range3988 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3988 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3996 ≤ m < 4004` are their sawtooth word sums. -/
theorem sawtoothRow_range3996 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3996 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4004 ≤ m < 4012` are their sawtooth word sums. -/
theorem sawtoothRow_range4004 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4004 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `4012 ≤ m < 4016` are their sawtooth word sums. -/
theorem sawtoothRow_range4012 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 4012 4 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3012 ≤ m < 4016` are their sawtooth word sums. -/
theorem sawtoothRow_block3 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3012 1004 := by
  have h0 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3012 16 := rangeAll_append sawtoothRow_range3012 sawtoothRow_range3020
  have h1 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3028 16 := rangeAll_append sawtoothRow_range3028 sawtoothRow_range3036
  have h2 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3044 16 := rangeAll_append sawtoothRow_range3044 sawtoothRow_range3052
  have h3 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3060 16 := rangeAll_append sawtoothRow_range3060 sawtoothRow_range3068
  have h4 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3076 16 := rangeAll_append sawtoothRow_range3076 sawtoothRow_range3084
  have h5 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3092 16 := rangeAll_append sawtoothRow_range3092 sawtoothRow_range3100
  have h6 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3108 16 := rangeAll_append sawtoothRow_range3108 sawtoothRow_range3116
  have h7 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3124 16 := rangeAll_append sawtoothRow_range3124 sawtoothRow_range3132
  have h8 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3140 16 := rangeAll_append sawtoothRow_range3140 sawtoothRow_range3148
  have h9 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3156 16 := rangeAll_append sawtoothRow_range3156 sawtoothRow_range3164
  have h10 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3172 16 := rangeAll_append sawtoothRow_range3172 sawtoothRow_range3180
  have h11 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3188 16 := rangeAll_append sawtoothRow_range3188 sawtoothRow_range3196
  have h12 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3204 16 := rangeAll_append sawtoothRow_range3204 sawtoothRow_range3212
  have h13 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3220 16 := rangeAll_append sawtoothRow_range3220 sawtoothRow_range3228
  have h14 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3236 16 := rangeAll_append sawtoothRow_range3236 sawtoothRow_range3244
  have h15 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3252 16 := rangeAll_append sawtoothRow_range3252 sawtoothRow_range3260
  have h16 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3268 16 := rangeAll_append sawtoothRow_range3268 sawtoothRow_range3276
  have h17 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3284 16 := rangeAll_append sawtoothRow_range3284 sawtoothRow_range3292
  have h18 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3300 16 := rangeAll_append sawtoothRow_range3300 sawtoothRow_range3308
  have h19 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3316 16 := rangeAll_append sawtoothRow_range3316 sawtoothRow_range3324
  have h20 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3332 16 := rangeAll_append sawtoothRow_range3332 sawtoothRow_range3340
  have h21 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3348 16 := rangeAll_append sawtoothRow_range3348 sawtoothRow_range3356
  have h22 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3364 16 := rangeAll_append sawtoothRow_range3364 sawtoothRow_range3372
  have h23 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3380 16 := rangeAll_append sawtoothRow_range3380 sawtoothRow_range3388
  have h24 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3396 16 := rangeAll_append sawtoothRow_range3396 sawtoothRow_range3404
  have h25 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3412 16 := rangeAll_append sawtoothRow_range3412 sawtoothRow_range3420
  have h26 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3428 16 := rangeAll_append sawtoothRow_range3428 sawtoothRow_range3436
  have h27 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3444 16 := rangeAll_append sawtoothRow_range3444 sawtoothRow_range3452
  have h28 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3460 16 := rangeAll_append sawtoothRow_range3460 sawtoothRow_range3468
  have h29 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3476 16 := rangeAll_append sawtoothRow_range3476 sawtoothRow_range3484
  have h30 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3492 16 := rangeAll_append sawtoothRow_range3492 sawtoothRow_range3500
  have h31 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3508 16 := rangeAll_append sawtoothRow_range3508 sawtoothRow_range3516
  have h32 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3524 16 := rangeAll_append sawtoothRow_range3524 sawtoothRow_range3532
  have h33 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3540 16 := rangeAll_append sawtoothRow_range3540 sawtoothRow_range3548
  have h34 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3556 16 := rangeAll_append sawtoothRow_range3556 sawtoothRow_range3564
  have h35 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3572 16 := rangeAll_append sawtoothRow_range3572 sawtoothRow_range3580
  have h36 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3588 16 := rangeAll_append sawtoothRow_range3588 sawtoothRow_range3596
  have h37 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3604 16 := rangeAll_append sawtoothRow_range3604 sawtoothRow_range3612
  have h38 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3620 16 := rangeAll_append sawtoothRow_range3620 sawtoothRow_range3628
  have h39 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3636 16 := rangeAll_append sawtoothRow_range3636 sawtoothRow_range3644
  have h40 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3652 16 := rangeAll_append sawtoothRow_range3652 sawtoothRow_range3660
  have h41 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3668 16 := rangeAll_append sawtoothRow_range3668 sawtoothRow_range3676
  have h42 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3684 16 := rangeAll_append sawtoothRow_range3684 sawtoothRow_range3692
  have h43 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3700 16 := rangeAll_append sawtoothRow_range3700 sawtoothRow_range3708
  have h44 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3716 16 := rangeAll_append sawtoothRow_range3716 sawtoothRow_range3724
  have h45 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3732 16 := rangeAll_append sawtoothRow_range3732 sawtoothRow_range3740
  have h46 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3748 16 := rangeAll_append sawtoothRow_range3748 sawtoothRow_range3756
  have h47 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3764 16 := rangeAll_append sawtoothRow_range3764 sawtoothRow_range3772
  have h48 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3780 16 := rangeAll_append sawtoothRow_range3780 sawtoothRow_range3788
  have h49 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3796 16 := rangeAll_append sawtoothRow_range3796 sawtoothRow_range3804
  have h50 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3812 16 := rangeAll_append sawtoothRow_range3812 sawtoothRow_range3820
  have h51 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3828 16 := rangeAll_append sawtoothRow_range3828 sawtoothRow_range3836
  have h52 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3844 16 := rangeAll_append sawtoothRow_range3844 sawtoothRow_range3852
  have h53 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3860 16 := rangeAll_append sawtoothRow_range3860 sawtoothRow_range3868
  have h54 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3876 16 := rangeAll_append sawtoothRow_range3876 sawtoothRow_range3884
  have h55 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3892 16 := rangeAll_append sawtoothRow_range3892 sawtoothRow_range3900
  have h56 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3908 16 := rangeAll_append sawtoothRow_range3908 sawtoothRow_range3916
  have h57 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3924 16 := rangeAll_append sawtoothRow_range3924 sawtoothRow_range3932
  have h58 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3940 16 := rangeAll_append sawtoothRow_range3940 sawtoothRow_range3948
  have h59 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3956 16 := rangeAll_append sawtoothRow_range3956 sawtoothRow_range3964
  have h60 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3972 16 := rangeAll_append sawtoothRow_range3972 sawtoothRow_range3980
  have h61 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3988 16 := rangeAll_append sawtoothRow_range3988 sawtoothRow_range3996
  have h62 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      4004 12 := rangeAll_append sawtoothRow_range4004 sawtoothRow_range4012
  have h63 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3012 32 := rangeAll_append h0 h1
  have h64 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3044 32 := rangeAll_append h2 h3
  have h65 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3076 32 := rangeAll_append h4 h5
  have h66 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3108 32 := rangeAll_append h6 h7
  have h67 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3140 32 := rangeAll_append h8 h9
  have h68 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3172 32 := rangeAll_append h10 h11
  have h69 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3204 32 := rangeAll_append h12 h13
  have h70 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3236 32 := rangeAll_append h14 h15
  have h71 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3268 32 := rangeAll_append h16 h17
  have h72 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3300 32 := rangeAll_append h18 h19
  have h73 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3332 32 := rangeAll_append h20 h21
  have h74 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3364 32 := rangeAll_append h22 h23
  have h75 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3396 32 := rangeAll_append h24 h25
  have h76 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3428 32 := rangeAll_append h26 h27
  have h77 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3460 32 := rangeAll_append h28 h29
  have h78 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3492 32 := rangeAll_append h30 h31
  have h79 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3524 32 := rangeAll_append h32 h33
  have h80 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3556 32 := rangeAll_append h34 h35
  have h81 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3588 32 := rangeAll_append h36 h37
  have h82 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3620 32 := rangeAll_append h38 h39
  have h83 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3652 32 := rangeAll_append h40 h41
  have h84 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3684 32 := rangeAll_append h42 h43
  have h85 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3716 32 := rangeAll_append h44 h45
  have h86 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3748 32 := rangeAll_append h46 h47
  have h87 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3780 32 := rangeAll_append h48 h49
  have h88 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3812 32 := rangeAll_append h50 h51
  have h89 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3844 32 := rangeAll_append h52 h53
  have h90 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3876 32 := rangeAll_append h54 h55
  have h91 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3908 32 := rangeAll_append h56 h57
  have h92 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3940 32 := rangeAll_append h58 h59
  have h93 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3972 32 := rangeAll_append h60 h61
  have h94 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3012 64 := rangeAll_append h63 h64
  have h95 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3076 64 := rangeAll_append h65 h66
  have h96 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3140 64 := rangeAll_append h67 h68
  have h97 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3204 64 := rangeAll_append h69 h70
  have h98 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3268 64 := rangeAll_append h71 h72
  have h99 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3332 64 := rangeAll_append h73 h74
  have h100 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3396 64 := rangeAll_append h75 h76
  have h101 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3460 64 := rangeAll_append h77 h78
  have h102 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3524 64 := rangeAll_append h79 h80
  have h103 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3588 64 := rangeAll_append h81 h82
  have h104 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3652 64 := rangeAll_append h83 h84
  have h105 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3716 64 := rangeAll_append h85 h86
  have h106 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3780 64 := rangeAll_append h87 h88
  have h107 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3844 64 := rangeAll_append h89 h90
  have h108 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3908 64 := rangeAll_append h91 h92
  have h109 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3972 44 := rangeAll_append h93 h62
  have h110 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3012 128 := rangeAll_append h94 h95
  have h111 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3140 128 := rangeAll_append h96 h97
  have h112 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3268 128 := rangeAll_append h98 h99
  have h113 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3396 128 := rangeAll_append h100 h101
  have h114 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3524 128 := rangeAll_append h102 h103
  have h115 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3652 128 := rangeAll_append h104 h105
  have h116 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3780 128 := rangeAll_append h106 h107
  have h117 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3908 108 := rangeAll_append h108 h109
  have h118 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3012 256 := rangeAll_append h110 h111
  have h119 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3268 256 := rangeAll_append h112 h113
  have h120 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3524 256 := rangeAll_append h114 h115
  have h121 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3780 236 := rangeAll_append h116 h117
  have h122 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3012 512 := rangeAll_append h118 h119
  have h123 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3524 492 := rangeAll_append h120 h121
  have h124 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3012 1004 := rangeAll_append h122 h123
  exact h124

end NavierStokes.Nonuniqueness.Exact.OddPairing
