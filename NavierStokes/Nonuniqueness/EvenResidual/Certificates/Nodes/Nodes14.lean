/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Instance -- shake: keep

/-!
# The even residual pairings at the nodes 350 to 374

For every node `j` of this range, `evNode j` stores the packed pairings of the 19 stored even
fields, each with itself, and the squared norms of their rounded rows at `β = jπ/3612` (computed
beforehand by the compiled code of `evNodePack` and read from its data file by `precomputed%`), and
the kernel checks `evNodeCheck` with it: the bounds of the node constants, the guards of the
scalars, of the series and of the rounded residual rows, and the packed values equal to the stored
value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The packed values at the node `350`. -/
def evNode350 : ℕ := precomputed% 2280 0xbb4186797d06a51c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 350)
    (fun v ↦ evenKernel.profStage1 v 350) 350)

/-- At `β = 350π/3612`, the stored values `evNode350` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode350_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 350)
      (fun v ↦ evenKernel.profStage1 v 350) 350 evNode350 = true := by
  decide +kernel

/-- The packed values at the node `351`. -/
def evNode351 : ℕ := precomputed% 2280 0xc0d1b7cbd785dc78
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 351)
    (fun v ↦ evenKernel.profStage1 v 351) 351)

/-- At `β = 351π/3612`, the stored values `evNode351` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode351_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 351)
      (fun v ↦ evenKernel.profStage1 v 351) 351 evNode351 = true := by
  decide +kernel

/-- The packed values at the node `352`. -/
def evNode352 : ℕ := precomputed% 2280 0xbded021054966c24
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 352)
    (fun v ↦ evenKernel.profStage1 v 352) 352)

/-- At `β = 352π/3612`, the stored values `evNode352` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode352_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 352)
      (fun v ↦ evenKernel.profStage1 v 352) 352 evNode352 = true := by
  decide +kernel

/-- The packed values at the node `353`. -/
def evNode353 : ℕ := precomputed% 2280 0x94148c27ff687298
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 353)
    (fun v ↦ evenKernel.profStage1 v 353) 353)

/-- At `β = 353π/3612`, the stored values `evNode353` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode353_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 353)
      (fun v ↦ evenKernel.profStage1 v 353) 353 evNode353 = true := by
  decide +kernel

/-- The packed values at the node `354`. -/
def evNode354 : ℕ := precomputed% 2280 0x4c084be3c51fe058
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 354)
    (fun v ↦ evenKernel.profStage1 v 354) 354)

/-- At `β = 354π/3612`, the stored values `evNode354` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode354_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 354)
      (fun v ↦ evenKernel.profStage1 v 354) 354 evNode354 = true := by
  decide +kernel

/-- The packed values at the node `355`. -/
def evNode355 : ℕ := precomputed% 2280 0xb7d0dba0df2adcb5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 355)
    (fun v ↦ evenKernel.profStage1 v 355) 355)

/-- At `β = 355π/3612`, the stored values `evNode355` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode355_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 355)
      (fun v ↦ evenKernel.profStage1 v 355) 355 evNode355 = true := by
  decide +kernel

/-- The packed values at the node `356`. -/
def evNode356 : ℕ := precomputed% 2280 0x3800a1b3c9e702a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 356)
    (fun v ↦ evenKernel.profStage1 v 356) 356)

/-- At `β = 356π/3612`, the stored values `evNode356` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode356_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 356)
      (fun v ↦ evenKernel.profStage1 v 356) 356 evNode356 = true := by
  decide +kernel

/-- The packed values at the node `357`. -/
def evNode357 : ℕ := precomputed% 2280 0xdb11a90314fd7bc1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 357)
    (fun v ↦ evenKernel.profStage1 v 357) 357)

/-- At `β = 357π/3612`, the stored values `evNode357` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode357_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 357)
      (fun v ↦ evenKernel.profStage1 v 357) 357 evNode357 = true := by
  decide +kernel

/-- The packed values at the node `358`. -/
def evNode358 : ℕ := precomputed% 2280 0xd2907cacfe95e7fd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 358)
    (fun v ↦ evenKernel.profStage1 v 358) 358)

/-- At `β = 358π/3612`, the stored values `evNode358` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode358_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 358)
      (fun v ↦ evenKernel.profStage1 v 358) 358 evNode358 = true := by
  decide +kernel

/-- The packed values at the node `359`. -/
def evNode359 : ℕ := precomputed% 2280 0x63e77e91db332402
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 359)
    (fun v ↦ evenKernel.profStage1 v 359) 359)

/-- At `β = 359π/3612`, the stored values `evNode359` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode359_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 359)
      (fun v ↦ evenKernel.profStage1 v 359) 359 evNode359 = true := by
  decide +kernel

/-- The packed values at the node `360`. -/
def evNode360 : ℕ := precomputed% 2280 0xb7adb83ead8f99b3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 360)
    (fun v ↦ evenKernel.profStage1 v 360) 360)

/-- At `β = 360π/3612`, the stored values `evNode360` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode360_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 360)
      (fun v ↦ evenKernel.profStage1 v 360) 360 evNode360 = true := by
  decide +kernel

/-- The packed values at the node `361`. -/
def evNode361 : ℕ := precomputed% 2280 0xb93b3cb590728727
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 361)
    (fun v ↦ evenKernel.profStage1 v 361) 361)

/-- At `β = 361π/3612`, the stored values `evNode361` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode361_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 361)
      (fun v ↦ evenKernel.profStage1 v 361) 361 evNode361 = true := by
  decide +kernel

/-- The packed values at the node `362`. -/
def evNode362 : ℕ := precomputed% 2280 0xd3a03c29a116bfd9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 362)
    (fun v ↦ evenKernel.profStage1 v 362) 362)

/-- At `β = 362π/3612`, the stored values `evNode362` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode362_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 362)
      (fun v ↦ evenKernel.profStage1 v 362) 362 evNode362 = true := by
  decide +kernel

/-- The packed values at the node `363`. -/
def evNode363 : ℕ := precomputed% 2280 0x57c0a0c15d2cfda9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 363)
    (fun v ↦ evenKernel.profStage1 v 363) 363)

/-- At `β = 363π/3612`, the stored values `evNode363` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode363_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 363)
      (fun v ↦ evenKernel.profStage1 v 363) 363 evNode363 = true := by
  decide +kernel

/-- The packed values at the node `364`. -/
def evNode364 : ℕ := precomputed% 2280 0xc75c69fdf7480d46
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 364)
    (fun v ↦ evenKernel.profStage1 v 364) 364)

/-- At `β = 364π/3612`, the stored values `evNode364` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode364_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 364)
      (fun v ↦ evenKernel.profStage1 v 364) 364 evNode364 = true := by
  decide +kernel

/-- The packed values at the node `365`. -/
def evNode365 : ℕ := precomputed% 2280 0xbbe5e5ec8a69851d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 365)
    (fun v ↦ evenKernel.profStage1 v 365) 365)

/-- At `β = 365π/3612`, the stored values `evNode365` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode365_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 365)
      (fun v ↦ evenKernel.profStage1 v 365) 365 evNode365 = true := by
  decide +kernel

/-- The packed values at the node `366`. -/
def evNode366 : ℕ := precomputed% 2280 0x2f5152cd3dde49cd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 366)
    (fun v ↦ evenKernel.profStage1 v 366) 366)

/-- At `β = 366π/3612`, the stored values `evNode366` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode366_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 366)
      (fun v ↦ evenKernel.profStage1 v 366) 366 evNode366 = true := by
  decide +kernel

/-- The packed values at the node `367`. -/
def evNode367 : ℕ := precomputed% 2280 0xc47ce423cb4618d1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 367)
    (fun v ↦ evenKernel.profStage1 v 367) 367)

/-- At `β = 367π/3612`, the stored values `evNode367` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode367_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 367)
      (fun v ↦ evenKernel.profStage1 v 367) 367 evNode367 = true := by
  decide +kernel

/-- The packed values at the node `368`. -/
def evNode368 : ℕ := precomputed% 2280 0x93a990e9dd541d41
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 368)
    (fun v ↦ evenKernel.profStage1 v 368) 368)

/-- At `β = 368π/3612`, the stored values `evNode368` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode368_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 368)
      (fun v ↦ evenKernel.profStage1 v 368) 368 evNode368 = true := by
  decide +kernel

/-- The packed values at the node `369`. -/
def evNode369 : ℕ := precomputed% 2280 0x1bbf3deff4668b5a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 369)
    (fun v ↦ evenKernel.profStage1 v 369) 369)

/-- At `β = 369π/3612`, the stored values `evNode369` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode369_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 369)
      (fun v ↦ evenKernel.profStage1 v 369) 369 evNode369 = true := by
  decide +kernel

/-- The packed values at the node `370`. -/
def evNode370 : ℕ := precomputed% 2280 0x6668cda8541adccf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 370)
    (fun v ↦ evenKernel.profStage1 v 370) 370)

/-- At `β = 370π/3612`, the stored values `evNode370` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode370_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 370)
      (fun v ↦ evenKernel.profStage1 v 370) 370 evNode370 = true := by
  decide +kernel

/-- The packed values at the node `371`. -/
def evNode371 : ℕ := precomputed% 2280 0x4448401d5a8dca47
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 371)
    (fun v ↦ evenKernel.profStage1 v 371) 371)

/-- At `β = 371π/3612`, the stored values `evNode371` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode371_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 371)
      (fun v ↦ evenKernel.profStage1 v 371) 371 evNode371 = true := by
  decide +kernel

/-- The packed values at the node `372`. -/
def evNode372 : ℕ := precomputed% 2280 0xcdcbd0c9a95257e4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 372)
    (fun v ↦ evenKernel.profStage1 v 372) 372)

/-- At `β = 372π/3612`, the stored values `evNode372` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode372_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 372)
      (fun v ↦ evenKernel.profStage1 v 372) 372 evNode372 = true := by
  decide +kernel

/-- The packed values at the node `373`. -/
def evNode373 : ℕ := precomputed% 2280 0xc074e76c525af9f4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 373)
    (fun v ↦ evenKernel.profStage1 v 373) 373)

/-- At `β = 373π/3612`, the stored values `evNode373` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode373_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 373)
      (fun v ↦ evenKernel.profStage1 v 373) 373 evNode373 = true := by
  decide +kernel

/-- The packed values at the node `374`. -/
def evNode374 : ℕ := precomputed% 2280 0x701a7cfb78e126d2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 374)
    (fun v ↦ evenKernel.profStage1 v 374) 374)

/-- At `β = 374π/3612`, the stored values `evNode374` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode374_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 374)
      (fun v ↦ evenKernel.profStage1 v 374) 374 evNode374 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
