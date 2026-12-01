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
# The even residual pairings at the nodes 500 to 524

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

/-- The packed values at the node `500`. -/
def evNode500 : ℕ := precomputed% 2280 0xc7b6323df0f58a89
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 500)
    (fun v ↦ evenKernel.profStage1 v 500) 500)

/-- At `β = 500π/3612`, the stored values `evNode500` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode500_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 500)
      (fun v ↦ evenKernel.profStage1 v 500) 500 evNode500 = true := by
  decide +kernel

/-- The packed values at the node `501`. -/
def evNode501 : ℕ := precomputed% 2280 0x10ebdb7dfb1db685
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 501)
    (fun v ↦ evenKernel.profStage1 v 501) 501)

/-- At `β = 501π/3612`, the stored values `evNode501` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode501_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 501)
      (fun v ↦ evenKernel.profStage1 v 501) 501 evNode501 = true := by
  decide +kernel

/-- The packed values at the node `502`. -/
def evNode502 : ℕ := precomputed% 2280 0x701ee712e8a0c94c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 502)
    (fun v ↦ evenKernel.profStage1 v 502) 502)

/-- At `β = 502π/3612`, the stored values `evNode502` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode502_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 502)
      (fun v ↦ evenKernel.profStage1 v 502) 502 evNode502 = true := by
  decide +kernel

/-- The packed values at the node `503`. -/
def evNode503 : ℕ := precomputed% 2280 0x629ae5e6515ea249
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 503)
    (fun v ↦ evenKernel.profStage1 v 503) 503)

/-- At `β = 503π/3612`, the stored values `evNode503` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode503_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 503)
      (fun v ↦ evenKernel.profStage1 v 503) 503 evNode503 = true := by
  decide +kernel

/-- The packed values at the node `504`. -/
def evNode504 : ℕ := precomputed% 2280 0xdd507a6c0ba6de83
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 504)
    (fun v ↦ evenKernel.profStage1 v 504) 504)

/-- At `β = 504π/3612`, the stored values `evNode504` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode504_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 504)
      (fun v ↦ evenKernel.profStage1 v 504) 504 evNode504 = true := by
  decide +kernel

/-- The packed values at the node `505`. -/
def evNode505 : ℕ := precomputed% 2280 0x5ee31e9626e9856b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 505)
    (fun v ↦ evenKernel.profStage1 v 505) 505)

/-- At `β = 505π/3612`, the stored values `evNode505` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode505_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 505)
      (fun v ↦ evenKernel.profStage1 v 505) 505 evNode505 = true := by
  decide +kernel

/-- The packed values at the node `506`. -/
def evNode506 : ℕ := precomputed% 2280 0x92fb631fb9f90b4b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 506)
    (fun v ↦ evenKernel.profStage1 v 506) 506)

/-- At `β = 506π/3612`, the stored values `evNode506` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode506_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 506)
      (fun v ↦ evenKernel.profStage1 v 506) 506 evNode506 = true := by
  decide +kernel

/-- The packed values at the node `507`. -/
def evNode507 : ℕ := precomputed% 2280 0x7deee428ef5707eb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 507)
    (fun v ↦ evenKernel.profStage1 v 507) 507)

/-- At `β = 507π/3612`, the stored values `evNode507` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode507_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 507)
      (fun v ↦ evenKernel.profStage1 v 507) 507 evNode507 = true := by
  decide +kernel

/-- The packed values at the node `508`. -/
def evNode508 : ℕ := precomputed% 2280 0x84cc75cd87b731c2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 508)
    (fun v ↦ evenKernel.profStage1 v 508) 508)

/-- At `β = 508π/3612`, the stored values `evNode508` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode508_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 508)
      (fun v ↦ evenKernel.profStage1 v 508) 508 evNode508 = true := by
  decide +kernel

/-- The packed values at the node `509`. -/
def evNode509 : ℕ := precomputed% 2280 0x25f191c8770d3400
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 509)
    (fun v ↦ evenKernel.profStage1 v 509) 509)

/-- At `β = 509π/3612`, the stored values `evNode509` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode509_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 509)
      (fun v ↦ evenKernel.profStage1 v 509) 509 evNode509 = true := by
  decide +kernel

/-- The packed values at the node `510`. -/
def evNode510 : ℕ := precomputed% 2280 0xcadd752659cefdc2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 510)
    (fun v ↦ evenKernel.profStage1 v 510) 510)

/-- At `β = 510π/3612`, the stored values `evNode510` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode510_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 510)
      (fun v ↦ evenKernel.profStage1 v 510) 510 evNode510 = true := by
  decide +kernel

/-- The packed values at the node `511`. -/
def evNode511 : ℕ := precomputed% 2280 0xb5f45d6681a42079
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 511)
    (fun v ↦ evenKernel.profStage1 v 511) 511)

/-- At `β = 511π/3612`, the stored values `evNode511` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode511_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 511)
      (fun v ↦ evenKernel.profStage1 v 511) 511 evNode511 = true := by
  decide +kernel

/-- The packed values at the node `512`. -/
def evNode512 : ℕ := precomputed% 2280 0x9d428ff362f69c45
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 512)
    (fun v ↦ evenKernel.profStage1 v 512) 512)

/-- At `β = 512π/3612`, the stored values `evNode512` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode512_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 512)
      (fun v ↦ evenKernel.profStage1 v 512) 512 evNode512 = true := by
  decide +kernel

/-- The packed values at the node `513`. -/
def evNode513 : ℕ := precomputed% 2280 0x31700aae0dd97cd8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 513)
    (fun v ↦ evenKernel.profStage1 v 513) 513)

/-- At `β = 513π/3612`, the stored values `evNode513` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode513_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 513)
      (fun v ↦ evenKernel.profStage1 v 513) 513 evNode513 = true := by
  decide +kernel

/-- The packed values at the node `514`. -/
def evNode514 : ℕ := precomputed% 2280 0x6e0515a52d23b2c9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 514)
    (fun v ↦ evenKernel.profStage1 v 514) 514)

/-- At `β = 514π/3612`, the stored values `evNode514` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode514_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 514)
      (fun v ↦ evenKernel.profStage1 v 514) 514 evNode514 = true := by
  decide +kernel

/-- The packed values at the node `515`. -/
def evNode515 : ℕ := precomputed% 2280 0xec8729ee9f19f8ed
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 515)
    (fun v ↦ evenKernel.profStage1 v 515) 515)

/-- At `β = 515π/3612`, the stored values `evNode515` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode515_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 515)
      (fun v ↦ evenKernel.profStage1 v 515) 515 evNode515 = true := by
  decide +kernel

/-- The packed values at the node `516`. -/
def evNode516 : ℕ := precomputed% 2280 0xd521afe9050095dd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 516)
    (fun v ↦ evenKernel.profStage1 v 516) 516)

/-- At `β = 516π/3612`, the stored values `evNode516` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode516_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 516)
      (fun v ↦ evenKernel.profStage1 v 516) 516 evNode516 = true := by
  decide +kernel

/-- The packed values at the node `517`. -/
def evNode517 : ℕ := precomputed% 2280 0x2b73e7374939d701
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 517)
    (fun v ↦ evenKernel.profStage1 v 517) 517)

/-- At `β = 517π/3612`, the stored values `evNode517` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode517_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 517)
      (fun v ↦ evenKernel.profStage1 v 517) 517 evNode517 = true := by
  decide +kernel

/-- The packed values at the node `518`. -/
def evNode518 : ℕ := precomputed% 2280 0xb91af241033a9a1c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 518)
    (fun v ↦ evenKernel.profStage1 v 518) 518)

/-- At `β = 518π/3612`, the stored values `evNode518` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode518_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 518)
      (fun v ↦ evenKernel.profStage1 v 518) 518 evNode518 = true := by
  decide +kernel

/-- The packed values at the node `519`. -/
def evNode519 : ℕ := precomputed% 2280 0xfaa3d861d3bdd59e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 519)
    (fun v ↦ evenKernel.profStage1 v 519) 519)

/-- At `β = 519π/3612`, the stored values `evNode519` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode519_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 519)
      (fun v ↦ evenKernel.profStage1 v 519) 519 evNode519 = true := by
  decide +kernel

/-- The packed values at the node `520`. -/
def evNode520 : ℕ := precomputed% 2280 0xf5261557a74cd4fd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 520)
    (fun v ↦ evenKernel.profStage1 v 520) 520)

/-- At `β = 520π/3612`, the stored values `evNode520` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode520_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 520)
      (fun v ↦ evenKernel.profStage1 v 520) 520 evNode520 = true := by
  decide +kernel

/-- The packed values at the node `521`. -/
def evNode521 : ℕ := precomputed% 2280 0x6cf3956533284170
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 521)
    (fun v ↦ evenKernel.profStage1 v 521) 521)

/-- At `β = 521π/3612`, the stored values `evNode521` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode521_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 521)
      (fun v ↦ evenKernel.profStage1 v 521) 521 evNode521 = true := by
  decide +kernel

/-- The packed values at the node `522`. -/
def evNode522 : ℕ := precomputed% 2280 0xed894a7709ee84de
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 522)
    (fun v ↦ evenKernel.profStage1 v 522) 522)

/-- At `β = 522π/3612`, the stored values `evNode522` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode522_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 522)
      (fun v ↦ evenKernel.profStage1 v 522) 522 evNode522 = true := by
  decide +kernel

/-- The packed values at the node `523`. -/
def evNode523 : ℕ := precomputed% 2280 0xc9f22c0c2fc8f54e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 523)
    (fun v ↦ evenKernel.profStage1 v 523) 523)

/-- At `β = 523π/3612`, the stored values `evNode523` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode523_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 523)
      (fun v ↦ evenKernel.profStage1 v 523) 523 evNode523 = true := by
  decide +kernel

/-- The packed values at the node `524`. -/
def evNode524 : ℕ := precomputed% 2280 0xdf2e2b09efef536b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 524)
    (fun v ↦ evenKernel.profStage1 v 524) 524)

/-- At `β = 524π/3612`, the stored values `evNode524` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode524_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 524)
      (fun v ↦ evenKernel.profStage1 v 524) 524 evNode524 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
