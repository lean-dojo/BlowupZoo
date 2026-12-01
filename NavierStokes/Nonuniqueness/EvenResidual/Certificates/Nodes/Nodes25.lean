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
# The even residual pairings at the nodes 625 to 649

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

/-- The packed values at the node `625`. -/
def evNode625 : ℕ := precomputed% 2280 0x3b4d70a7f25fa3d7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 625)
    (fun v ↦ evenKernel.profStage1 v 625) 625)

/-- At `β = 625π/3612`, the stored values `evNode625` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode625_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 625)
      (fun v ↦ evenKernel.profStage1 v 625) 625 evNode625 = true := by
  decide +kernel

/-- The packed values at the node `626`. -/
def evNode626 : ℕ := precomputed% 2280 0xbff5e4992b4f9400
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 626)
    (fun v ↦ evenKernel.profStage1 v 626) 626)

/-- At `β = 626π/3612`, the stored values `evNode626` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode626_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 626)
      (fun v ↦ evenKernel.profStage1 v 626) 626 evNode626 = true := by
  decide +kernel

/-- The packed values at the node `627`. -/
def evNode627 : ℕ := precomputed% 2280 0x782a849489283cfb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 627)
    (fun v ↦ evenKernel.profStage1 v 627) 627)

/-- At `β = 627π/3612`, the stored values `evNode627` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode627_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 627)
      (fun v ↦ evenKernel.profStage1 v 627) 627 evNode627 = true := by
  decide +kernel

/-- The packed values at the node `628`. -/
def evNode628 : ℕ := precomputed% 2280 0xaf14be3a4766668d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 628)
    (fun v ↦ evenKernel.profStage1 v 628) 628)

/-- At `β = 628π/3612`, the stored values `evNode628` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode628_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 628)
      (fun v ↦ evenKernel.profStage1 v 628) 628 evNode628 = true := by
  decide +kernel

/-- The packed values at the node `629`. -/
def evNode629 : ℕ := precomputed% 2280 0x74ce91cc294c8641
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 629)
    (fun v ↦ evenKernel.profStage1 v 629) 629)

/-- At `β = 629π/3612`, the stored values `evNode629` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode629_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 629)
      (fun v ↦ evenKernel.profStage1 v 629) 629 evNode629 = true := by
  decide +kernel

/-- The packed values at the node `630`. -/
def evNode630 : ℕ := precomputed% 2280 0x61c07384a60d3370
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 630)
    (fun v ↦ evenKernel.profStage1 v 630) 630)

/-- At `β = 630π/3612`, the stored values `evNode630` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode630_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 630)
      (fun v ↦ evenKernel.profStage1 v 630) 630 evNode630 = true := by
  decide +kernel

/-- The packed values at the node `631`. -/
def evNode631 : ℕ := precomputed% 2280 0x78c1349373baaf70
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 631)
    (fun v ↦ evenKernel.profStage1 v 631) 631)

/-- At `β = 631π/3612`, the stored values `evNode631` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode631_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 631)
      (fun v ↦ evenKernel.profStage1 v 631) 631 evNode631 = true := by
  decide +kernel

/-- The packed values at the node `632`. -/
def evNode632 : ℕ := precomputed% 2280 0xaa4bdd42ccf78e39
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 632)
    (fun v ↦ evenKernel.profStage1 v 632) 632)

/-- At `β = 632π/3612`, the stored values `evNode632` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode632_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 632)
      (fun v ↦ evenKernel.profStage1 v 632) 632 evNode632 = true := by
  decide +kernel

/-- The packed values at the node `633`. -/
def evNode633 : ℕ := precomputed% 2280 0x114810c75d583e7b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 633)
    (fun v ↦ evenKernel.profStage1 v 633) 633)

/-- At `β = 633π/3612`, the stored values `evNode633` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode633_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 633)
      (fun v ↦ evenKernel.profStage1 v 633) 633 evNode633 = true := by
  decide +kernel

/-- The packed values at the node `634`. -/
def evNode634 : ℕ := precomputed% 2280 0x7a87339a02897cd1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 634)
    (fun v ↦ evenKernel.profStage1 v 634) 634)

/-- At `β = 634π/3612`, the stored values `evNode634` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode634_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 634)
      (fun v ↦ evenKernel.profStage1 v 634) 634 evNode634 = true := by
  decide +kernel

/-- The packed values at the node `635`. -/
def evNode635 : ℕ := precomputed% 2280 0x3aecc9cda3d8d0fb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 635)
    (fun v ↦ evenKernel.profStage1 v 635) 635)

/-- At `β = 635π/3612`, the stored values `evNode635` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode635_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 635)
      (fun v ↦ evenKernel.profStage1 v 635) 635 evNode635 = true := by
  decide +kernel

/-- The packed values at the node `636`. -/
def evNode636 : ℕ := precomputed% 2280 0x077ce4d137464b22
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 636)
    (fun v ↦ evenKernel.profStage1 v 636) 636)

/-- At `β = 636π/3612`, the stored values `evNode636` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode636_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 636)
      (fun v ↦ evenKernel.profStage1 v 636) 636 evNode636 = true := by
  decide +kernel

/-- The packed values at the node `637`. -/
def evNode637 : ℕ := precomputed% 2280 0xcea54f9bdce1a157
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 637)
    (fun v ↦ evenKernel.profStage1 v 637) 637)

/-- At `β = 637π/3612`, the stored values `evNode637` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode637_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 637)
      (fun v ↦ evenKernel.profStage1 v 637) 637 evNode637 = true := by
  decide +kernel

/-- The packed values at the node `638`. -/
def evNode638 : ℕ := precomputed% 2280 0x4d84f72ee183df4d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 638)
    (fun v ↦ evenKernel.profStage1 v 638) 638)

/-- At `β = 638π/3612`, the stored values `evNode638` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode638_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 638)
      (fun v ↦ evenKernel.profStage1 v 638) 638 evNode638 = true := by
  decide +kernel

/-- The packed values at the node `639`. -/
def evNode639 : ℕ := precomputed% 2280 0xb6cb5180917c773b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 639)
    (fun v ↦ evenKernel.profStage1 v 639) 639)

/-- At `β = 639π/3612`, the stored values `evNode639` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode639_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 639)
      (fun v ↦ evenKernel.profStage1 v 639) 639 evNode639 = true := by
  decide +kernel

/-- The packed values at the node `640`. -/
def evNode640 : ℕ := precomputed% 2280 0x8564df830413676b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 640)
    (fun v ↦ evenKernel.profStage1 v 640) 640)

/-- At `β = 640π/3612`, the stored values `evNode640` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode640_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 640)
      (fun v ↦ evenKernel.profStage1 v 640) 640 evNode640 = true := by
  decide +kernel

/-- The packed values at the node `641`. -/
def evNode641 : ℕ := precomputed% 2280 0xcc7afdc6ff373dba
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 641)
    (fun v ↦ evenKernel.profStage1 v 641) 641)

/-- At `β = 641π/3612`, the stored values `evNode641` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode641_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 641)
      (fun v ↦ evenKernel.profStage1 v 641) 641 evNode641 = true := by
  decide +kernel

/-- The packed values at the node `642`. -/
def evNode642 : ℕ := precomputed% 2280 0x005c582f5f386ce1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 642)
    (fun v ↦ evenKernel.profStage1 v 642) 642)

/-- At `β = 642π/3612`, the stored values `evNode642` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode642_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 642)
      (fun v ↦ evenKernel.profStage1 v 642) 642 evNode642 = true := by
  decide +kernel

/-- The packed values at the node `643`. -/
def evNode643 : ℕ := precomputed% 2280 0x1d6cfbd8017f1d9c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 643)
    (fun v ↦ evenKernel.profStage1 v 643) 643)

/-- At `β = 643π/3612`, the stored values `evNode643` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode643_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 643)
      (fun v ↦ evenKernel.profStage1 v 643) 643 evNode643 = true := by
  decide +kernel

/-- The packed values at the node `644`. -/
def evNode644 : ℕ := precomputed% 2280 0xf207808b40e5df61
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 644)
    (fun v ↦ evenKernel.profStage1 v 644) 644)

/-- At `β = 644π/3612`, the stored values `evNode644` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode644_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 644)
      (fun v ↦ evenKernel.profStage1 v 644) 644 evNode644 = true := by
  decide +kernel

/-- The packed values at the node `645`. -/
def evNode645 : ℕ := precomputed% 2280 0x28a5564ba1ede1db
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 645)
    (fun v ↦ evenKernel.profStage1 v 645) 645)

/-- At `β = 645π/3612`, the stored values `evNode645` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode645_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 645)
      (fun v ↦ evenKernel.profStage1 v 645) 645 evNode645 = true := by
  decide +kernel

/-- The packed values at the node `646`. -/
def evNode646 : ℕ := precomputed% 2280 0xc134827c9ee3154a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 646)
    (fun v ↦ evenKernel.profStage1 v 646) 646)

/-- At `β = 646π/3612`, the stored values `evNode646` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode646_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 646)
      (fun v ↦ evenKernel.profStage1 v 646) 646 evNode646 = true := by
  decide +kernel

/-- The packed values at the node `647`. -/
def evNode647 : ℕ := precomputed% 2280 0xb6cb64fe2db39fe6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 647)
    (fun v ↦ evenKernel.profStage1 v 647) 647)

/-- At `β = 647π/3612`, the stored values `evNode647` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode647_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 647)
      (fun v ↦ evenKernel.profStage1 v 647) 647 evNode647 = true := by
  decide +kernel

/-- The packed values at the node `648`. -/
def evNode648 : ℕ := precomputed% 2280 0xf6a6a1709f94531c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 648)
    (fun v ↦ evenKernel.profStage1 v 648) 648)

/-- At `β = 648π/3612`, the stored values `evNode648` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode648_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 648)
      (fun v ↦ evenKernel.profStage1 v 648) 648 evNode648 = true := by
  decide +kernel

/-- The packed values at the node `649`. -/
def evNode649 : ℕ := precomputed% 2280 0x6233d2aa0884b9ee
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 649)
    (fun v ↦ evenKernel.profStage1 v 649) 649)

/-- At `β = 649π/3612`, the stored values `evNode649` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode649_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 649)
      (fun v ↦ evenKernel.profStage1 v 649) 649 evNode649 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
