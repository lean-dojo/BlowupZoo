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
# The even residual pairings at the nodes 650 to 674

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

/-- The packed values at the node `650`. -/
def evNode650 : ℕ := precomputed% 2280 0xafa883b220f4dbc9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 650)
    (fun v ↦ evenKernel.profStage1 v 650) 650)

/-- At `β = 650π/3612`, the stored values `evNode650` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode650_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 650)
      (fun v ↦ evenKernel.profStage1 v 650) 650 evNode650 = true := by
  decide +kernel

/-- The packed values at the node `651`. -/
def evNode651 : ℕ := precomputed% 2280 0xad5ba78d561c4897
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 651)
    (fun v ↦ evenKernel.profStage1 v 651) 651)

/-- At `β = 651π/3612`, the stored values `evNode651` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode651_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 651)
      (fun v ↦ evenKernel.profStage1 v 651) 651 evNode651 = true := by
  decide +kernel

/-- The packed values at the node `652`. -/
def evNode652 : ℕ := precomputed% 2280 0x9174b1618f1430bf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 652)
    (fun v ↦ evenKernel.profStage1 v 652) 652)

/-- At `β = 652π/3612`, the stored values `evNode652` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode652_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 652)
      (fun v ↦ evenKernel.profStage1 v 652) 652 evNode652 = true := by
  decide +kernel

/-- The packed values at the node `653`. -/
def evNode653 : ℕ := precomputed% 2280 0xe68ad5b1a211e4a1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 653)
    (fun v ↦ evenKernel.profStage1 v 653) 653)

/-- At `β = 653π/3612`, the stored values `evNode653` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode653_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 653)
      (fun v ↦ evenKernel.profStage1 v 653) 653 evNode653 = true := by
  decide +kernel

/-- The packed values at the node `654`. -/
def evNode654 : ℕ := precomputed% 2280 0x1cb49f41799e1566
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 654)
    (fun v ↦ evenKernel.profStage1 v 654) 654)

/-- At `β = 654π/3612`, the stored values `evNode654` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode654_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 654)
      (fun v ↦ evenKernel.profStage1 v 654) 654 evNode654 = true := by
  decide +kernel

/-- The packed values at the node `655`. -/
def evNode655 : ℕ := precomputed% 2280 0xc0a2d3abfb9f8937
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 655)
    (fun v ↦ evenKernel.profStage1 v 655) 655)

/-- At `β = 655π/3612`, the stored values `evNode655` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode655_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 655)
      (fun v ↦ evenKernel.profStage1 v 655) 655 evNode655 = true := by
  decide +kernel

/-- The packed values at the node `656`. -/
def evNode656 : ℕ := precomputed% 2280 0x8ee3c8c94763a75f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 656)
    (fun v ↦ evenKernel.profStage1 v 656) 656)

/-- At `β = 656π/3612`, the stored values `evNode656` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode656_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 656)
      (fun v ↦ evenKernel.profStage1 v 656) 656 evNode656 = true := by
  decide +kernel

/-- The packed values at the node `657`. -/
def evNode657 : ℕ := precomputed% 2280 0xcf6a7179ead9ba7f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 657)
    (fun v ↦ evenKernel.profStage1 v 657) 657)

/-- At `β = 657π/3612`, the stored values `evNode657` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode657_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 657)
      (fun v ↦ evenKernel.profStage1 v 657) 657 evNode657 = true := by
  decide +kernel

/-- The packed values at the node `658`. -/
def evNode658 : ℕ := precomputed% 2280 0xafbcbb8d9fbd36fd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 658)
    (fun v ↦ evenKernel.profStage1 v 658) 658)

/-- At `β = 658π/3612`, the stored values `evNode658` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode658_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 658)
      (fun v ↦ evenKernel.profStage1 v 658) 658 evNode658 = true := by
  decide +kernel

/-- The packed values at the node `659`. -/
def evNode659 : ℕ := precomputed% 2280 0xf517cc7f9dab6798
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 659)
    (fun v ↦ evenKernel.profStage1 v 659) 659)

/-- At `β = 659π/3612`, the stored values `evNode659` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode659_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 659)
      (fun v ↦ evenKernel.profStage1 v 659) 659 evNode659 = true := by
  decide +kernel

/-- The packed values at the node `660`. -/
def evNode660 : ℕ := precomputed% 2280 0x5ec03a21ad3406ad
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 660)
    (fun v ↦ evenKernel.profStage1 v 660) 660)

/-- At `β = 660π/3612`, the stored values `evNode660` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode660_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 660)
      (fun v ↦ evenKernel.profStage1 v 660) 660 evNode660 = true := by
  decide +kernel

/-- The packed values at the node `661`. -/
def evNode661 : ℕ := precomputed% 2280 0xe66e827e1173fb84
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 661)
    (fun v ↦ evenKernel.profStage1 v 661) 661)

/-- At `β = 661π/3612`, the stored values `evNode661` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode661_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 661)
      (fun v ↦ evenKernel.profStage1 v 661) 661 evNode661 = true := by
  decide +kernel

/-- The packed values at the node `662`. -/
def evNode662 : ℕ := precomputed% 2280 0x2b5dcab8f488c006
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 662)
    (fun v ↦ evenKernel.profStage1 v 662) 662)

/-- At `β = 662π/3612`, the stored values `evNode662` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode662_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 662)
      (fun v ↦ evenKernel.profStage1 v 662) 662 evNode662 = true := by
  decide +kernel

/-- The packed values at the node `663`. -/
def evNode663 : ℕ := precomputed% 2280 0xfa9eef0a99784c38
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 663)
    (fun v ↦ evenKernel.profStage1 v 663) 663)

/-- At `β = 663π/3612`, the stored values `evNode663` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode663_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 663)
      (fun v ↦ evenKernel.profStage1 v 663) 663 evNode663 = true := by
  decide +kernel

/-- The packed values at the node `664`. -/
def evNode664 : ℕ := precomputed% 2280 0x58b38592c47ca057
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 664)
    (fun v ↦ evenKernel.profStage1 v 664) 664)

/-- At `β = 664π/3612`, the stored values `evNode664` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode664_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 664)
      (fun v ↦ evenKernel.profStage1 v 664) 664 evNode664 = true := by
  decide +kernel

/-- The packed values at the node `665`. -/
def evNode665 : ℕ := precomputed% 2280 0xad1410411f9d3383
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 665)
    (fun v ↦ evenKernel.profStage1 v 665) 665)

/-- At `β = 665π/3612`, the stored values `evNode665` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode665_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 665)
      (fun v ↦ evenKernel.profStage1 v 665) 665 evNode665 = true := by
  decide +kernel

/-- The packed values at the node `666`. -/
def evNode666 : ℕ := precomputed% 2280 0x033fcd2e828350c9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 666)
    (fun v ↦ evenKernel.profStage1 v 666) 666)

/-- At `β = 666π/3612`, the stored values `evNode666` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode666_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 666)
      (fun v ↦ evenKernel.profStage1 v 666) 666 evNode666 = true := by
  decide +kernel

/-- The packed values at the node `667`. -/
def evNode667 : ℕ := precomputed% 2280 0x2db8da772c8cacdb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 667)
    (fun v ↦ evenKernel.profStage1 v 667) 667)

/-- At `β = 667π/3612`, the stored values `evNode667` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode667_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 667)
      (fun v ↦ evenKernel.profStage1 v 667) 667 evNode667 = true := by
  decide +kernel

/-- The packed values at the node `668`. -/
def evNode668 : ℕ := precomputed% 2280 0xfe104e90ec4afac5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 668)
    (fun v ↦ evenKernel.profStage1 v 668) 668)

/-- At `β = 668π/3612`, the stored values `evNode668` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode668_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 668)
      (fun v ↦ evenKernel.profStage1 v 668) 668 evNode668 = true := by
  decide +kernel

/-- The packed values at the node `669`. -/
def evNode669 : ℕ := precomputed% 2280 0x1067303f2e51abc8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 669)
    (fun v ↦ evenKernel.profStage1 v 669) 669)

/-- At `β = 669π/3612`, the stored values `evNode669` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode669_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 669)
      (fun v ↦ evenKernel.profStage1 v 669) 669 evNode669 = true := by
  decide +kernel

/-- The packed values at the node `670`. -/
def evNode670 : ℕ := precomputed% 2280 0xbf62b5d0fe013614
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 670)
    (fun v ↦ evenKernel.profStage1 v 670) 670)

/-- At `β = 670π/3612`, the stored values `evNode670` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode670_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 670)
      (fun v ↦ evenKernel.profStage1 v 670) 670 evNode670 = true := by
  decide +kernel

/-- The packed values at the node `671`. -/
def evNode671 : ℕ := precomputed% 2280 0xb9618680a7bbe7f5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 671)
    (fun v ↦ evenKernel.profStage1 v 671) 671)

/-- At `β = 671π/3612`, the stored values `evNode671` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode671_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 671)
      (fun v ↦ evenKernel.profStage1 v 671) 671 evNode671 = true := by
  decide +kernel

/-- The packed values at the node `672`. -/
def evNode672 : ℕ := precomputed% 2280 0xdbf952d02e06dd74
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 672)
    (fun v ↦ evenKernel.profStage1 v 672) 672)

/-- At `β = 672π/3612`, the stored values `evNode672` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode672_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 672)
      (fun v ↦ evenKernel.profStage1 v 672) 672 evNode672 = true := by
  decide +kernel

/-- The packed values at the node `673`. -/
def evNode673 : ℕ := precomputed% 2280 0x3a3ac73f9cc43e70
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 673)
    (fun v ↦ evenKernel.profStage1 v 673) 673)

/-- At `β = 673π/3612`, the stored values `evNode673` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode673_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 673)
      (fun v ↦ evenKernel.profStage1 v 673) 673 evNode673 = true := by
  decide +kernel

/-- The packed values at the node `674`. -/
def evNode674 : ℕ := precomputed% 2280 0xf701e52f677c8a18
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 674)
    (fun v ↦ evenKernel.profStage1 v 674) 674)

/-- At `β = 674π/3612`, the stored values `evNode674` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode674_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 674)
      (fun v ↦ evenKernel.profStage1 v 674) 674 evNode674 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
