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
# The even residual pairings at the nodes 575 to 599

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

/-- The packed values at the node `575`. -/
def evNode575 : ℕ := precomputed% 2280 0xb0676ecc6d556a0f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 575)
    (fun v ↦ evenKernel.profStage1 v 575) 575)

/-- At `β = 575π/3612`, the stored values `evNode575` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode575_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 575)
      (fun v ↦ evenKernel.profStage1 v 575) 575 evNode575 = true := by
  decide +kernel

/-- The packed values at the node `576`. -/
def evNode576 : ℕ := precomputed% 2280 0xafcd94331745154d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 576)
    (fun v ↦ evenKernel.profStage1 v 576) 576)

/-- At `β = 576π/3612`, the stored values `evNode576` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode576_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 576)
      (fun v ↦ evenKernel.profStage1 v 576) 576 evNode576 = true := by
  decide +kernel

/-- The packed values at the node `577`. -/
def evNode577 : ℕ := precomputed% 2280 0x9affd88569fca935
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 577)
    (fun v ↦ evenKernel.profStage1 v 577) 577)

/-- At `β = 577π/3612`, the stored values `evNode577` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode577_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 577)
      (fun v ↦ evenKernel.profStage1 v 577) 577 evNode577 = true := by
  decide +kernel

/-- The packed values at the node `578`. -/
def evNode578 : ℕ := precomputed% 2280 0x54ecf74d48ffdcd7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 578)
    (fun v ↦ evenKernel.profStage1 v 578) 578)

/-- At `β = 578π/3612`, the stored values `evNode578` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode578_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 578)
      (fun v ↦ evenKernel.profStage1 v 578) 578 evNode578 = true := by
  decide +kernel

/-- The packed values at the node `579`. -/
def evNode579 : ℕ := precomputed% 2280 0x9cd1005d2942c552
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 579)
    (fun v ↦ evenKernel.profStage1 v 579) 579)

/-- At `β = 579π/3612`, the stored values `evNode579` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode579_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 579)
      (fun v ↦ evenKernel.profStage1 v 579) 579 evNode579 = true := by
  decide +kernel

/-- The packed values at the node `580`. -/
def evNode580 : ℕ := precomputed% 2280 0x252f3c63dd621284
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 580)
    (fun v ↦ evenKernel.profStage1 v 580) 580)

/-- At `β = 580π/3612`, the stored values `evNode580` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode580_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 580)
      (fun v ↦ evenKernel.profStage1 v 580) 580 evNode580 = true := by
  decide +kernel

/-- The packed values at the node `581`. -/
def evNode581 : ℕ := precomputed% 2280 0xb85497cc797bc9f3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 581)
    (fun v ↦ evenKernel.profStage1 v 581) 581)

/-- At `β = 581π/3612`, the stored values `evNode581` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode581_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 581)
      (fun v ↦ evenKernel.profStage1 v 581) 581 evNode581 = true := by
  decide +kernel

/-- The packed values at the node `582`. -/
def evNode582 : ℕ := precomputed% 2280 0x45ed2d90b180e6c9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 582)
    (fun v ↦ evenKernel.profStage1 v 582) 582)

/-- At `β = 582π/3612`, the stored values `evNode582` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode582_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 582)
      (fun v ↦ evenKernel.profStage1 v 582) 582 evNode582 = true := by
  decide +kernel

/-- The packed values at the node `583`. -/
def evNode583 : ℕ := precomputed% 2280 0x06f3e23962ced719
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 583)
    (fun v ↦ evenKernel.profStage1 v 583) 583)

/-- At `β = 583π/3612`, the stored values `evNode583` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode583_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 583)
      (fun v ↦ evenKernel.profStage1 v 583) 583 evNode583 = true := by
  decide +kernel

/-- The packed values at the node `584`. -/
def evNode584 : ℕ := precomputed% 2280 0x1434a56f479f6e86
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 584)
    (fun v ↦ evenKernel.profStage1 v 584) 584)

/-- At `β = 584π/3612`, the stored values `evNode584` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode584_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 584)
      (fun v ↦ evenKernel.profStage1 v 584) 584 evNode584 = true := by
  decide +kernel

/-- The packed values at the node `585`. -/
def evNode585 : ℕ := precomputed% 2280 0x4f0da090138f2707
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 585)
    (fun v ↦ evenKernel.profStage1 v 585) 585)

/-- At `β = 585π/3612`, the stored values `evNode585` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode585_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 585)
      (fun v ↦ evenKernel.profStage1 v 585) 585 evNode585 = true := by
  decide +kernel

/-- The packed values at the node `586`. -/
def evNode586 : ℕ := precomputed% 2280 0x593b2a191350ff83
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 586)
    (fun v ↦ evenKernel.profStage1 v 586) 586)

/-- At `β = 586π/3612`, the stored values `evNode586` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode586_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 586)
      (fun v ↦ evenKernel.profStage1 v 586) 586 evNode586 = true := by
  decide +kernel

/-- The packed values at the node `587`. -/
def evNode587 : ℕ := precomputed% 2280 0x0971327bc6d917de
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 587)
    (fun v ↦ evenKernel.profStage1 v 587) 587)

/-- At `β = 587π/3612`, the stored values `evNode587` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode587_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 587)
      (fun v ↦ evenKernel.profStage1 v 587) 587 evNode587 = true := by
  decide +kernel

/-- The packed values at the node `588`. -/
def evNode588 : ℕ := precomputed% 2280 0xbd26e1033a1253ce
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 588)
    (fun v ↦ evenKernel.profStage1 v 588) 588)

/-- At `β = 588π/3612`, the stored values `evNode588` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode588_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 588)
      (fun v ↦ evenKernel.profStage1 v 588) 588 evNode588 = true := by
  decide +kernel

/-- The packed values at the node `589`. -/
def evNode589 : ℕ := precomputed% 2280 0x6f0fd8808f9bdbcc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 589)
    (fun v ↦ evenKernel.profStage1 v 589) 589)

/-- At `β = 589π/3612`, the stored values `evNode589` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode589_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 589)
      (fun v ↦ evenKernel.profStage1 v 589) 589 evNode589 = true := by
  decide +kernel

/-- The packed values at the node `590`. -/
def evNode590 : ℕ := precomputed% 2280 0x11a4ad01aadf7719
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 590)
    (fun v ↦ evenKernel.profStage1 v 590) 590)

/-- At `β = 590π/3612`, the stored values `evNode590` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode590_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 590)
      (fun v ↦ evenKernel.profStage1 v 590) 590 evNode590 = true := by
  decide +kernel

/-- The packed values at the node `591`. -/
def evNode591 : ℕ := precomputed% 2280 0x8044fa0fcfe3721d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 591)
    (fun v ↦ evenKernel.profStage1 v 591) 591)

/-- At `β = 591π/3612`, the stored values `evNode591` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode591_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 591)
      (fun v ↦ evenKernel.profStage1 v 591) 591 evNode591 = true := by
  decide +kernel

/-- The packed values at the node `592`. -/
def evNode592 : ℕ := precomputed% 2280 0x4c03c1155f310eff
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 592)
    (fun v ↦ evenKernel.profStage1 v 592) 592)

/-- At `β = 592π/3612`, the stored values `evNode592` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode592_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 592)
      (fun v ↦ evenKernel.profStage1 v 592) 592 evNode592 = true := by
  decide +kernel

/-- The packed values at the node `593`. -/
def evNode593 : ℕ := precomputed% 2280 0x12f8dcf149a5f0a4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 593)
    (fun v ↦ evenKernel.profStage1 v 593) 593)

/-- At `β = 593π/3612`, the stored values `evNode593` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode593_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 593)
      (fun v ↦ evenKernel.profStage1 v 593) 593 evNode593 = true := by
  decide +kernel

/-- The packed values at the node `594`. -/
def evNode594 : ℕ := precomputed% 2280 0xe70e8167a50b5cc2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 594)
    (fun v ↦ evenKernel.profStage1 v 594) 594)

/-- At `β = 594π/3612`, the stored values `evNode594` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode594_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 594)
      (fun v ↦ evenKernel.profStage1 v 594) 594 evNode594 = true := by
  decide +kernel

/-- The packed values at the node `595`. -/
def evNode595 : ℕ := precomputed% 2280 0xecebcfb734aba6a3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 595)
    (fun v ↦ evenKernel.profStage1 v 595) 595)

/-- At `β = 595π/3612`, the stored values `evNode595` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode595_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 595)
      (fun v ↦ evenKernel.profStage1 v 595) 595 evNode595 = true := by
  decide +kernel

/-- The packed values at the node `596`. -/
def evNode596 : ℕ := precomputed% 2280 0x9639cbc3da60b89a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 596)
    (fun v ↦ evenKernel.profStage1 v 596) 596)

/-- At `β = 596π/3612`, the stored values `evNode596` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode596_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 596)
      (fun v ↦ evenKernel.profStage1 v 596) 596 evNode596 = true := by
  decide +kernel

/-- The packed values at the node `597`. -/
def evNode597 : ℕ := precomputed% 2280 0x9498db033cd8f02a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 597)
    (fun v ↦ evenKernel.profStage1 v 597) 597)

/-- At `β = 597π/3612`, the stored values `evNode597` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode597_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 597)
      (fun v ↦ evenKernel.profStage1 v 597) 597 evNode597 = true := by
  decide +kernel

/-- The packed values at the node `598`. -/
def evNode598 : ℕ := precomputed% 2280 0xb54e93721382fcd6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 598)
    (fun v ↦ evenKernel.profStage1 v 598) 598)

/-- At `β = 598π/3612`, the stored values `evNode598` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode598_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 598)
      (fun v ↦ evenKernel.profStage1 v 598) 598 evNode598 = true := by
  decide +kernel

/-- The packed values at the node `599`. -/
def evNode599 : ℕ := precomputed% 2280 0x1d9989d4dc7a527c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 599)
    (fun v ↦ evenKernel.profStage1 v 599) 599)

/-- At `β = 599π/3612`, the stored values `evNode599` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode599_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 599)
      (fun v ↦ evenKernel.profStage1 v 599) 599 evNode599 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
