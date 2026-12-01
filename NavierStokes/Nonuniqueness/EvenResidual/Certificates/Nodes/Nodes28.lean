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
# The even residual pairings at the nodes 700 to 724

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

/-- The packed values at the node `700`. -/
def evNode700 : ℕ := precomputed% 2280 0xee0150175e61fe09
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 700)
    (fun v ↦ evenKernel.profStage1 v 700) 700)

/-- At `β = 700π/3612`, the stored values `evNode700` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode700_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 700)
      (fun v ↦ evenKernel.profStage1 v 700) 700 evNode700 = true := by
  decide +kernel

/-- The packed values at the node `701`. -/
def evNode701 : ℕ := precomputed% 2280 0xf33bcc2a9b0ea3c0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 701)
    (fun v ↦ evenKernel.profStage1 v 701) 701)

/-- At `β = 701π/3612`, the stored values `evNode701` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode701_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 701)
      (fun v ↦ evenKernel.profStage1 v 701) 701 evNode701 = true := by
  decide +kernel

/-- The packed values at the node `702`. -/
def evNode702 : ℕ := precomputed% 2280 0x2d73000c8606391d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 702)
    (fun v ↦ evenKernel.profStage1 v 702) 702)

/-- At `β = 702π/3612`, the stored values `evNode702` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode702_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 702)
      (fun v ↦ evenKernel.profStage1 v 702) 702 evNode702 = true := by
  decide +kernel

/-- The packed values at the node `703`. -/
def evNode703 : ℕ := precomputed% 2280 0x31951cb5e4d4dd7b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 703)
    (fun v ↦ evenKernel.profStage1 v 703) 703)

/-- At `β = 703π/3612`, the stored values `evNode703` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode703_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 703)
      (fun v ↦ evenKernel.profStage1 v 703) 703 evNode703 = true := by
  decide +kernel

/-- The packed values at the node `704`. -/
def evNode704 : ℕ := precomputed% 2280 0x22acd558f3e44cda
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 704)
    (fun v ↦ evenKernel.profStage1 v 704) 704)

/-- At `β = 704π/3612`, the stored values `evNode704` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode704_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 704)
      (fun v ↦ evenKernel.profStage1 v 704) 704 evNode704 = true := by
  decide +kernel

/-- The packed values at the node `705`. -/
def evNode705 : ℕ := precomputed% 2280 0x84dcc9bee5a6860e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 705)
    (fun v ↦ evenKernel.profStage1 v 705) 705)

/-- At `β = 705π/3612`, the stored values `evNode705` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode705_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 705)
      (fun v ↦ evenKernel.profStage1 v 705) 705 evNode705 = true := by
  decide +kernel

/-- The packed values at the node `706`. -/
def evNode706 : ℕ := precomputed% 2280 0xd922e4e0642bdc99
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 706)
    (fun v ↦ evenKernel.profStage1 v 706) 706)

/-- At `β = 706π/3612`, the stored values `evNode706` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode706_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 706)
      (fun v ↦ evenKernel.profStage1 v 706) 706 evNode706 = true := by
  decide +kernel

/-- The packed values at the node `707`. -/
def evNode707 : ℕ := precomputed% 2280 0xf2f589a816ce9a11
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 707)
    (fun v ↦ evenKernel.profStage1 v 707) 707)

/-- At `β = 707π/3612`, the stored values `evNode707` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode707_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 707)
      (fun v ↦ evenKernel.profStage1 v 707) 707 evNode707 = true := by
  decide +kernel

/-- The packed values at the node `708`. -/
def evNode708 : ℕ := precomputed% 2280 0x6d8c29da4357bba9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 708)
    (fun v ↦ evenKernel.profStage1 v 708) 708)

/-- At `β = 708π/3612`, the stored values `evNode708` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode708_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 708)
      (fun v ↦ evenKernel.profStage1 v 708) 708 evNode708 = true := by
  decide +kernel

/-- The packed values at the node `709`. -/
def evNode709 : ℕ := precomputed% 2280 0xe16830ead8ba5fc7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 709)
    (fun v ↦ evenKernel.profStage1 v 709) 709)

/-- At `β = 709π/3612`, the stored values `evNode709` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode709_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 709)
      (fun v ↦ evenKernel.profStage1 v 709) 709 evNode709 = true := by
  decide +kernel

/-- The packed values at the node `710`. -/
def evNode710 : ℕ := precomputed% 2280 0x0cb67b1cae1fc36e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 710)
    (fun v ↦ evenKernel.profStage1 v 710) 710)

/-- At `β = 710π/3612`, the stored values `evNode710` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode710_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 710)
      (fun v ↦ evenKernel.profStage1 v 710) 710 evNode710 = true := by
  decide +kernel

/-- The packed values at the node `711`. -/
def evNode711 : ℕ := precomputed% 2280 0x4407bfc0784736ea
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 711)
    (fun v ↦ evenKernel.profStage1 v 711) 711)

/-- At `β = 711π/3612`, the stored values `evNode711` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode711_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 711)
      (fun v ↦ evenKernel.profStage1 v 711) 711 evNode711 = true := by
  decide +kernel

/-- The packed values at the node `712`. -/
def evNode712 : ℕ := precomputed% 2280 0x54a350d0a7dcb045
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 712)
    (fun v ↦ evenKernel.profStage1 v 712) 712)

/-- At `β = 712π/3612`, the stored values `evNode712` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode712_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 712)
      (fun v ↦ evenKernel.profStage1 v 712) 712 evNode712 = true := by
  decide +kernel

/-- The packed values at the node `713`. -/
def evNode713 : ℕ := precomputed% 2280 0x216fd546283d9139
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 713)
    (fun v ↦ evenKernel.profStage1 v 713) 713)

/-- At `β = 713π/3612`, the stored values `evNode713` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode713_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 713)
      (fun v ↦ evenKernel.profStage1 v 713) 713 evNode713 = true := by
  decide +kernel

/-- The packed values at the node `714`. -/
def evNode714 : ℕ := precomputed% 2280 0xe0cfe3a5eb849a5e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 714)
    (fun v ↦ evenKernel.profStage1 v 714) 714)

/-- At `β = 714π/3612`, the stored values `evNode714` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode714_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 714)
      (fun v ↦ evenKernel.profStage1 v 714) 714 evNode714 = true := by
  decide +kernel

/-- The packed values at the node `715`. -/
def evNode715 : ℕ := precomputed% 2280 0x553c8a7e298729a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 715)
    (fun v ↦ evenKernel.profStage1 v 715) 715)

/-- At `β = 715π/3612`, the stored values `evNode715` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode715_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 715)
      (fun v ↦ evenKernel.profStage1 v 715) 715 evNode715 = true := by
  decide +kernel

/-- The packed values at the node `716`. -/
def evNode716 : ℕ := precomputed% 2280 0x145d555704d9d68b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 716)
    (fun v ↦ evenKernel.profStage1 v 716) 716)

/-- At `β = 716π/3612`, the stored values `evNode716` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode716_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 716)
      (fun v ↦ evenKernel.profStage1 v 716) 716 evNode716 = true := by
  decide +kernel

/-- The packed values at the node `717`. -/
def evNode717 : ℕ := precomputed% 2280 0xde9755bf9aeb0216
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 717)
    (fun v ↦ evenKernel.profStage1 v 717) 717)

/-- At `β = 717π/3612`, the stored values `evNode717` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode717_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 717)
      (fun v ↦ evenKernel.profStage1 v 717) 717 evNode717 = true := by
  decide +kernel

/-- The packed values at the node `718`. -/
def evNode718 : ℕ := precomputed% 2280 0x42b3cfeb014f2eb2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 718)
    (fun v ↦ evenKernel.profStage1 v 718) 718)

/-- At `β = 718π/3612`, the stored values `evNode718` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode718_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 718)
      (fun v ↦ evenKernel.profStage1 v 718) 718 evNode718 = true := by
  decide +kernel

/-- The packed values at the node `719`. -/
def evNode719 : ℕ := precomputed% 2280 0xdc1546a0a673d18d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 719)
    (fun v ↦ evenKernel.profStage1 v 719) 719)

/-- At `β = 719π/3612`, the stored values `evNode719` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode719_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 719)
      (fun v ↦ evenKernel.profStage1 v 719) 719 evNode719 = true := by
  decide +kernel

/-- The packed values at the node `720`. -/
def evNode720 : ℕ := precomputed% 2280 0x1a37ca83f871bc05
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 720)
    (fun v ↦ evenKernel.profStage1 v 720) 720)

/-- At `β = 720π/3612`, the stored values `evNode720` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode720_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 720)
      (fun v ↦ evenKernel.profStage1 v 720) 720 evNode720 = true := by
  decide +kernel

/-- The packed values at the node `721`. -/
def evNode721 : ℕ := precomputed% 2280 0x9c07462206b51b3a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 721)
    (fun v ↦ evenKernel.profStage1 v 721) 721)

/-- At `β = 721π/3612`, the stored values `evNode721` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode721_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 721)
      (fun v ↦ evenKernel.profStage1 v 721) 721 evNode721 = true := by
  decide +kernel

/-- The packed values at the node `722`. -/
def evNode722 : ℕ := precomputed% 2280 0xb0885407466856ff
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 722)
    (fun v ↦ evenKernel.profStage1 v 722) 722)

/-- At `β = 722π/3612`, the stored values `evNode722` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode722_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 722)
      (fun v ↦ evenKernel.profStage1 v 722) 722 evNode722 = true := by
  decide +kernel

/-- The packed values at the node `723`. -/
def evNode723 : ℕ := precomputed% 2280 0x7f6913b0fd679b09
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 723)
    (fun v ↦ evenKernel.profStage1 v 723) 723)

/-- At `β = 723π/3612`, the stored values `evNode723` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode723_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 723)
      (fun v ↦ evenKernel.profStage1 v 723) 723 evNode723 = true := by
  decide +kernel

/-- The packed values at the node `724`. -/
def evNode724 : ℕ := precomputed% 2280 0x425bd89cda015f23
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 724)
    (fun v ↦ evenKernel.profStage1 v 724) 724)

/-- At `β = 724π/3612`, the stored values `evNode724` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode724_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 724)
      (fun v ↦ evenKernel.profStage1 v 724) 724 evNode724 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
