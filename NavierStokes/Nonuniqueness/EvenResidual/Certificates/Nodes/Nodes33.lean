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
# The even residual pairings at the nodes 825 to 849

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

/-- The packed values at the node `825`. -/
def evNode825 : ℕ := precomputed% 2280 0xaddc9432bfc15b2c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 825)
    (fun v ↦ evenKernel.profStage1 v 825) 825)

/-- At `β = 825π/3612`, the stored values `evNode825` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode825_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 825)
      (fun v ↦ evenKernel.profStage1 v 825) 825 evNode825 = true := by
  decide +kernel

/-- The packed values at the node `826`. -/
def evNode826 : ℕ := precomputed% 2280 0xca9dd1d9425d7868
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 826)
    (fun v ↦ evenKernel.profStage1 v 826) 826)

/-- At `β = 826π/3612`, the stored values `evNode826` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode826_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 826)
      (fun v ↦ evenKernel.profStage1 v 826) 826 evNode826 = true := by
  decide +kernel

/-- The packed values at the node `827`. -/
def evNode827 : ℕ := precomputed% 2280 0x7311269cfc7ca33a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 827)
    (fun v ↦ evenKernel.profStage1 v 827) 827)

/-- At `β = 827π/3612`, the stored values `evNode827` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode827_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 827)
      (fun v ↦ evenKernel.profStage1 v 827) 827 evNode827 = true := by
  decide +kernel

/-- The packed values at the node `828`. -/
def evNode828 : ℕ := precomputed% 2280 0x5b2b6f996508c5b0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 828)
    (fun v ↦ evenKernel.profStage1 v 828) 828)

/-- At `β = 828π/3612`, the stored values `evNode828` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode828_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 828)
      (fun v ↦ evenKernel.profStage1 v 828) 828 evNode828 = true := by
  decide +kernel

/-- The packed values at the node `829`. -/
def evNode829 : ℕ := precomputed% 2280 0xbe52c2108d50f5e4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 829)
    (fun v ↦ evenKernel.profStage1 v 829) 829)

/-- At `β = 829π/3612`, the stored values `evNode829` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode829_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 829)
      (fun v ↦ evenKernel.profStage1 v 829) 829 evNode829 = true := by
  decide +kernel

/-- The packed values at the node `830`. -/
def evNode830 : ℕ := precomputed% 2280 0xba249057f6d6c564
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 830)
    (fun v ↦ evenKernel.profStage1 v 830) 830)

/-- At `β = 830π/3612`, the stored values `evNode830` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode830_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 830)
      (fun v ↦ evenKernel.profStage1 v 830) 830 evNode830 = true := by
  decide +kernel

/-- The packed values at the node `831`. -/
def evNode831 : ℕ := precomputed% 2280 0x22fcc90b2f1e1c0d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 831)
    (fun v ↦ evenKernel.profStage1 v 831) 831)

/-- At `β = 831π/3612`, the stored values `evNode831` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode831_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 831)
      (fun v ↦ evenKernel.profStage1 v 831) 831 evNode831 = true := by
  decide +kernel

/-- The packed values at the node `832`. -/
def evNode832 : ℕ := precomputed% 2280 0x1f38465177f0f2f2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 832)
    (fun v ↦ evenKernel.profStage1 v 832) 832)

/-- At `β = 832π/3612`, the stored values `evNode832` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode832_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 832)
      (fun v ↦ evenKernel.profStage1 v 832) 832 evNode832 = true := by
  decide +kernel

/-- The packed values at the node `833`. -/
def evNode833 : ℕ := precomputed% 2280 0x58f19ecbb5dd9dc3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 833)
    (fun v ↦ evenKernel.profStage1 v 833) 833)

/-- At `β = 833π/3612`, the stored values `evNode833` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode833_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 833)
      (fun v ↦ evenKernel.profStage1 v 833) 833 evNode833 = true := by
  decide +kernel

/-- The packed values at the node `834`. -/
def evNode834 : ℕ := precomputed% 2280 0x6935c4269535a7ff
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 834)
    (fun v ↦ evenKernel.profStage1 v 834) 834)

/-- At `β = 834π/3612`, the stored values `evNode834` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode834_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 834)
      (fun v ↦ evenKernel.profStage1 v 834) 834 evNode834 = true := by
  decide +kernel

/-- The packed values at the node `835`. -/
def evNode835 : ℕ := precomputed% 2280 0xddb50e862123d8c6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 835)
    (fun v ↦ evenKernel.profStage1 v 835) 835)

/-- At `β = 835π/3612`, the stored values `evNode835` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode835_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 835)
      (fun v ↦ evenKernel.profStage1 v 835) 835 evNode835 = true := by
  decide +kernel

/-- The packed values at the node `836`. -/
def evNode836 : ℕ := precomputed% 2280 0xa9471df079976394
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 836)
    (fun v ↦ evenKernel.profStage1 v 836) 836)

/-- At `β = 836π/3612`, the stored values `evNode836` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode836_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 836)
      (fun v ↦ evenKernel.profStage1 v 836) 836 evNode836 = true := by
  decide +kernel

/-- The packed values at the node `837`. -/
def evNode837 : ℕ := precomputed% 2280 0x4e4e225063a9c172
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 837)
    (fun v ↦ evenKernel.profStage1 v 837) 837)

/-- At `β = 837π/3612`, the stored values `evNode837` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode837_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 837)
      (fun v ↦ evenKernel.profStage1 v 837) 837 evNode837 = true := by
  decide +kernel

/-- The packed values at the node `838`. -/
def evNode838 : ℕ := precomputed% 2280 0x8b30a6a7d290bc2f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 838)
    (fun v ↦ evenKernel.profStage1 v 838) 838)

/-- At `β = 838π/3612`, the stored values `evNode838` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode838_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 838)
      (fun v ↦ evenKernel.profStage1 v 838) 838 evNode838 = true := by
  decide +kernel

/-- The packed values at the node `839`. -/
def evNode839 : ℕ := precomputed% 2280 0xc14abc486c02b198
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 839)
    (fun v ↦ evenKernel.profStage1 v 839) 839)

/-- At `β = 839π/3612`, the stored values `evNode839` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode839_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 839)
      (fun v ↦ evenKernel.profStage1 v 839) 839 evNode839 = true := by
  decide +kernel

/-- The packed values at the node `840`. -/
def evNode840 : ℕ := precomputed% 2280 0x911bd78fb9274214
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 840)
    (fun v ↦ evenKernel.profStage1 v 840) 840)

/-- At `β = 840π/3612`, the stored values `evNode840` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode840_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 840)
      (fun v ↦ evenKernel.profStage1 v 840) 840 evNode840 = true := by
  decide +kernel

/-- The packed values at the node `841`. -/
def evNode841 : ℕ := precomputed% 2280 0x6665443642b3f628
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 841)
    (fun v ↦ evenKernel.profStage1 v 841) 841)

/-- At `β = 841π/3612`, the stored values `evNode841` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode841_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 841)
      (fun v ↦ evenKernel.profStage1 v 841) 841 evNode841 = true := by
  decide +kernel

/-- The packed values at the node `842`. -/
def evNode842 : ℕ := precomputed% 2280 0xdd82893eae3fb1eb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 842)
    (fun v ↦ evenKernel.profStage1 v 842) 842)

/-- At `β = 842π/3612`, the stored values `evNode842` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode842_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 842)
      (fun v ↦ evenKernel.profStage1 v 842) 842 evNode842 = true := by
  decide +kernel

/-- The packed values at the node `843`. -/
def evNode843 : ℕ := precomputed% 2280 0x77331626e36399e1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 843)
    (fun v ↦ evenKernel.profStage1 v 843) 843)

/-- At `β = 843π/3612`, the stored values `evNode843` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode843_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 843)
      (fun v ↦ evenKernel.profStage1 v 843) 843 evNode843 = true := by
  decide +kernel

/-- The packed values at the node `844`. -/
def evNode844 : ℕ := precomputed% 2280 0xf44883fd36398663
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 844)
    (fun v ↦ evenKernel.profStage1 v 844) 844)

/-- At `β = 844π/3612`, the stored values `evNode844` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode844_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 844)
      (fun v ↦ evenKernel.profStage1 v 844) 844 evNode844 = true := by
  decide +kernel

/-- The packed values at the node `845`. -/
def evNode845 : ℕ := precomputed% 2280 0x57c1f4eaef266912
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 845)
    (fun v ↦ evenKernel.profStage1 v 845) 845)

/-- At `β = 845π/3612`, the stored values `evNode845` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode845_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 845)
      (fun v ↦ evenKernel.profStage1 v 845) 845 evNode845 = true := by
  decide +kernel

/-- The packed values at the node `846`. -/
def evNode846 : ℕ := precomputed% 2280 0xfd29a3e99a4a4c14
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 846)
    (fun v ↦ evenKernel.profStage1 v 846) 846)

/-- At `β = 846π/3612`, the stored values `evNode846` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode846_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 846)
      (fun v ↦ evenKernel.profStage1 v 846) 846 evNode846 = true := by
  decide +kernel

/-- The packed values at the node `847`. -/
def evNode847 : ℕ := precomputed% 2280 0x49670083e529b2de
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 847)
    (fun v ↦ evenKernel.profStage1 v 847) 847)

/-- At `β = 847π/3612`, the stored values `evNode847` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode847_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 847)
      (fun v ↦ evenKernel.profStage1 v 847) 847 evNode847 = true := by
  decide +kernel

/-- The packed values at the node `848`. -/
def evNode848 : ℕ := precomputed% 2280 0x75f8a188eb7f3e5d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 848)
    (fun v ↦ evenKernel.profStage1 v 848) 848)

/-- At `β = 848π/3612`, the stored values `evNode848` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode848_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 848)
      (fun v ↦ evenKernel.profStage1 v 848) 848 evNode848 = true := by
  decide +kernel

/-- The packed values at the node `849`. -/
def evNode849 : ℕ := precomputed% 2280 0x7d4d16495ffbb489
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 849)
    (fun v ↦ evenKernel.profStage1 v 849) 849)

/-- At `β = 849π/3612`, the stored values `evNode849` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode849_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 849)
      (fun v ↦ evenKernel.profStage1 v 849) 849 evNode849 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
