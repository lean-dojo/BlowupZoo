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
# The even residual pairings at the nodes 875 to 899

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

/-- The packed values at the node `875`. -/
def evNode875 : ℕ := precomputed% 2280 0xc95489ca211f0a19
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 875)
    (fun v ↦ evenKernel.profStage1 v 875) 875)

/-- At `β = 875π/3612`, the stored values `evNode875` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode875_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 875)
      (fun v ↦ evenKernel.profStage1 v 875) 875 evNode875 = true := by
  decide +kernel

/-- The packed values at the node `876`. -/
def evNode876 : ℕ := precomputed% 2280 0x71511bf9a575787d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 876)
    (fun v ↦ evenKernel.profStage1 v 876) 876)

/-- At `β = 876π/3612`, the stored values `evNode876` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode876_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 876)
      (fun v ↦ evenKernel.profStage1 v 876) 876 evNode876 = true := by
  decide +kernel

/-- The packed values at the node `877`. -/
def evNode877 : ℕ := precomputed% 2280 0x7ebcbb2a572495cf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 877)
    (fun v ↦ evenKernel.profStage1 v 877) 877)

/-- At `β = 877π/3612`, the stored values `evNode877` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode877_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 877)
      (fun v ↦ evenKernel.profStage1 v 877) 877 evNode877 = true := by
  decide +kernel

/-- The packed values at the node `878`. -/
def evNode878 : ℕ := precomputed% 2280 0xdb7e52e2ae3d6c6c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 878)
    (fun v ↦ evenKernel.profStage1 v 878) 878)

/-- At `β = 878π/3612`, the stored values `evNode878` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode878_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 878)
      (fun v ↦ evenKernel.profStage1 v 878) 878 evNode878 = true := by
  decide +kernel

/-- The packed values at the node `879`. -/
def evNode879 : ℕ := precomputed% 2280 0x6a49bf357a0d6913
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 879)
    (fun v ↦ evenKernel.profStage1 v 879) 879)

/-- At `β = 879π/3612`, the stored values `evNode879` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode879_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 879)
      (fun v ↦ evenKernel.profStage1 v 879) 879 evNode879 = true := by
  decide +kernel

/-- The packed values at the node `880`. -/
def evNode880 : ℕ := precomputed% 2280 0xe31a8814575253a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 880)
    (fun v ↦ evenKernel.profStage1 v 880) 880)

/-- At `β = 880π/3612`, the stored values `evNode880` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode880_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 880)
      (fun v ↦ evenKernel.profStage1 v 880) 880 evNode880 = true := by
  decide +kernel

/-- The packed values at the node `881`. -/
def evNode881 : ℕ := precomputed% 2280 0xad768261a690a364
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 881)
    (fun v ↦ evenKernel.profStage1 v 881) 881)

/-- At `β = 881π/3612`, the stored values `evNode881` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode881_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 881)
      (fun v ↦ evenKernel.profStage1 v 881) 881 evNode881 = true := by
  decide +kernel

/-- The packed values at the node `882`. -/
def evNode882 : ℕ := precomputed% 2280 0xafc939c4a92cc775
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 882)
    (fun v ↦ evenKernel.profStage1 v 882) 882)

/-- At `β = 882π/3612`, the stored values `evNode882` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode882_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 882)
      (fun v ↦ evenKernel.profStage1 v 882) 882 evNode882 = true := by
  decide +kernel

/-- The packed values at the node `883`. -/
def evNode883 : ℕ := precomputed% 2280 0xb597a22abb82452a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 883)
    (fun v ↦ evenKernel.profStage1 v 883) 883)

/-- At `β = 883π/3612`, the stored values `evNode883` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode883_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 883)
      (fun v ↦ evenKernel.profStage1 v 883) 883 evNode883 = true := by
  decide +kernel

/-- The packed values at the node `884`. -/
def evNode884 : ℕ := precomputed% 2280 0x1cb058df03ecb4da
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 884)
    (fun v ↦ evenKernel.profStage1 v 884) 884)

/-- At `β = 884π/3612`, the stored values `evNode884` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode884_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 884)
      (fun v ↦ evenKernel.profStage1 v 884) 884 evNode884 = true := by
  decide +kernel

/-- The packed values at the node `885`. -/
def evNode885 : ℕ := precomputed% 2280 0x69a031d965b228db
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 885)
    (fun v ↦ evenKernel.profStage1 v 885) 885)

/-- At `β = 885π/3612`, the stored values `evNode885` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode885_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 885)
      (fun v ↦ evenKernel.profStage1 v 885) 885 evNode885 = true := by
  decide +kernel

/-- The packed values at the node `886`. -/
def evNode886 : ℕ := precomputed% 2280 0xecda3fd5bdb1d4b4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 886)
    (fun v ↦ evenKernel.profStage1 v 886) 886)

/-- At `β = 886π/3612`, the stored values `evNode886` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode886_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 886)
      (fun v ↦ evenKernel.profStage1 v 886) 886 evNode886 = true := by
  decide +kernel

/-- The packed values at the node `887`. -/
def evNode887 : ℕ := precomputed% 2280 0x788a5fb4821f1cfe
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 887)
    (fun v ↦ evenKernel.profStage1 v 887) 887)

/-- At `β = 887π/3612`, the stored values `evNode887` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode887_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 887)
      (fun v ↦ evenKernel.profStage1 v 887) 887 evNode887 = true := by
  decide +kernel

/-- The packed values at the node `888`. -/
def evNode888 : ℕ := precomputed% 2280 0xca86c5029e27daaa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 888)
    (fun v ↦ evenKernel.profStage1 v 888) 888)

/-- At `β = 888π/3612`, the stored values `evNode888` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode888_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 888)
      (fun v ↦ evenKernel.profStage1 v 888) 888 evNode888 = true := by
  decide +kernel

/-- The packed values at the node `889`. -/
def evNode889 : ℕ := precomputed% 2280 0x1e3b9f7f80721f78
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 889)
    (fun v ↦ evenKernel.profStage1 v 889) 889)

/-- At `β = 889π/3612`, the stored values `evNode889` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode889_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 889)
      (fun v ↦ evenKernel.profStage1 v 889) 889 evNode889 = true := by
  decide +kernel

/-- The packed values at the node `890`. -/
def evNode890 : ℕ := precomputed% 2280 0x8bfd6d320adb1c5c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 890)
    (fun v ↦ evenKernel.profStage1 v 890) 890)

/-- At `β = 890π/3612`, the stored values `evNode890` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode890_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 890)
      (fun v ↦ evenKernel.profStage1 v 890) 890 evNode890 = true := by
  decide +kernel

/-- The packed values at the node `891`. -/
def evNode891 : ℕ := precomputed% 2280 0x2ed65365b37cb087
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 891)
    (fun v ↦ evenKernel.profStage1 v 891) 891)

/-- At `β = 891π/3612`, the stored values `evNode891` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode891_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 891)
      (fun v ↦ evenKernel.profStage1 v 891) 891 evNode891 = true := by
  decide +kernel

/-- The packed values at the node `892`. -/
def evNode892 : ℕ := precomputed% 2280 0x504a1fbdad48fbc4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 892)
    (fun v ↦ evenKernel.profStage1 v 892) 892)

/-- At `β = 892π/3612`, the stored values `evNode892` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode892_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 892)
      (fun v ↦ evenKernel.profStage1 v 892) 892 evNode892 = true := by
  decide +kernel

/-- The packed values at the node `893`. -/
def evNode893 : ℕ := precomputed% 2280 0xeefe3900ebe20703
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 893)
    (fun v ↦ evenKernel.profStage1 v 893) 893)

/-- At `β = 893π/3612`, the stored values `evNode893` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode893_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 893)
      (fun v ↦ evenKernel.profStage1 v 893) 893 evNode893 = true := by
  decide +kernel

/-- The packed values at the node `894`. -/
def evNode894 : ℕ := precomputed% 2280 0x5689721f6dfc22e2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 894)
    (fun v ↦ evenKernel.profStage1 v 894) 894)

/-- At `β = 894π/3612`, the stored values `evNode894` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode894_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 894)
      (fun v ↦ evenKernel.profStage1 v 894) 894 evNode894 = true := by
  decide +kernel

/-- The packed values at the node `895`. -/
def evNode895 : ℕ := precomputed% 2280 0x97f0d9d625e8fc5a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 895)
    (fun v ↦ evenKernel.profStage1 v 895) 895)

/-- At `β = 895π/3612`, the stored values `evNode895` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode895_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 895)
      (fun v ↦ evenKernel.profStage1 v 895) 895 evNode895 = true := by
  decide +kernel

/-- The packed values at the node `896`. -/
def evNode896 : ℕ := precomputed% 2280 0xab84800c11cd3e6c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 896)
    (fun v ↦ evenKernel.profStage1 v 896) 896)

/-- At `β = 896π/3612`, the stored values `evNode896` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode896_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 896)
      (fun v ↦ evenKernel.profStage1 v 896) 896 evNode896 = true := by
  decide +kernel

/-- The packed values at the node `897`. -/
def evNode897 : ℕ := precomputed% 2280 0x2a4cea5ef1a26326
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 897)
    (fun v ↦ evenKernel.profStage1 v 897) 897)

/-- At `β = 897π/3612`, the stored values `evNode897` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode897_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 897)
      (fun v ↦ evenKernel.profStage1 v 897) 897 evNode897 = true := by
  decide +kernel

/-- The packed values at the node `898`. -/
def evNode898 : ℕ := precomputed% 2280 0x59f669b6477245de
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 898)
    (fun v ↦ evenKernel.profStage1 v 898) 898)

/-- At `β = 898π/3612`, the stored values `evNode898` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode898_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 898)
      (fun v ↦ evenKernel.profStage1 v 898) 898 evNode898 = true := by
  decide +kernel

/-- The packed values at the node `899`. -/
def evNode899 : ℕ := precomputed% 2280 0x087d8fe3a3e7325b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 899)
    (fun v ↦ evenKernel.profStage1 v 899) 899)

/-- At `β = 899π/3612`, the stored values `evNode899` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode899_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 899)
      (fun v ↦ evenKernel.profStage1 v 899) 899 evNode899 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
