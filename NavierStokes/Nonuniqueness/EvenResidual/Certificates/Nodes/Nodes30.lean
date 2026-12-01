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
# The even residual pairings at the nodes 750 to 774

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

/-- The packed values at the node `750`. -/
def evNode750 : ℕ := precomputed% 2280 0x6d72ed3ea494d66c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 750)
    (fun v ↦ evenKernel.profStage1 v 750) 750)

/-- At `β = 750π/3612`, the stored values `evNode750` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode750_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 750)
      (fun v ↦ evenKernel.profStage1 v 750) 750 evNode750 = true := by
  decide +kernel

/-- The packed values at the node `751`. -/
def evNode751 : ℕ := precomputed% 2280 0xea20ce75053dd920
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 751)
    (fun v ↦ evenKernel.profStage1 v 751) 751)

/-- At `β = 751π/3612`, the stored values `evNode751` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode751_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 751)
      (fun v ↦ evenKernel.profStage1 v 751) 751 evNode751 = true := by
  decide +kernel

/-- The packed values at the node `752`. -/
def evNode752 : ℕ := precomputed% 2280 0xadcd8977cea0beb2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 752)
    (fun v ↦ evenKernel.profStage1 v 752) 752)

/-- At `β = 752π/3612`, the stored values `evNode752` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode752_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 752)
      (fun v ↦ evenKernel.profStage1 v 752) 752 evNode752 = true := by
  decide +kernel

/-- The packed values at the node `753`. -/
def evNode753 : ℕ := precomputed% 2280 0xae142a6eba97b2f6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 753)
    (fun v ↦ evenKernel.profStage1 v 753) 753)

/-- At `β = 753π/3612`, the stored values `evNode753` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode753_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 753)
      (fun v ↦ evenKernel.profStage1 v 753) 753 evNode753 = true := by
  decide +kernel

/-- The packed values at the node `754`. -/
def evNode754 : ℕ := precomputed% 2280 0x97e2c37d99bf3cef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 754)
    (fun v ↦ evenKernel.profStage1 v 754) 754)

/-- At `β = 754π/3612`, the stored values `evNode754` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode754_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 754)
      (fun v ↦ evenKernel.profStage1 v 754) 754 evNode754 = true := by
  decide +kernel

/-- The packed values at the node `755`. -/
def evNode755 : ℕ := precomputed% 2280 0x61a49dd84341adac
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 755)
    (fun v ↦ evenKernel.profStage1 v 755) 755)

/-- At `β = 755π/3612`, the stored values `evNode755` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode755_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 755)
      (fun v ↦ evenKernel.profStage1 v 755) 755 evNode755 = true := by
  decide +kernel

/-- The packed values at the node `756`. -/
def evNode756 : ℕ := precomputed% 2280 0x68d9daaa9f7d9e09
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 756)
    (fun v ↦ evenKernel.profStage1 v 756) 756)

/-- At `β = 756π/3612`, the stored values `evNode756` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode756_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 756)
      (fun v ↦ evenKernel.profStage1 v 756) 756 evNode756 = true := by
  decide +kernel

/-- The packed values at the node `757`. -/
def evNode757 : ℕ := precomputed% 2280 0x265154cd8a4cfcb5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 757)
    (fun v ↦ evenKernel.profStage1 v 757) 757)

/-- At `β = 757π/3612`, the stored values `evNode757` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode757_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 757)
      (fun v ↦ evenKernel.profStage1 v 757) 757 evNode757 = true := by
  decide +kernel

/-- The packed values at the node `758`. -/
def evNode758 : ℕ := precomputed% 2280 0xd864833d6aac7c15
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 758)
    (fun v ↦ evenKernel.profStage1 v 758) 758)

/-- At `β = 758π/3612`, the stored values `evNode758` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode758_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 758)
      (fun v ↦ evenKernel.profStage1 v 758) 758 evNode758 = true := by
  decide +kernel

/-- The packed values at the node `759`. -/
def evNode759 : ℕ := precomputed% 2280 0x173e9042119d15c0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 759)
    (fun v ↦ evenKernel.profStage1 v 759) 759)

/-- At `β = 759π/3612`, the stored values `evNode759` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode759_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 759)
      (fun v ↦ evenKernel.profStage1 v 759) 759 evNode759 = true := by
  decide +kernel

/-- The packed values at the node `760`. -/
def evNode760 : ℕ := precomputed% 2280 0x3dc1ee0b27e436bd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 760)
    (fun v ↦ evenKernel.profStage1 v 760) 760)

/-- At `β = 760π/3612`, the stored values `evNode760` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode760_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 760)
      (fun v ↦ evenKernel.profStage1 v 760) 760 evNode760 = true := by
  decide +kernel

/-- The packed values at the node `761`. -/
def evNode761 : ℕ := precomputed% 2280 0x3ffeb6f5b454ea97
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 761)
    (fun v ↦ evenKernel.profStage1 v 761) 761)

/-- At `β = 761π/3612`, the stored values `evNode761` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode761_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 761)
      (fun v ↦ evenKernel.profStage1 v 761) 761 evNode761 = true := by
  decide +kernel

/-- The packed values at the node `762`. -/
def evNode762 : ℕ := precomputed% 2280 0x5a70a545ddfdf2bf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 762)
    (fun v ↦ evenKernel.profStage1 v 762) 762)

/-- At `β = 762π/3612`, the stored values `evNode762` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode762_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 762)
      (fun v ↦ evenKernel.profStage1 v 762) 762 evNode762 = true := by
  decide +kernel

/-- The packed values at the node `763`. -/
def evNode763 : ℕ := precomputed% 2280 0xfa5fdba2400bf1a6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 763)
    (fun v ↦ evenKernel.profStage1 v 763) 763)

/-- At `β = 763π/3612`, the stored values `evNode763` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode763_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 763)
      (fun v ↦ evenKernel.profStage1 v 763) 763 evNode763 = true := by
  decide +kernel

/-- The packed values at the node `764`. -/
def evNode764 : ℕ := precomputed% 2280 0x27fb63eafec0c4f0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 764)
    (fun v ↦ evenKernel.profStage1 v 764) 764)

/-- At `β = 764π/3612`, the stored values `evNode764` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode764_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 764)
      (fun v ↦ evenKernel.profStage1 v 764) 764 evNode764 = true := by
  decide +kernel

/-- The packed values at the node `765`. -/
def evNode765 : ℕ := precomputed% 2280 0xed1499546ce1f339
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 765)
    (fun v ↦ evenKernel.profStage1 v 765) 765)

/-- At `β = 765π/3612`, the stored values `evNode765` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode765_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 765)
      (fun v ↦ evenKernel.profStage1 v 765) 765 evNode765 = true := by
  decide +kernel

/-- The packed values at the node `766`. -/
def evNode766 : ℕ := precomputed% 2280 0x9b1a4127cb8d1dbe
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 766)
    (fun v ↦ evenKernel.profStage1 v 766) 766)

/-- At `β = 766π/3612`, the stored values `evNode766` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode766_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 766)
      (fun v ↦ evenKernel.profStage1 v 766) 766 evNode766 = true := by
  decide +kernel

/-- The packed values at the node `767`. -/
def evNode767 : ℕ := precomputed% 2280 0x3cbce631eeb9b62a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 767)
    (fun v ↦ evenKernel.profStage1 v 767) 767)

/-- At `β = 767π/3612`, the stored values `evNode767` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode767_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 767)
      (fun v ↦ evenKernel.profStage1 v 767) 767 evNode767 = true := by
  decide +kernel

/-- The packed values at the node `768`. -/
def evNode768 : ℕ := precomputed% 2280 0x5db98fb28a45ec24
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 768)
    (fun v ↦ evenKernel.profStage1 v 768) 768)

/-- At `β = 768π/3612`, the stored values `evNode768` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode768_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 768)
      (fun v ↦ evenKernel.profStage1 v 768) 768 evNode768 = true := by
  decide +kernel

/-- The packed values at the node `769`. -/
def evNode769 : ℕ := precomputed% 2280 0xa67896c5017c1e7e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 769)
    (fun v ↦ evenKernel.profStage1 v 769) 769)

/-- At `β = 769π/3612`, the stored values `evNode769` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode769_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 769)
      (fun v ↦ evenKernel.profStage1 v 769) 769 evNode769 = true := by
  decide +kernel

/-- The packed values at the node `770`. -/
def evNode770 : ℕ := precomputed% 2280 0x0575b88124c53483
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 770)
    (fun v ↦ evenKernel.profStage1 v 770) 770)

/-- At `β = 770π/3612`, the stored values `evNode770` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode770_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 770)
      (fun v ↦ evenKernel.profStage1 v 770) 770 evNode770 = true := by
  decide +kernel

/-- The packed values at the node `771`. -/
def evNode771 : ℕ := precomputed% 2280 0x6b462fa78eb782b2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 771)
    (fun v ↦ evenKernel.profStage1 v 771) 771)

/-- At `β = 771π/3612`, the stored values `evNode771` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode771_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 771)
      (fun v ↦ evenKernel.profStage1 v 771) 771 evNode771 = true := by
  decide +kernel

/-- The packed values at the node `772`. -/
def evNode772 : ℕ := precomputed% 2280 0x201a0d78f0787019
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 772)
    (fun v ↦ evenKernel.profStage1 v 772) 772)

/-- At `β = 772π/3612`, the stored values `evNode772` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode772_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 772)
      (fun v ↦ evenKernel.profStage1 v 772) 772 evNode772 = true := by
  decide +kernel

/-- The packed values at the node `773`. -/
def evNode773 : ℕ := precomputed% 2280 0x760af8eeb70f05de
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 773)
    (fun v ↦ evenKernel.profStage1 v 773) 773)

/-- At `β = 773π/3612`, the stored values `evNode773` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode773_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 773)
      (fun v ↦ evenKernel.profStage1 v 773) 773 evNode773 = true := by
  decide +kernel

/-- The packed values at the node `774`. -/
def evNode774 : ℕ := precomputed% 2280 0x11135ec6d7777272
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 774)
    (fun v ↦ evenKernel.profStage1 v 774) 774)

/-- At `β = 774π/3612`, the stored values `evNode774` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode774_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 774)
      (fun v ↦ evenKernel.profStage1 v 774) 774 evNode774 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
