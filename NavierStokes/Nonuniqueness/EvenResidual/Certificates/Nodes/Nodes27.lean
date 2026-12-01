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
# The even residual pairings at the nodes 675 to 699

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

/-- The packed values at the node `675`. -/
def evNode675 : ℕ := precomputed% 2280 0x4866e9940e425a71
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 675)
    (fun v ↦ evenKernel.profStage1 v 675) 675)

/-- At `β = 675π/3612`, the stored values `evNode675` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode675_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 675)
      (fun v ↦ evenKernel.profStage1 v 675) 675 evNode675 = true := by
  decide +kernel

/-- The packed values at the node `676`. -/
def evNode676 : ℕ := precomputed% 2280 0xd717eae7ddffb6ce
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 676)
    (fun v ↦ evenKernel.profStage1 v 676) 676)

/-- At `β = 676π/3612`, the stored values `evNode676` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode676_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 676)
      (fun v ↦ evenKernel.profStage1 v 676) 676 evNode676 = true := by
  decide +kernel

/-- The packed values at the node `677`. -/
def evNode677 : ℕ := precomputed% 2280 0x3dd11f505f9912f3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 677)
    (fun v ↦ evenKernel.profStage1 v 677) 677)

/-- At `β = 677π/3612`, the stored values `evNode677` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode677_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 677)
      (fun v ↦ evenKernel.profStage1 v 677) 677 evNode677 = true := by
  decide +kernel

/-- The packed values at the node `678`. -/
def evNode678 : ℕ := precomputed% 2280 0x7d98a730faa24968
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 678)
    (fun v ↦ evenKernel.profStage1 v 678) 678)

/-- At `β = 678π/3612`, the stored values `evNode678` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode678_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 678)
      (fun v ↦ evenKernel.profStage1 v 678) 678 evNode678 = true := by
  decide +kernel

/-- The packed values at the node `679`. -/
def evNode679 : ℕ := precomputed% 2280 0x001ff10899b2ee00
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 679)
    (fun v ↦ evenKernel.profStage1 v 679) 679)

/-- At `β = 679π/3612`, the stored values `evNode679` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode679_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 679)
      (fun v ↦ evenKernel.profStage1 v 679) 679 evNode679 = true := by
  decide +kernel

/-- The packed values at the node `680`. -/
def evNode680 : ℕ := precomputed% 2280 0x4388ca9c4db6c2ad
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 680)
    (fun v ↦ evenKernel.profStage1 v 680) 680)

/-- At `β = 680π/3612`, the stored values `evNode680` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode680_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 680)
      (fun v ↦ evenKernel.profStage1 v 680) 680 evNode680 = true := by
  decide +kernel

/-- The packed values at the node `681`. -/
def evNode681 : ℕ := precomputed% 2280 0x1fe575d13478fbd8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 681)
    (fun v ↦ evenKernel.profStage1 v 681) 681)

/-- At `β = 681π/3612`, the stored values `evNode681` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode681_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 681)
      (fun v ↦ evenKernel.profStage1 v 681) 681 evNode681 = true := by
  decide +kernel

/-- The packed values at the node `682`. -/
def evNode682 : ℕ := precomputed% 2280 0x754c3086ab16a8ac
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 682)
    (fun v ↦ evenKernel.profStage1 v 682) 682)

/-- At `β = 682π/3612`, the stored values `evNode682` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode682_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 682)
      (fun v ↦ evenKernel.profStage1 v 682) 682 evNode682 = true := by
  decide +kernel

/-- The packed values at the node `683`. -/
def evNode683 : ℕ := precomputed% 2280 0x4e45cff0d81176eb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 683)
    (fun v ↦ evenKernel.profStage1 v 683) 683)

/-- At `β = 683π/3612`, the stored values `evNode683` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode683_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 683)
      (fun v ↦ evenKernel.profStage1 v 683) 683 evNode683 = true := by
  decide +kernel

/-- The packed values at the node `684`. -/
def evNode684 : ℕ := precomputed% 2280 0xcc22541b8fc979d6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 684)
    (fun v ↦ evenKernel.profStage1 v 684) 684)

/-- At `β = 684π/3612`, the stored values `evNode684` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode684_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 684)
      (fun v ↦ evenKernel.profStage1 v 684) 684 evNode684 = true := by
  decide +kernel

/-- The packed values at the node `685`. -/
def evNode685 : ℕ := precomputed% 2280 0xd4766ae100848f57
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 685)
    (fun v ↦ evenKernel.profStage1 v 685) 685)

/-- At `β = 685π/3612`, the stored values `evNode685` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode685_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 685)
      (fun v ↦ evenKernel.profStage1 v 685) 685 evNode685 = true := by
  decide +kernel

/-- The packed values at the node `686`. -/
def evNode686 : ℕ := precomputed% 2280 0xe09e0cb976d62240
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 686)
    (fun v ↦ evenKernel.profStage1 v 686) 686)

/-- At `β = 686π/3612`, the stored values `evNode686` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode686_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 686)
      (fun v ↦ evenKernel.profStage1 v 686) 686 evNode686 = true := by
  decide +kernel

/-- The packed values at the node `687`. -/
def evNode687 : ℕ := precomputed% 2280 0x4f62068e58295eb4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 687)
    (fun v ↦ evenKernel.profStage1 v 687) 687)

/-- At `β = 687π/3612`, the stored values `evNode687` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode687_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 687)
      (fun v ↦ evenKernel.profStage1 v 687) 687 evNode687 = true := by
  decide +kernel

/-- The packed values at the node `688`. -/
def evNode688 : ℕ := precomputed% 2280 0x458294d94f00c754
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 688)
    (fun v ↦ evenKernel.profStage1 v 688) 688)

/-- At `β = 688π/3612`, the stored values `evNode688` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode688_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 688)
      (fun v ↦ evenKernel.profStage1 v 688) 688 evNode688 = true := by
  decide +kernel

/-- The packed values at the node `689`. -/
def evNode689 : ℕ := precomputed% 2280 0x1373c80e784cd69f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 689)
    (fun v ↦ evenKernel.profStage1 v 689) 689)

/-- At `β = 689π/3612`, the stored values `evNode689` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode689_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 689)
      (fun v ↦ evenKernel.profStage1 v 689) 689 evNode689 = true := by
  decide +kernel

/-- The packed values at the node `690`. -/
def evNode690 : ℕ := precomputed% 2280 0x8dc6e95ca360288b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 690)
    (fun v ↦ evenKernel.profStage1 v 690) 690)

/-- At `β = 690π/3612`, the stored values `evNode690` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode690_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 690)
      (fun v ↦ evenKernel.profStage1 v 690) 690 evNode690 = true := by
  decide +kernel

/-- The packed values at the node `691`. -/
def evNode691 : ℕ := precomputed% 2280 0x216b93758b1efc46
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 691)
    (fun v ↦ evenKernel.profStage1 v 691) 691)

/-- At `β = 691π/3612`, the stored values `evNode691` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode691_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 691)
      (fun v ↦ evenKernel.profStage1 v 691) 691 evNode691 = true := by
  decide +kernel

/-- The packed values at the node `692`. -/
def evNode692 : ℕ := precomputed% 2280 0x3c50a55a9094997d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 692)
    (fun v ↦ evenKernel.profStage1 v 692) 692)

/-- At `β = 692π/3612`, the stored values `evNode692` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode692_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 692)
      (fun v ↦ evenKernel.profStage1 v 692) 692 evNode692 = true := by
  decide +kernel

/-- The packed values at the node `693`. -/
def evNode693 : ℕ := precomputed% 2280 0x72c01c3c20c302be
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 693)
    (fun v ↦ evenKernel.profStage1 v 693) 693)

/-- At `β = 693π/3612`, the stored values `evNode693` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode693_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 693)
      (fun v ↦ evenKernel.profStage1 v 693) 693 evNode693 = true := by
  decide +kernel

/-- The packed values at the node `694`. -/
def evNode694 : ℕ := precomputed% 2280 0xcef952fa643a085e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 694)
    (fun v ↦ evenKernel.profStage1 v 694) 694)

/-- At `β = 694π/3612`, the stored values `evNode694` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode694_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 694)
      (fun v ↦ evenKernel.profStage1 v 694) 694 evNode694 = true := by
  decide +kernel

/-- The packed values at the node `695`. -/
def evNode695 : ℕ := precomputed% 2280 0x7aa4dc75a98dca25
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 695)
    (fun v ↦ evenKernel.profStage1 v 695) 695)

/-- At `β = 695π/3612`, the stored values `evNode695` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode695_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 695)
      (fun v ↦ evenKernel.profStage1 v 695) 695 evNode695 = true := by
  decide +kernel

/-- The packed values at the node `696`. -/
def evNode696 : ℕ := precomputed% 2280 0x91d1dffaa9cf6d07
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 696)
    (fun v ↦ evenKernel.profStage1 v 696) 696)

/-- At `β = 696π/3612`, the stored values `evNode696` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode696_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 696)
      (fun v ↦ evenKernel.profStage1 v 696) 696 evNode696 = true := by
  decide +kernel

/-- The packed values at the node `697`. -/
def evNode697 : ℕ := precomputed% 2280 0xa2d04bb25ba83a82
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 697)
    (fun v ↦ evenKernel.profStage1 v 697) 697)

/-- At `β = 697π/3612`, the stored values `evNode697` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode697_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 697)
      (fun v ↦ evenKernel.profStage1 v 697) 697 evNode697 = true := by
  decide +kernel

/-- The packed values at the node `698`. -/
def evNode698 : ℕ := precomputed% 2280 0xacfccb41b41ecded
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 698)
    (fun v ↦ evenKernel.profStage1 v 698) 698)

/-- At `β = 698π/3612`, the stored values `evNode698` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode698_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 698)
      (fun v ↦ evenKernel.profStage1 v 698) 698 evNode698 = true := by
  decide +kernel

/-- The packed values at the node `699`. -/
def evNode699 : ℕ := precomputed% 2280 0x0907b55db64ce2c7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 699)
    (fun v ↦ evenKernel.profStage1 v 699) 699)

/-- At `β = 699π/3612`, the stored values `evNode699` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode699_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 699)
      (fun v ↦ evenKernel.profStage1 v 699) 699 evNode699 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
