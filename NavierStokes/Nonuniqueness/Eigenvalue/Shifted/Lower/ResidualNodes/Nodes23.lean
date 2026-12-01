/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the lower family at the nodes 690 to 719

For every node `j` of this range, `nodeLit690` to `nodeLit719` store the packed pairings of the 25
shifted fields of the lower endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `690`. -/
def nodeLit690 : ℕ := precomputed% 26775 0xe58175f1a5ecbb94
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 690)
    (fun v ↦ residualKernel.profStage1 v 690) 690)

/-- The check of the node `690`. -/
theorem nodeLit690_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 690)
      (fun v ↦ residualKernel.profStage1 v 690) 690 nodeLit690 = true := by
  decide +kernel

/-- The packed pairings at the node `691`. -/
def nodeLit691 : ℕ := precomputed% 26775 0xb734f4680cd578bd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 691)
    (fun v ↦ residualKernel.profStage1 v 691) 691)

/-- The check of the node `691`. -/
theorem nodeLit691_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 691)
      (fun v ↦ residualKernel.profStage1 v 691) 691 nodeLit691 = true := by
  decide +kernel

/-- The packed pairings at the node `692`. -/
def nodeLit692 : ℕ := precomputed% 26775 0xbd937bb2a5266efb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 692)
    (fun v ↦ residualKernel.profStage1 v 692) 692)

/-- The check of the node `692`. -/
theorem nodeLit692_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 692)
      (fun v ↦ residualKernel.profStage1 v 692) 692 nodeLit692 = true := by
  decide +kernel

/-- The packed pairings at the node `693`. -/
def nodeLit693 : ℕ := precomputed% 26775 0x9d34f66bad229e13
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 693)
    (fun v ↦ residualKernel.profStage1 v 693) 693)

/-- The check of the node `693`. -/
theorem nodeLit693_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 693)
      (fun v ↦ residualKernel.profStage1 v 693) 693 nodeLit693 = true := by
  decide +kernel

/-- The packed pairings at the node `694`. -/
def nodeLit694 : ℕ := precomputed% 26775 0x11a42b12916d1ede
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 694)
    (fun v ↦ residualKernel.profStage1 v 694) 694)

/-- The check of the node `694`. -/
theorem nodeLit694_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 694)
      (fun v ↦ residualKernel.profStage1 v 694) 694 nodeLit694 = true := by
  decide +kernel

/-- The packed pairings at the node `695`. -/
def nodeLit695 : ℕ := precomputed% 26775 0x0d61c4400ba7a731
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 695)
    (fun v ↦ residualKernel.profStage1 v 695) 695)

/-- The check of the node `695`. -/
theorem nodeLit695_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 695)
      (fun v ↦ residualKernel.profStage1 v 695) 695 nodeLit695 = true := by
  decide +kernel

/-- The packed pairings at the node `696`. -/
def nodeLit696 : ℕ := precomputed% 26775 0x361b9e718bebaa0d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 696)
    (fun v ↦ residualKernel.profStage1 v 696) 696)

/-- The check of the node `696`. -/
theorem nodeLit696_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 696)
      (fun v ↦ residualKernel.profStage1 v 696) 696 nodeLit696 = true := by
  decide +kernel

/-- The packed pairings at the node `697`. -/
def nodeLit697 : ℕ := precomputed% 26775 0xb80fb72c74428228
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 697)
    (fun v ↦ residualKernel.profStage1 v 697) 697)

/-- The check of the node `697`. -/
theorem nodeLit697_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 697)
      (fun v ↦ residualKernel.profStage1 v 697) 697 nodeLit697 = true := by
  decide +kernel

/-- The packed pairings at the node `698`. -/
def nodeLit698 : ℕ := precomputed% 26775 0x58ebe3c6d8930242
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 698)
    (fun v ↦ residualKernel.profStage1 v 698) 698)

/-- The check of the node `698`. -/
theorem nodeLit698_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 698)
      (fun v ↦ residualKernel.profStage1 v 698) 698 nodeLit698 = true := by
  decide +kernel

/-- The packed pairings at the node `699`. -/
def nodeLit699 : ℕ := precomputed% 26775 0x6f07f2e4dbb75609
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 699)
    (fun v ↦ residualKernel.profStage1 v 699) 699)

/-- The check of the node `699`. -/
theorem nodeLit699_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 699)
      (fun v ↦ residualKernel.profStage1 v 699) 699 nodeLit699 = true := by
  decide +kernel

/-- The packed pairings at the node `700`. -/
def nodeLit700 : ℕ := precomputed% 26775 0xf95a4e24e668cb25
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 700)
    (fun v ↦ residualKernel.profStage1 v 700) 700)

/-- The check of the node `700`. -/
theorem nodeLit700_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 700)
      (fun v ↦ residualKernel.profStage1 v 700) 700 nodeLit700 = true := by
  decide +kernel

/-- The packed pairings at the node `701`. -/
def nodeLit701 : ℕ := precomputed% 26775 0xcb1befa4e79d899e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 701)
    (fun v ↦ residualKernel.profStage1 v 701) 701)

/-- The check of the node `701`. -/
theorem nodeLit701_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 701)
      (fun v ↦ residualKernel.profStage1 v 701) 701 nodeLit701 = true := by
  decide +kernel

/-- The packed pairings at the node `702`. -/
def nodeLit702 : ℕ := precomputed% 26775 0x2d8c4aadb993384e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 702)
    (fun v ↦ residualKernel.profStage1 v 702) 702)

/-- The check of the node `702`. -/
theorem nodeLit702_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 702)
      (fun v ↦ residualKernel.profStage1 v 702) 702 nodeLit702 = true := by
  decide +kernel

/-- The packed pairings at the node `703`. -/
def nodeLit703 : ℕ := precomputed% 26775 0x63bd5be766be93f0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 703)
    (fun v ↦ residualKernel.profStage1 v 703) 703)

/-- The check of the node `703`. -/
theorem nodeLit703_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 703)
      (fun v ↦ residualKernel.profStage1 v 703) 703 nodeLit703 = true := by
  decide +kernel

/-- The packed pairings at the node `704`. -/
def nodeLit704 : ℕ := precomputed% 26775 0x9ff0ab91637a6015
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 704)
    (fun v ↦ residualKernel.profStage1 v 704) 704)

/-- The check of the node `704`. -/
theorem nodeLit704_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 704)
      (fun v ↦ residualKernel.profStage1 v 704) 704 nodeLit704 = true := by
  decide +kernel

/-- The packed pairings at the node `705`. -/
def nodeLit705 : ℕ := precomputed% 26775 0x3f41e533ce6958b2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 705)
    (fun v ↦ residualKernel.profStage1 v 705) 705)

/-- The check of the node `705`. -/
theorem nodeLit705_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 705)
      (fun v ↦ residualKernel.profStage1 v 705) 705 nodeLit705 = true := by
  decide +kernel

/-- The packed pairings at the node `706`. -/
def nodeLit706 : ℕ := precomputed% 26775 0x251dd28da404c277
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 706)
    (fun v ↦ residualKernel.profStage1 v 706) 706)

/-- The check of the node `706`. -/
theorem nodeLit706_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 706)
      (fun v ↦ residualKernel.profStage1 v 706) 706 nodeLit706 = true := by
  decide +kernel

/-- The packed pairings at the node `707`. -/
def nodeLit707 : ℕ := precomputed% 26775 0xcd79622efc58a4e8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 707)
    (fun v ↦ residualKernel.profStage1 v 707) 707)

/-- The check of the node `707`. -/
theorem nodeLit707_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 707)
      (fun v ↦ residualKernel.profStage1 v 707) 707 nodeLit707 = true := by
  decide +kernel

/-- The packed pairings at the node `708`. -/
def nodeLit708 : ℕ := precomputed% 26775 0xb2b50d8ad96d5d69
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 708)
    (fun v ↦ residualKernel.profStage1 v 708) 708)

/-- The check of the node `708`. -/
theorem nodeLit708_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 708)
      (fun v ↦ residualKernel.profStage1 v 708) 708 nodeLit708 = true := by
  decide +kernel

/-- The packed pairings at the node `709`. -/
def nodeLit709 : ℕ := precomputed% 26775 0xb5ce5e4fc46eded2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 709)
    (fun v ↦ residualKernel.profStage1 v 709) 709)

/-- The check of the node `709`. -/
theorem nodeLit709_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 709)
      (fun v ↦ residualKernel.profStage1 v 709) 709 nodeLit709 = true := by
  decide +kernel

/-- The packed pairings at the node `710`. -/
def nodeLit710 : ℕ := precomputed% 26775 0x5804f4d11fa58297
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 710)
    (fun v ↦ residualKernel.profStage1 v 710) 710)

/-- The check of the node `710`. -/
theorem nodeLit710_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 710)
      (fun v ↦ residualKernel.profStage1 v 710) 710 nodeLit710 = true := by
  decide +kernel

/-- The packed pairings at the node `711`. -/
def nodeLit711 : ℕ := precomputed% 26775 0xbd639b2db4765881
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 711)
    (fun v ↦ residualKernel.profStage1 v 711) 711)

/-- The check of the node `711`. -/
theorem nodeLit711_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 711)
      (fun v ↦ residualKernel.profStage1 v 711) 711 nodeLit711 = true := by
  decide +kernel

/-- The packed pairings at the node `712`. -/
def nodeLit712 : ℕ := precomputed% 26775 0x92924f2b253a62cd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 712)
    (fun v ↦ residualKernel.profStage1 v 712) 712)

/-- The check of the node `712`. -/
theorem nodeLit712_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 712)
      (fun v ↦ residualKernel.profStage1 v 712) 712 nodeLit712 = true := by
  decide +kernel

/-- The packed pairings at the node `713`. -/
def nodeLit713 : ℕ := precomputed% 26775 0x9a995579693167d4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 713)
    (fun v ↦ residualKernel.profStage1 v 713) 713)

/-- The check of the node `713`. -/
theorem nodeLit713_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 713)
      (fun v ↦ residualKernel.profStage1 v 713) 713 nodeLit713 = true := by
  decide +kernel

/-- The packed pairings at the node `714`. -/
def nodeLit714 : ℕ := precomputed% 26775 0x8066d664a0cb12bb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 714)
    (fun v ↦ residualKernel.profStage1 v 714) 714)

/-- The check of the node `714`. -/
theorem nodeLit714_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 714)
      (fun v ↦ residualKernel.profStage1 v 714) 714 nodeLit714 = true := by
  decide +kernel

/-- The packed pairings at the node `715`. -/
def nodeLit715 : ℕ := precomputed% 26775 0xbe59c40a375d419a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 715)
    (fun v ↦ residualKernel.profStage1 v 715) 715)

/-- The check of the node `715`. -/
theorem nodeLit715_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 715)
      (fun v ↦ residualKernel.profStage1 v 715) 715 nodeLit715 = true := by
  decide +kernel

/-- The packed pairings at the node `716`. -/
def nodeLit716 : ℕ := precomputed% 26775 0x8604d93187833374
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 716)
    (fun v ↦ residualKernel.profStage1 v 716) 716)

/-- The check of the node `716`. -/
theorem nodeLit716_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 716)
      (fun v ↦ residualKernel.profStage1 v 716) 716 nodeLit716 = true := by
  decide +kernel

/-- The packed pairings at the node `717`. -/
def nodeLit717 : ℕ := precomputed% 26775 0x8971f7d64c5296e9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 717)
    (fun v ↦ residualKernel.profStage1 v 717) 717)

/-- The check of the node `717`. -/
theorem nodeLit717_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 717)
      (fun v ↦ residualKernel.profStage1 v 717) 717 nodeLit717 = true := by
  decide +kernel

/-- The packed pairings at the node `718`. -/
def nodeLit718 : ℕ := precomputed% 26775 0x02a9ef53da0f1af8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 718)
    (fun v ↦ residualKernel.profStage1 v 718) 718)

/-- The check of the node `718`. -/
theorem nodeLit718_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 718)
      (fun v ↦ residualKernel.profStage1 v 718) 718 nodeLit718 = true := by
  decide +kernel

/-- The packed pairings at the node `719`. -/
def nodeLit719 : ℕ := precomputed% 26775 0x1380959324bad075
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 719)
    (fun v ↦ residualKernel.profStage1 v 719) 719)

/-- The check of the node `719`. -/
theorem nodeLit719_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 719)
      (fun v ↦ residualKernel.profStage1 v 719) 719 nodeLit719 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
