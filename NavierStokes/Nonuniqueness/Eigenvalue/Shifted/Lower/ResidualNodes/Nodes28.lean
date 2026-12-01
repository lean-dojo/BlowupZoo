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
# The residual pairings of the lower family at the nodes 840 to 869

For every node `j` of this range, `nodeLit840` to `nodeLit869` store the packed pairings of the 25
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

/-- The packed pairings at the node `840`. -/
def nodeLit840 : ℕ := precomputed% 26775 0x202d4c918a319667
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 840)
    (fun v ↦ residualKernel.profStage1 v 840) 840)

/-- The check of the node `840`. -/
theorem nodeLit840_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 840)
      (fun v ↦ residualKernel.profStage1 v 840) 840 nodeLit840 = true := by
  decide +kernel

/-- The packed pairings at the node `841`. -/
def nodeLit841 : ℕ := precomputed% 26775 0x445a3bf2cfe0fb3d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 841)
    (fun v ↦ residualKernel.profStage1 v 841) 841)

/-- The check of the node `841`. -/
theorem nodeLit841_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 841)
      (fun v ↦ residualKernel.profStage1 v 841) 841 nodeLit841 = true := by
  decide +kernel

/-- The packed pairings at the node `842`. -/
def nodeLit842 : ℕ := precomputed% 26775 0x7b039d5fc2d0f6e6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 842)
    (fun v ↦ residualKernel.profStage1 v 842) 842)

/-- The check of the node `842`. -/
theorem nodeLit842_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 842)
      (fun v ↦ residualKernel.profStage1 v 842) 842 nodeLit842 = true := by
  decide +kernel

/-- The packed pairings at the node `843`. -/
def nodeLit843 : ℕ := precomputed% 26775 0xeac4dcca0a7b7681
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 843)
    (fun v ↦ residualKernel.profStage1 v 843) 843)

/-- The check of the node `843`. -/
theorem nodeLit843_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 843)
      (fun v ↦ residualKernel.profStage1 v 843) 843 nodeLit843 = true := by
  decide +kernel

/-- The packed pairings at the node `844`. -/
def nodeLit844 : ℕ := precomputed% 26775 0x83f9089b97df01b5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 844)
    (fun v ↦ residualKernel.profStage1 v 844) 844)

/-- The check of the node `844`. -/
theorem nodeLit844_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 844)
      (fun v ↦ residualKernel.profStage1 v 844) 844 nodeLit844 = true := by
  decide +kernel

/-- The packed pairings at the node `845`. -/
def nodeLit845 : ℕ := precomputed% 26775 0x1d68808d3955fd3f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 845)
    (fun v ↦ residualKernel.profStage1 v 845) 845)

/-- The check of the node `845`. -/
theorem nodeLit845_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 845)
      (fun v ↦ residualKernel.profStage1 v 845) 845 nodeLit845 = true := by
  decide +kernel

/-- The packed pairings at the node `846`. -/
def nodeLit846 : ℕ := precomputed% 26775 0xd308f07b2c2a2bae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 846)
    (fun v ↦ residualKernel.profStage1 v 846) 846)

/-- The check of the node `846`. -/
theorem nodeLit846_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 846)
      (fun v ↦ residualKernel.profStage1 v 846) 846 nodeLit846 = true := by
  decide +kernel

/-- The packed pairings at the node `847`. -/
def nodeLit847 : ℕ := precomputed% 26775 0x0222878081c44df4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 847)
    (fun v ↦ residualKernel.profStage1 v 847) 847)

/-- The check of the node `847`. -/
theorem nodeLit847_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 847)
      (fun v ↦ residualKernel.profStage1 v 847) 847 nodeLit847 = true := by
  decide +kernel

/-- The packed pairings at the node `848`. -/
def nodeLit848 : ℕ := precomputed% 26775 0xf311e5e9caeb7d99
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 848)
    (fun v ↦ residualKernel.profStage1 v 848) 848)

/-- The check of the node `848`. -/
theorem nodeLit848_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 848)
      (fun v ↦ residualKernel.profStage1 v 848) 848 nodeLit848 = true := by
  decide +kernel

/-- The packed pairings at the node `849`. -/
def nodeLit849 : ℕ := precomputed% 26775 0x4a98bb4a4eb8fd6c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 849)
    (fun v ↦ residualKernel.profStage1 v 849) 849)

/-- The check of the node `849`. -/
theorem nodeLit849_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 849)
      (fun v ↦ residualKernel.profStage1 v 849) 849 nodeLit849 = true := by
  decide +kernel

/-- The packed pairings at the node `850`. -/
def nodeLit850 : ℕ := precomputed% 26775 0xb43735b10f62e8e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 850)
    (fun v ↦ residualKernel.profStage1 v 850) 850)

/-- The check of the node `850`. -/
theorem nodeLit850_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 850)
      (fun v ↦ residualKernel.profStage1 v 850) 850 nodeLit850 = true := by
  decide +kernel

/-- The packed pairings at the node `851`. -/
def nodeLit851 : ℕ := precomputed% 26775 0xcd9abfba3a16c36e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 851)
    (fun v ↦ residualKernel.profStage1 v 851) 851)

/-- The check of the node `851`. -/
theorem nodeLit851_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 851)
      (fun v ↦ residualKernel.profStage1 v 851) 851 nodeLit851 = true := by
  decide +kernel

/-- The packed pairings at the node `852`. -/
def nodeLit852 : ℕ := precomputed% 26775 0x895faff669a68bdd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 852)
    (fun v ↦ residualKernel.profStage1 v 852) 852)

/-- The check of the node `852`. -/
theorem nodeLit852_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 852)
      (fun v ↦ residualKernel.profStage1 v 852) 852 nodeLit852 = true := by
  decide +kernel

/-- The packed pairings at the node `853`. -/
def nodeLit853 : ℕ := precomputed% 26775 0xe57ca8f9a71e96b1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 853)
    (fun v ↦ residualKernel.profStage1 v 853) 853)

/-- The check of the node `853`. -/
theorem nodeLit853_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 853)
      (fun v ↦ residualKernel.profStage1 v 853) 853 nodeLit853 = true := by
  decide +kernel

/-- The packed pairings at the node `854`. -/
def nodeLit854 : ℕ := precomputed% 26775 0x8c593e6eb3d9283f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 854)
    (fun v ↦ residualKernel.profStage1 v 854) 854)

/-- The check of the node `854`. -/
theorem nodeLit854_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 854)
      (fun v ↦ residualKernel.profStage1 v 854) 854 nodeLit854 = true := by
  decide +kernel

/-- The packed pairings at the node `855`. -/
def nodeLit855 : ℕ := precomputed% 26775 0xd7f9b29620bd91f9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 855)
    (fun v ↦ residualKernel.profStage1 v 855) 855)

/-- The check of the node `855`. -/
theorem nodeLit855_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 855)
      (fun v ↦ residualKernel.profStage1 v 855) 855 nodeLit855 = true := by
  decide +kernel

/-- The packed pairings at the node `856`. -/
def nodeLit856 : ℕ := precomputed% 26775 0xcf17478217794183
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 856)
    (fun v ↦ residualKernel.profStage1 v 856) 856)

/-- The check of the node `856`. -/
theorem nodeLit856_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 856)
      (fun v ↦ residualKernel.profStage1 v 856) 856 nodeLit856 = true := by
  decide +kernel

/-- The packed pairings at the node `857`. -/
def nodeLit857 : ℕ := precomputed% 26775 0xd60fe313ca76a3d7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 857)
    (fun v ↦ residualKernel.profStage1 v 857) 857)

/-- The check of the node `857`. -/
theorem nodeLit857_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 857)
      (fun v ↦ residualKernel.profStage1 v 857) 857 nodeLit857 = true := by
  decide +kernel

/-- The packed pairings at the node `858`. -/
def nodeLit858 : ℕ := precomputed% 26775 0xcb0bd7db66b5ae0b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 858)
    (fun v ↦ residualKernel.profStage1 v 858) 858)

/-- The check of the node `858`. -/
theorem nodeLit858_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 858)
      (fun v ↦ residualKernel.profStage1 v 858) 858 nodeLit858 = true := by
  decide +kernel

/-- The packed pairings at the node `859`. -/
def nodeLit859 : ℕ := precomputed% 26775 0x861a465063ab5f40
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 859)
    (fun v ↦ residualKernel.profStage1 v 859) 859)

/-- The check of the node `859`. -/
theorem nodeLit859_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 859)
      (fun v ↦ residualKernel.profStage1 v 859) 859 nodeLit859 = true := by
  decide +kernel

/-- The packed pairings at the node `860`. -/
def nodeLit860 : ℕ := precomputed% 26775 0xb86b9deefdafd947
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 860)
    (fun v ↦ residualKernel.profStage1 v 860) 860)

/-- The check of the node `860`. -/
theorem nodeLit860_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 860)
      (fun v ↦ residualKernel.profStage1 v 860) 860 nodeLit860 = true := by
  decide +kernel

/-- The packed pairings at the node `861`. -/
def nodeLit861 : ℕ := precomputed% 26775 0x964f294c46b2e6b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 861)
    (fun v ↦ residualKernel.profStage1 v 861) 861)

/-- The check of the node `861`. -/
theorem nodeLit861_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 861)
      (fun v ↦ residualKernel.profStage1 v 861) 861 nodeLit861 = true := by
  decide +kernel

/-- The packed pairings at the node `862`. -/
def nodeLit862 : ℕ := precomputed% 26775 0x22af099d8fe7be0e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 862)
    (fun v ↦ residualKernel.profStage1 v 862) 862)

/-- The check of the node `862`. -/
theorem nodeLit862_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 862)
      (fun v ↦ residualKernel.profStage1 v 862) 862 nodeLit862 = true := by
  decide +kernel

/-- The packed pairings at the node `863`. -/
def nodeLit863 : ℕ := precomputed% 26775 0x759eeb5b56320ca1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 863)
    (fun v ↦ residualKernel.profStage1 v 863) 863)

/-- The check of the node `863`. -/
theorem nodeLit863_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 863)
      (fun v ↦ residualKernel.profStage1 v 863) 863 nodeLit863 = true := by
  decide +kernel

/-- The packed pairings at the node `864`. -/
def nodeLit864 : ℕ := precomputed% 26775 0xff6edd52d00a5c21
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 864)
    (fun v ↦ residualKernel.profStage1 v 864) 864)

/-- The check of the node `864`. -/
theorem nodeLit864_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 864)
      (fun v ↦ residualKernel.profStage1 v 864) 864 nodeLit864 = true := by
  decide +kernel

/-- The packed pairings at the node `865`. -/
def nodeLit865 : ℕ := precomputed% 26775 0x93b6710e2057a372
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 865)
    (fun v ↦ residualKernel.profStage1 v 865) 865)

/-- The check of the node `865`. -/
theorem nodeLit865_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 865)
      (fun v ↦ residualKernel.profStage1 v 865) 865 nodeLit865 = true := by
  decide +kernel

/-- The packed pairings at the node `866`. -/
def nodeLit866 : ℕ := precomputed% 26775 0x99fb7c2af251cc89
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 866)
    (fun v ↦ residualKernel.profStage1 v 866) 866)

/-- The check of the node `866`. -/
theorem nodeLit866_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 866)
      (fun v ↦ residualKernel.profStage1 v 866) 866 nodeLit866 = true := by
  decide +kernel

/-- The packed pairings at the node `867`. -/
def nodeLit867 : ℕ := precomputed% 26775 0x4d63c8d7eff4e202
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 867)
    (fun v ↦ residualKernel.profStage1 v 867) 867)

/-- The check of the node `867`. -/
theorem nodeLit867_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 867)
      (fun v ↦ residualKernel.profStage1 v 867) 867 nodeLit867 = true := by
  decide +kernel

/-- The packed pairings at the node `868`. -/
def nodeLit868 : ℕ := precomputed% 26775 0x3db41072efb46d73
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 868)
    (fun v ↦ residualKernel.profStage1 v 868) 868)

/-- The check of the node `868`. -/
theorem nodeLit868_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 868)
      (fun v ↦ residualKernel.profStage1 v 868) 868 nodeLit868 = true := by
  decide +kernel

/-- The packed pairings at the node `869`. -/
def nodeLit869 : ℕ := precomputed% 26775 0xcff6727ccc70aca6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 869)
    (fun v ↦ residualKernel.profStage1 v 869) 869)

/-- The check of the node `869`. -/
theorem nodeLit869_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 869)
      (fun v ↦ residualKernel.profStage1 v 869) 869 nodeLit869 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
