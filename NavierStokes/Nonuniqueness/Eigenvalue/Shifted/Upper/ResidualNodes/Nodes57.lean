/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the upper family at the nodes 855 to 869

For every node `j` of this range, `nodeLit855` to `nodeLit869` store the packed pairings of the 25
shifted fields of the upper endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `855`. -/
def nodeLit855 : ℕ := precomputed% 26775 0x8518c6c77e2227f6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 855)
    (fun v ↦ residualKernel.profStage1 v 855) 855)

/-- The check of the node `855`. -/
theorem nodeLit855_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 855)
      (fun v ↦ residualKernel.profStage1 v 855) 855 nodeLit855 = true := by
  decide +kernel

/-- The packed pairings at the node `856`. -/
def nodeLit856 : ℕ := precomputed% 26775 0x952b607b462ad563
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 856)
    (fun v ↦ residualKernel.profStage1 v 856) 856)

/-- The check of the node `856`. -/
theorem nodeLit856_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 856)
      (fun v ↦ residualKernel.profStage1 v 856) 856 nodeLit856 = true := by
  decide +kernel

/-- The packed pairings at the node `857`. -/
def nodeLit857 : ℕ := precomputed% 26775 0x12c064f2c7ddbd15
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 857)
    (fun v ↦ residualKernel.profStage1 v 857) 857)

/-- The check of the node `857`. -/
theorem nodeLit857_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 857)
      (fun v ↦ residualKernel.profStage1 v 857) 857 nodeLit857 = true := by
  decide +kernel

/-- The packed pairings at the node `858`. -/
def nodeLit858 : ℕ := precomputed% 26775 0x130518195732cebe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 858)
    (fun v ↦ residualKernel.profStage1 v 858) 858)

/-- The check of the node `858`. -/
theorem nodeLit858_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 858)
      (fun v ↦ residualKernel.profStage1 v 858) 858 nodeLit858 = true := by
  decide +kernel

/-- The packed pairings at the node `859`. -/
def nodeLit859 : ℕ := precomputed% 26775 0x5598e46380c91383
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 859)
    (fun v ↦ residualKernel.profStage1 v 859) 859)

/-- The check of the node `859`. -/
theorem nodeLit859_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 859)
      (fun v ↦ residualKernel.profStage1 v 859) 859 nodeLit859 = true := by
  decide +kernel

/-- The packed pairings at the node `860`. -/
def nodeLit860 : ℕ := precomputed% 26775 0x3333b1d559363e71
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 860)
    (fun v ↦ residualKernel.profStage1 v 860) 860)

/-- The check of the node `860`. -/
theorem nodeLit860_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 860)
      (fun v ↦ residualKernel.profStage1 v 860) 860 nodeLit860 = true := by
  decide +kernel

/-- The packed pairings at the node `861`. -/
def nodeLit861 : ℕ := precomputed% 26775 0xb537b5faa6989cfc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 861)
    (fun v ↦ residualKernel.profStage1 v 861) 861)

/-- The check of the node `861`. -/
theorem nodeLit861_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 861)
      (fun v ↦ residualKernel.profStage1 v 861) 861 nodeLit861 = true := by
  decide +kernel

/-- The packed pairings at the node `862`. -/
def nodeLit862 : ℕ := precomputed% 26775 0x0ceeed18c5d6da2d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 862)
    (fun v ↦ residualKernel.profStage1 v 862) 862)

/-- The check of the node `862`. -/
theorem nodeLit862_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 862)
      (fun v ↦ residualKernel.profStage1 v 862) 862 nodeLit862 = true := by
  decide +kernel

/-- The packed pairings at the node `863`. -/
def nodeLit863 : ℕ := precomputed% 26775 0x36a87daa91625be6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 863)
    (fun v ↦ residualKernel.profStage1 v 863) 863)

/-- The check of the node `863`. -/
theorem nodeLit863_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 863)
      (fun v ↦ residualKernel.profStage1 v 863) 863 nodeLit863 = true := by
  decide +kernel

/-- The packed pairings at the node `864`. -/
def nodeLit864 : ℕ := precomputed% 26775 0x2f4b537c63bbb0f3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 864)
    (fun v ↦ residualKernel.profStage1 v 864) 864)

/-- The check of the node `864`. -/
theorem nodeLit864_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 864)
      (fun v ↦ residualKernel.profStage1 v 864) 864 nodeLit864 = true := by
  decide +kernel

/-- The packed pairings at the node `865`. -/
def nodeLit865 : ℕ := precomputed% 26775 0x67ef4c5bb10270a8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 865)
    (fun v ↦ residualKernel.profStage1 v 865) 865)

/-- The check of the node `865`. -/
theorem nodeLit865_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 865)
      (fun v ↦ residualKernel.profStage1 v 865) 865 nodeLit865 = true := by
  decide +kernel

/-- The packed pairings at the node `866`. -/
def nodeLit866 : ℕ := precomputed% 26775 0xb24bbc61bbc3b244
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 866)
    (fun v ↦ residualKernel.profStage1 v 866) 866)

/-- The check of the node `866`. -/
theorem nodeLit866_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 866)
      (fun v ↦ residualKernel.profStage1 v 866) 866 nodeLit866 = true := by
  decide +kernel

/-- The packed pairings at the node `867`. -/
def nodeLit867 : ℕ := precomputed% 26775 0x013b22864bdfcf5e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 867)
    (fun v ↦ residualKernel.profStage1 v 867) 867)

/-- The check of the node `867`. -/
theorem nodeLit867_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 867)
      (fun v ↦ residualKernel.profStage1 v 867) 867 nodeLit867 = true := by
  decide +kernel

/-- The packed pairings at the node `868`. -/
def nodeLit868 : ℕ := precomputed% 26775 0xa8f3a48e29025c9a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 868)
    (fun v ↦ residualKernel.profStage1 v 868) 868)

/-- The check of the node `868`. -/
theorem nodeLit868_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 868)
      (fun v ↦ residualKernel.profStage1 v 868) 868 nodeLit868 = true := by
  decide +kernel

/-- The packed pairings at the node `869`. -/
def nodeLit869 : ℕ := precomputed% 26775 0x5ce554c2d41de8bc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 869)
    (fun v ↦ residualKernel.profStage1 v 869) 869)

/-- The check of the node `869`. -/
theorem nodeLit869_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 869)
      (fun v ↦ residualKernel.profStage1 v 869) 869 nodeLit869 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
