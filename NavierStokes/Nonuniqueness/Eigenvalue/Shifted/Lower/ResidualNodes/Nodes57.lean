/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The residual pairings of the lower family at the nodes 855 to 869

For every node `j` of this range, `nodeLit855` to `nodeLit869` store the packed pairings of the 25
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
