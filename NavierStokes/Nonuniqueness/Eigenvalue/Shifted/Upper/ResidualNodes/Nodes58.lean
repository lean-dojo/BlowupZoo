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
# The residual pairings of the upper family at the nodes 870 to 884

For every node `j` of this range, `nodeLit870` to `nodeLit884` store the packed pairings of the 25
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

/-- The packed pairings at the node `870`. -/
def nodeLit870 : ℕ := precomputed% 26775 0x8d624507e4ccf0a3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 870)
    (fun v ↦ residualKernel.profStage1 v 870) 870)

/-- The check of the node `870`. -/
theorem nodeLit870_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 870)
      (fun v ↦ residualKernel.profStage1 v 870) 870 nodeLit870 = true := by
  decide +kernel

/-- The packed pairings at the node `871`. -/
def nodeLit871 : ℕ := precomputed% 26775 0x5186cb58ba0e169b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 871)
    (fun v ↦ residualKernel.profStage1 v 871) 871)

/-- The check of the node `871`. -/
theorem nodeLit871_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 871)
      (fun v ↦ residualKernel.profStage1 v 871) 871 nodeLit871 = true := by
  decide +kernel

/-- The packed pairings at the node `872`. -/
def nodeLit872 : ℕ := precomputed% 26775 0xe1247e4429fb3fe9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 872)
    (fun v ↦ residualKernel.profStage1 v 872) 872)

/-- The check of the node `872`. -/
theorem nodeLit872_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 872)
      (fun v ↦ residualKernel.profStage1 v 872) 872 nodeLit872 = true := by
  decide +kernel

/-- The packed pairings at the node `873`. -/
def nodeLit873 : ℕ := precomputed% 26775 0x48dd0a18e95f1748
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 873)
    (fun v ↦ residualKernel.profStage1 v 873) 873)

/-- The check of the node `873`. -/
theorem nodeLit873_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 873)
      (fun v ↦ residualKernel.profStage1 v 873) 873 nodeLit873 = true := by
  decide +kernel

/-- The packed pairings at the node `874`. -/
def nodeLit874 : ℕ := precomputed% 26775 0x5f214705a1caa840
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 874)
    (fun v ↦ residualKernel.profStage1 v 874) 874)

/-- The check of the node `874`. -/
theorem nodeLit874_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 874)
      (fun v ↦ residualKernel.profStage1 v 874) 874 nodeLit874 = true := by
  decide +kernel

/-- The packed pairings at the node `875`. -/
def nodeLit875 : ℕ := precomputed% 26775 0xbde09abe24a07b44
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 875)
    (fun v ↦ residualKernel.profStage1 v 875) 875)

/-- The check of the node `875`. -/
theorem nodeLit875_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 875)
      (fun v ↦ residualKernel.profStage1 v 875) 875 nodeLit875 = true := by
  decide +kernel

/-- The packed pairings at the node `876`. -/
def nodeLit876 : ℕ := precomputed% 26775 0xf0ab77dea89c1bdd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 876)
    (fun v ↦ residualKernel.profStage1 v 876) 876)

/-- The check of the node `876`. -/
theorem nodeLit876_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 876)
      (fun v ↦ residualKernel.profStage1 v 876) 876 nodeLit876 = true := by
  decide +kernel

/-- The packed pairings at the node `877`. -/
def nodeLit877 : ℕ := precomputed% 26775 0xa2d004ca7036c82b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 877)
    (fun v ↦ residualKernel.profStage1 v 877) 877)

/-- The check of the node `877`. -/
theorem nodeLit877_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 877)
      (fun v ↦ residualKernel.profStage1 v 877) 877 nodeLit877 = true := by
  decide +kernel

/-- The packed pairings at the node `878`. -/
def nodeLit878 : ℕ := precomputed% 26775 0xa80b43308e4fdd26
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 878)
    (fun v ↦ residualKernel.profStage1 v 878) 878)

/-- The check of the node `878`. -/
theorem nodeLit878_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 878)
      (fun v ↦ residualKernel.profStage1 v 878) 878 nodeLit878 = true := by
  decide +kernel

/-- The packed pairings at the node `879`. -/
def nodeLit879 : ℕ := precomputed% 26775 0x7eb5baa30fc9e3ee
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 879)
    (fun v ↦ residualKernel.profStage1 v 879) 879)

/-- The check of the node `879`. -/
theorem nodeLit879_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 879)
      (fun v ↦ residualKernel.profStage1 v 879) 879 nodeLit879 = true := by
  decide +kernel

/-- The packed pairings at the node `880`. -/
def nodeLit880 : ℕ := precomputed% 26775 0x7517651cdc88991d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 880)
    (fun v ↦ residualKernel.profStage1 v 880) 880)

/-- The check of the node `880`. -/
theorem nodeLit880_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 880)
      (fun v ↦ residualKernel.profStage1 v 880) 880 nodeLit880 = true := by
  decide +kernel

/-- The packed pairings at the node `881`. -/
def nodeLit881 : ℕ := precomputed% 26775 0xbf1354abf5bd8014
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 881)
    (fun v ↦ residualKernel.profStage1 v 881) 881)

/-- The check of the node `881`. -/
theorem nodeLit881_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 881)
      (fun v ↦ residualKernel.profStage1 v 881) 881 nodeLit881 = true := by
  decide +kernel

/-- The packed pairings at the node `882`. -/
def nodeLit882 : ℕ := precomputed% 26775 0x21441c0ed1118e84
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 882)
    (fun v ↦ residualKernel.profStage1 v 882) 882)

/-- The check of the node `882`. -/
theorem nodeLit882_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 882)
      (fun v ↦ residualKernel.profStage1 v 882) 882 nodeLit882 = true := by
  decide +kernel

/-- The packed pairings at the node `883`. -/
def nodeLit883 : ℕ := precomputed% 26775 0x473e0699eb2592ed
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 883)
    (fun v ↦ residualKernel.profStage1 v 883) 883)

/-- The check of the node `883`. -/
theorem nodeLit883_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 883)
      (fun v ↦ residualKernel.profStage1 v 883) 883 nodeLit883 = true := by
  decide +kernel

/-- The packed pairings at the node `884`. -/
def nodeLit884 : ℕ := precomputed% 26775 0x07d216e0f0865e98
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 884)
    (fun v ↦ residualKernel.profStage1 v 884) 884)

/-- The check of the node `884`. -/
theorem nodeLit884_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 884)
      (fun v ↦ residualKernel.profStage1 v 884) 884 nodeLit884 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
