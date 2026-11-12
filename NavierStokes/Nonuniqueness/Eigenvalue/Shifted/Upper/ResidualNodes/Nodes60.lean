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
# The residual pairings of the upper family at the nodes 900 to 914

For every node `j` of this range, `nodeLit900` to `nodeLit914` store the packed pairings of the 25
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

/-- The packed pairings at the node `900`. -/
def nodeLit900 : ℕ := precomputed% 26775 0xfaed12ec7e570940
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 900)
    (fun v ↦ residualKernel.profStage1 v 900) 900)

/-- The check of the node `900`. -/
theorem nodeLit900_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 900)
      (fun v ↦ residualKernel.profStage1 v 900) 900 nodeLit900 = true := by
  decide +kernel

/-- The packed pairings at the node `901`. -/
def nodeLit901 : ℕ := precomputed% 26775 0x644ad821a1c38386
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 901)
    (fun v ↦ residualKernel.profStage1 v 901) 901)

/-- The check of the node `901`. -/
theorem nodeLit901_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 901)
      (fun v ↦ residualKernel.profStage1 v 901) 901 nodeLit901 = true := by
  decide +kernel

/-- The packed pairings at the node `902`. -/
def nodeLit902 : ℕ := precomputed% 26775 0x6e27c949c26227cc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 902)
    (fun v ↦ residualKernel.profStage1 v 902) 902)

/-- The check of the node `902`. -/
theorem nodeLit902_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 902)
      (fun v ↦ residualKernel.profStage1 v 902) 902 nodeLit902 = true := by
  decide +kernel

/-- The packed pairings at the node `903`. -/
def nodeLit903 : ℕ := precomputed% 26775 0xbe66e0ccf7234bd7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 903)
    (fun v ↦ residualKernel.profStage1 v 903) 903)

/-- The check of the node `903`. -/
theorem nodeLit903_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 903)
      (fun v ↦ residualKernel.profStage1 v 903) 903 nodeLit903 = true := by
  decide +kernel

/-- The packed pairings at the node `904`. -/
def nodeLit904 : ℕ := precomputed% 26775 0x0fe118af964e3f43
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 904)
    (fun v ↦ residualKernel.profStage1 v 904) 904)

/-- The check of the node `904`. -/
theorem nodeLit904_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 904)
      (fun v ↦ residualKernel.profStage1 v 904) 904 nodeLit904 = true := by
  decide +kernel

/-- The packed pairings at the node `905`. -/
def nodeLit905 : ℕ := precomputed% 26775 0x70af0e9abc5bfa21
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 905)
    (fun v ↦ residualKernel.profStage1 v 905) 905)

/-- The check of the node `905`. -/
theorem nodeLit905_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 905)
      (fun v ↦ residualKernel.profStage1 v 905) 905 nodeLit905 = true := by
  decide +kernel

/-- The packed pairings at the node `906`. -/
def nodeLit906 : ℕ := precomputed% 26775 0x722a52cfaea1623f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 906)
    (fun v ↦ residualKernel.profStage1 v 906) 906)

/-- The check of the node `906`. -/
theorem nodeLit906_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 906)
      (fun v ↦ residualKernel.profStage1 v 906) 906 nodeLit906 = true := by
  decide +kernel

/-- The packed pairings at the node `907`. -/
def nodeLit907 : ℕ := precomputed% 26775 0xd9c4311400ceaa59
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 907)
    (fun v ↦ residualKernel.profStage1 v 907) 907)

/-- The check of the node `907`. -/
theorem nodeLit907_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 907)
      (fun v ↦ residualKernel.profStage1 v 907) 907 nodeLit907 = true := by
  decide +kernel

/-- The packed pairings at the node `908`. -/
def nodeLit908 : ℕ := precomputed% 26775 0xa88d9f217acfb261
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 908)
    (fun v ↦ residualKernel.profStage1 v 908) 908)

/-- The check of the node `908`. -/
theorem nodeLit908_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 908)
      (fun v ↦ residualKernel.profStage1 v 908) 908 nodeLit908 = true := by
  decide +kernel

/-- The packed pairings at the node `909`. -/
def nodeLit909 : ℕ := precomputed% 26775 0x8f93d5d953b63c02
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 909)
    (fun v ↦ residualKernel.profStage1 v 909) 909)

/-- The check of the node `909`. -/
theorem nodeLit909_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 909)
      (fun v ↦ residualKernel.profStage1 v 909) 909 nodeLit909 = true := by
  decide +kernel

/-- The packed pairings at the node `910`. -/
def nodeLit910 : ℕ := precomputed% 26775 0x67f9fde89f1d8489
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 910)
    (fun v ↦ residualKernel.profStage1 v 910) 910)

/-- The check of the node `910`. -/
theorem nodeLit910_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 910)
      (fun v ↦ residualKernel.profStage1 v 910) 910 nodeLit910 = true := by
  decide +kernel

/-- The packed pairings at the node `911`. -/
def nodeLit911 : ℕ := precomputed% 26775 0x076a1d6e7904198d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 911)
    (fun v ↦ residualKernel.profStage1 v 911) 911)

/-- The check of the node `911`. -/
theorem nodeLit911_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 911)
      (fun v ↦ residualKernel.profStage1 v 911) 911 nodeLit911 = true := by
  decide +kernel

/-- The packed pairings at the node `912`. -/
def nodeLit912 : ℕ := precomputed% 26775 0x4f4013e8ed8f82d7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 912)
    (fun v ↦ residualKernel.profStage1 v 912) 912)

/-- The check of the node `912`. -/
theorem nodeLit912_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 912)
      (fun v ↦ residualKernel.profStage1 v 912) 912 nodeLit912 = true := by
  decide +kernel

/-- The packed pairings at the node `913`. -/
def nodeLit913 : ℕ := precomputed% 26775 0x78ebd65837565bd8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 913)
    (fun v ↦ residualKernel.profStage1 v 913) 913)

/-- The check of the node `913`. -/
theorem nodeLit913_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 913)
      (fun v ↦ residualKernel.profStage1 v 913) 913 nodeLit913 = true := by
  decide +kernel

/-- The packed pairings at the node `914`. -/
def nodeLit914 : ℕ := precomputed% 26775 0x2b0f9f310057adb8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 914)
    (fun v ↦ residualKernel.profStage1 v 914) 914)

/-- The check of the node `914`. -/
theorem nodeLit914_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 914)
      (fun v ↦ residualKernel.profStage1 v 914) 914 nodeLit914 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
