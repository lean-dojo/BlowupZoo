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
# The residual pairings of the lower family at the nodes 1365 to 1379

For every node `j` of this range, `nodeLit1365` to `nodeLit1379` store the packed pairings of the 25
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

/-- The packed pairings at the node `1365`. -/
def nodeLit1365 : ℕ := precomputed% 26775 0xf366cce3f90f5af6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1365)
    (fun v ↦ residualKernel.profStage1 v 1365) 1365)

/-- The check of the node `1365`. -/
theorem nodeLit1365_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1365)
      (fun v ↦ residualKernel.profStage1 v 1365) 1365 nodeLit1365 = true := by
  decide +kernel

/-- The packed pairings at the node `1366`. -/
def nodeLit1366 : ℕ := precomputed% 26775 0x3dc40fe299f19709
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1366)
    (fun v ↦ residualKernel.profStage1 v 1366) 1366)

/-- The check of the node `1366`. -/
theorem nodeLit1366_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1366)
      (fun v ↦ residualKernel.profStage1 v 1366) 1366 nodeLit1366 = true := by
  decide +kernel

/-- The packed pairings at the node `1367`. -/
def nodeLit1367 : ℕ := precomputed% 26775 0x5e84551a7f323e7d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1367)
    (fun v ↦ residualKernel.profStage1 v 1367) 1367)

/-- The check of the node `1367`. -/
theorem nodeLit1367_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1367)
      (fun v ↦ residualKernel.profStage1 v 1367) 1367 nodeLit1367 = true := by
  decide +kernel

/-- The packed pairings at the node `1368`. -/
def nodeLit1368 : ℕ := precomputed% 26775 0x6aa32599402783d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1368)
    (fun v ↦ residualKernel.profStage1 v 1368) 1368)

/-- The check of the node `1368`. -/
theorem nodeLit1368_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1368)
      (fun v ↦ residualKernel.profStage1 v 1368) 1368 nodeLit1368 = true := by
  decide +kernel

/-- The packed pairings at the node `1369`. -/
def nodeLit1369 : ℕ := precomputed% 26775 0x9ecf39c4d2e583ef
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1369)
    (fun v ↦ residualKernel.profStage1 v 1369) 1369)

/-- The check of the node `1369`. -/
theorem nodeLit1369_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1369)
      (fun v ↦ residualKernel.profStage1 v 1369) 1369 nodeLit1369 = true := by
  decide +kernel

/-- The packed pairings at the node `1370`. -/
def nodeLit1370 : ℕ := precomputed% 26775 0x8475c9e28051460a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1370)
    (fun v ↦ residualKernel.profStage1 v 1370) 1370)

/-- The check of the node `1370`. -/
theorem nodeLit1370_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1370)
      (fun v ↦ residualKernel.profStage1 v 1370) 1370 nodeLit1370 = true := by
  decide +kernel

/-- The packed pairings at the node `1371`. -/
def nodeLit1371 : ℕ := precomputed% 26775 0x63a8c5e49953904d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1371)
    (fun v ↦ residualKernel.profStage1 v 1371) 1371)

/-- The check of the node `1371`. -/
theorem nodeLit1371_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1371)
      (fun v ↦ residualKernel.profStage1 v 1371) 1371 nodeLit1371 = true := by
  decide +kernel

/-- The packed pairings at the node `1372`. -/
def nodeLit1372 : ℕ := precomputed% 26775 0x3c37a0d082370ae0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1372)
    (fun v ↦ residualKernel.profStage1 v 1372) 1372)

/-- The check of the node `1372`. -/
theorem nodeLit1372_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1372)
      (fun v ↦ residualKernel.profStage1 v 1372) 1372 nodeLit1372 = true := by
  decide +kernel

/-- The packed pairings at the node `1373`. -/
def nodeLit1373 : ℕ := precomputed% 26775 0xa3c8b49947099362
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1373)
    (fun v ↦ residualKernel.profStage1 v 1373) 1373)

/-- The check of the node `1373`. -/
theorem nodeLit1373_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1373)
      (fun v ↦ residualKernel.profStage1 v 1373) 1373 nodeLit1373 = true := by
  decide +kernel

/-- The packed pairings at the node `1374`. -/
def nodeLit1374 : ℕ := precomputed% 26775 0x48e6a4d1e130fee8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1374)
    (fun v ↦ residualKernel.profStage1 v 1374) 1374)

/-- The check of the node `1374`. -/
theorem nodeLit1374_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1374)
      (fun v ↦ residualKernel.profStage1 v 1374) 1374 nodeLit1374 = true := by
  decide +kernel

/-- The packed pairings at the node `1375`. -/
def nodeLit1375 : ℕ := precomputed% 26775 0xd3f9faac7c6d8899
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1375)
    (fun v ↦ residualKernel.profStage1 v 1375) 1375)

/-- The check of the node `1375`. -/
theorem nodeLit1375_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1375)
      (fun v ↦ residualKernel.profStage1 v 1375) 1375 nodeLit1375 = true := by
  decide +kernel

/-- The packed pairings at the node `1376`. -/
def nodeLit1376 : ℕ := precomputed% 26775 0xf7abf189165a3fc3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1376)
    (fun v ↦ residualKernel.profStage1 v 1376) 1376)

/-- The check of the node `1376`. -/
theorem nodeLit1376_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1376)
      (fun v ↦ residualKernel.profStage1 v 1376) 1376 nodeLit1376 = true := by
  decide +kernel

/-- The packed pairings at the node `1377`. -/
def nodeLit1377 : ℕ := precomputed% 26775 0x05503af8cc680083
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1377)
    (fun v ↦ residualKernel.profStage1 v 1377) 1377)

/-- The check of the node `1377`. -/
theorem nodeLit1377_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1377)
      (fun v ↦ residualKernel.profStage1 v 1377) 1377 nodeLit1377 = true := by
  decide +kernel

/-- The packed pairings at the node `1378`. -/
def nodeLit1378 : ℕ := precomputed% 26775 0x541ade9a2084d8b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1378)
    (fun v ↦ residualKernel.profStage1 v 1378) 1378)

/-- The check of the node `1378`. -/
theorem nodeLit1378_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1378)
      (fun v ↦ residualKernel.profStage1 v 1378) 1378 nodeLit1378 = true := by
  decide +kernel

/-- The packed pairings at the node `1379`. -/
def nodeLit1379 : ℕ := precomputed% 26775 0xf64e182add5e9c17
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1379)
    (fun v ↦ residualKernel.profStage1 v 1379) 1379)

/-- The check of the node `1379`. -/
theorem nodeLit1379_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1379)
      (fun v ↦ residualKernel.profStage1 v 1379) 1379 nodeLit1379 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
