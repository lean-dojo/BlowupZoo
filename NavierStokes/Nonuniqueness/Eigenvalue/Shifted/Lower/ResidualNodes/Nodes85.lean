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
# The residual pairings of the lower family at the nodes 1275 to 1289

For every node `j` of this range, `nodeLit1275` to `nodeLit1289` store the packed pairings of the 25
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

/-- The packed pairings at the node `1275`. -/
def nodeLit1275 : ℕ := precomputed% 26775 0x6ce38603ef135191
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1275)
    (fun v ↦ residualKernel.profStage1 v 1275) 1275)

/-- The check of the node `1275`. -/
theorem nodeLit1275_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1275)
      (fun v ↦ residualKernel.profStage1 v 1275) 1275 nodeLit1275 = true := by
  decide +kernel

/-- The packed pairings at the node `1276`. -/
def nodeLit1276 : ℕ := precomputed% 26775 0x199c4da277221b2b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1276)
    (fun v ↦ residualKernel.profStage1 v 1276) 1276)

/-- The check of the node `1276`. -/
theorem nodeLit1276_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1276)
      (fun v ↦ residualKernel.profStage1 v 1276) 1276 nodeLit1276 = true := by
  decide +kernel

/-- The packed pairings at the node `1277`. -/
def nodeLit1277 : ℕ := precomputed% 26775 0xfa6e5de2297d2c5f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1277)
    (fun v ↦ residualKernel.profStage1 v 1277) 1277)

/-- The check of the node `1277`. -/
theorem nodeLit1277_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1277)
      (fun v ↦ residualKernel.profStage1 v 1277) 1277 nodeLit1277 = true := by
  decide +kernel

/-- The packed pairings at the node `1278`. -/
def nodeLit1278 : ℕ := precomputed% 26775 0xede0960d35b26524
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1278)
    (fun v ↦ residualKernel.profStage1 v 1278) 1278)

/-- The check of the node `1278`. -/
theorem nodeLit1278_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1278)
      (fun v ↦ residualKernel.profStage1 v 1278) 1278 nodeLit1278 = true := by
  decide +kernel

/-- The packed pairings at the node `1279`. -/
def nodeLit1279 : ℕ := precomputed% 26775 0x017cdfc7177ea36d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1279)
    (fun v ↦ residualKernel.profStage1 v 1279) 1279)

/-- The check of the node `1279`. -/
theorem nodeLit1279_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1279)
      (fun v ↦ residualKernel.profStage1 v 1279) 1279 nodeLit1279 = true := by
  decide +kernel

/-- The packed pairings at the node `1280`. -/
def nodeLit1280 : ℕ := precomputed% 26775 0x87f4db3918795f1f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1280)
    (fun v ↦ residualKernel.profStage1 v 1280) 1280)

/-- The check of the node `1280`. -/
theorem nodeLit1280_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1280)
      (fun v ↦ residualKernel.profStage1 v 1280) 1280 nodeLit1280 = true := by
  decide +kernel

/-- The packed pairings at the node `1281`. -/
def nodeLit1281 : ℕ := precomputed% 26775 0xaa573668585c2c22
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1281)
    (fun v ↦ residualKernel.profStage1 v 1281) 1281)

/-- The check of the node `1281`. -/
theorem nodeLit1281_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1281)
      (fun v ↦ residualKernel.profStage1 v 1281) 1281 nodeLit1281 = true := by
  decide +kernel

/-- The packed pairings at the node `1282`. -/
def nodeLit1282 : ℕ := precomputed% 26775 0xaf6359d2564490ab
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1282)
    (fun v ↦ residualKernel.profStage1 v 1282) 1282)

/-- The check of the node `1282`. -/
theorem nodeLit1282_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1282)
      (fun v ↦ residualKernel.profStage1 v 1282) 1282 nodeLit1282 = true := by
  decide +kernel

/-- The packed pairings at the node `1283`. -/
def nodeLit1283 : ℕ := precomputed% 26775 0xd3b2c98f9edfb1cc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1283)
    (fun v ↦ residualKernel.profStage1 v 1283) 1283)

/-- The check of the node `1283`. -/
theorem nodeLit1283_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1283)
      (fun v ↦ residualKernel.profStage1 v 1283) 1283 nodeLit1283 = true := by
  decide +kernel

/-- The packed pairings at the node `1284`. -/
def nodeLit1284 : ℕ := precomputed% 26775 0xe4f72aedef886a58
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1284)
    (fun v ↦ residualKernel.profStage1 v 1284) 1284)

/-- The check of the node `1284`. -/
theorem nodeLit1284_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1284)
      (fun v ↦ residualKernel.profStage1 v 1284) 1284 nodeLit1284 = true := by
  decide +kernel

/-- The packed pairings at the node `1285`. -/
def nodeLit1285 : ℕ := precomputed% 26775 0xaa40236887b034ca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1285)
    (fun v ↦ residualKernel.profStage1 v 1285) 1285)

/-- The check of the node `1285`. -/
theorem nodeLit1285_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1285)
      (fun v ↦ residualKernel.profStage1 v 1285) 1285 nodeLit1285 = true := by
  decide +kernel

/-- The packed pairings at the node `1286`. -/
def nodeLit1286 : ℕ := precomputed% 26775 0xde9e90da1340bc7a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1286)
    (fun v ↦ residualKernel.profStage1 v 1286) 1286)

/-- The check of the node `1286`. -/
theorem nodeLit1286_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1286)
      (fun v ↦ residualKernel.profStage1 v 1286) 1286 nodeLit1286 = true := by
  decide +kernel

/-- The packed pairings at the node `1287`. -/
def nodeLit1287 : ℕ := precomputed% 26775 0x4a55e946a30044e7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1287)
    (fun v ↦ residualKernel.profStage1 v 1287) 1287)

/-- The check of the node `1287`. -/
theorem nodeLit1287_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1287)
      (fun v ↦ residualKernel.profStage1 v 1287) 1287 nodeLit1287 = true := by
  decide +kernel

/-- The packed pairings at the node `1288`. -/
def nodeLit1288 : ℕ := precomputed% 26775 0xce06c6c34153b4da
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1288)
    (fun v ↦ residualKernel.profStage1 v 1288) 1288)

/-- The check of the node `1288`. -/
theorem nodeLit1288_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1288)
      (fun v ↦ residualKernel.profStage1 v 1288) 1288 nodeLit1288 = true := by
  decide +kernel

/-- The packed pairings at the node `1289`. -/
def nodeLit1289 : ℕ := precomputed% 26775 0x9294de0e746f829f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1289)
    (fun v ↦ residualKernel.profStage1 v 1289) 1289)

/-- The check of the node `1289`. -/
theorem nodeLit1289_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1289)
      (fun v ↦ residualKernel.profStage1 v 1289) 1289 nodeLit1289 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
