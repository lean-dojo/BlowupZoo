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
# The residual pairings of the upper family at the nodes 1305 to 1319

For every node `j` of this range, `nodeLit1305` to `nodeLit1319` store the packed pairings of the 25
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

/-- The packed pairings at the node `1305`. -/
def nodeLit1305 : ℕ := precomputed% 26775 0x3c42144162ccb700
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1305)
    (fun v ↦ residualKernel.profStage1 v 1305) 1305)

/-- The check of the node `1305`. -/
theorem nodeLit1305_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1305)
      (fun v ↦ residualKernel.profStage1 v 1305) 1305 nodeLit1305 = true := by
  decide +kernel

/-- The packed pairings at the node `1306`. -/
def nodeLit1306 : ℕ := precomputed% 26775 0x73173226ab90d792
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1306)
    (fun v ↦ residualKernel.profStage1 v 1306) 1306)

/-- The check of the node `1306`. -/
theorem nodeLit1306_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1306)
      (fun v ↦ residualKernel.profStage1 v 1306) 1306 nodeLit1306 = true := by
  decide +kernel

/-- The packed pairings at the node `1307`. -/
def nodeLit1307 : ℕ := precomputed% 26775 0x546e97eea541bd07
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1307)
    (fun v ↦ residualKernel.profStage1 v 1307) 1307)

/-- The check of the node `1307`. -/
theorem nodeLit1307_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1307)
      (fun v ↦ residualKernel.profStage1 v 1307) 1307 nodeLit1307 = true := by
  decide +kernel

/-- The packed pairings at the node `1308`. -/
def nodeLit1308 : ℕ := precomputed% 26775 0x16cc221d6fd3547f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1308)
    (fun v ↦ residualKernel.profStage1 v 1308) 1308)

/-- The check of the node `1308`. -/
theorem nodeLit1308_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1308)
      (fun v ↦ residualKernel.profStage1 v 1308) 1308 nodeLit1308 = true := by
  decide +kernel

/-- The packed pairings at the node `1309`. -/
def nodeLit1309 : ℕ := precomputed% 26775 0xe33f6417bb19ed31
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1309)
    (fun v ↦ residualKernel.profStage1 v 1309) 1309)

/-- The check of the node `1309`. -/
theorem nodeLit1309_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1309)
      (fun v ↦ residualKernel.profStage1 v 1309) 1309 nodeLit1309 = true := by
  decide +kernel

/-- The packed pairings at the node `1310`. -/
def nodeLit1310 : ℕ := precomputed% 26775 0x5aa429b65620e30e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1310)
    (fun v ↦ residualKernel.profStage1 v 1310) 1310)

/-- The check of the node `1310`. -/
theorem nodeLit1310_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1310)
      (fun v ↦ residualKernel.profStage1 v 1310) 1310 nodeLit1310 = true := by
  decide +kernel

/-- The packed pairings at the node `1311`. -/
def nodeLit1311 : ℕ := precomputed% 26775 0x96c2110a45991d02
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1311)
    (fun v ↦ residualKernel.profStage1 v 1311) 1311)

/-- The check of the node `1311`. -/
theorem nodeLit1311_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1311)
      (fun v ↦ residualKernel.profStage1 v 1311) 1311 nodeLit1311 = true := by
  decide +kernel

/-- The packed pairings at the node `1312`. -/
def nodeLit1312 : ℕ := precomputed% 26775 0xc85acc611db04213
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1312)
    (fun v ↦ residualKernel.profStage1 v 1312) 1312)

/-- The check of the node `1312`. -/
theorem nodeLit1312_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1312)
      (fun v ↦ residualKernel.profStage1 v 1312) 1312 nodeLit1312 = true := by
  decide +kernel

/-- The packed pairings at the node `1313`. -/
def nodeLit1313 : ℕ := precomputed% 26775 0x00a415b8b7c4a072
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1313)
    (fun v ↦ residualKernel.profStage1 v 1313) 1313)

/-- The check of the node `1313`. -/
theorem nodeLit1313_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1313)
      (fun v ↦ residualKernel.profStage1 v 1313) 1313 nodeLit1313 = true := by
  decide +kernel

/-- The packed pairings at the node `1314`. -/
def nodeLit1314 : ℕ := precomputed% 26775 0xce3c9f80a958b880
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1314)
    (fun v ↦ residualKernel.profStage1 v 1314) 1314)

/-- The check of the node `1314`. -/
theorem nodeLit1314_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1314)
      (fun v ↦ residualKernel.profStage1 v 1314) 1314 nodeLit1314 = true := by
  decide +kernel

/-- The packed pairings at the node `1315`. -/
def nodeLit1315 : ℕ := precomputed% 26775 0x0f914fd93d2fcfdf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1315)
    (fun v ↦ residualKernel.profStage1 v 1315) 1315)

/-- The check of the node `1315`. -/
theorem nodeLit1315_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1315)
      (fun v ↦ residualKernel.profStage1 v 1315) 1315 nodeLit1315 = true := by
  decide +kernel

/-- The packed pairings at the node `1316`. -/
def nodeLit1316 : ℕ := precomputed% 26775 0x3d009fa63acbdba1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1316)
    (fun v ↦ residualKernel.profStage1 v 1316) 1316)

/-- The check of the node `1316`. -/
theorem nodeLit1316_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1316)
      (fun v ↦ residualKernel.profStage1 v 1316) 1316 nodeLit1316 = true := by
  decide +kernel

/-- The packed pairings at the node `1317`. -/
def nodeLit1317 : ℕ := precomputed% 26775 0x777e92db2259a3af
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1317)
    (fun v ↦ residualKernel.profStage1 v 1317) 1317)

/-- The check of the node `1317`. -/
theorem nodeLit1317_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1317)
      (fun v ↦ residualKernel.profStage1 v 1317) 1317 nodeLit1317 = true := by
  decide +kernel

/-- The packed pairings at the node `1318`. -/
def nodeLit1318 : ℕ := precomputed% 26775 0x619f4362e22f460a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1318)
    (fun v ↦ residualKernel.profStage1 v 1318) 1318)

/-- The check of the node `1318`. -/
theorem nodeLit1318_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1318)
      (fun v ↦ residualKernel.profStage1 v 1318) 1318 nodeLit1318 = true := by
  decide +kernel

/-- The packed pairings at the node `1319`. -/
def nodeLit1319 : ℕ := precomputed% 26775 0x438e7221ccf78ff3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1319)
    (fun v ↦ residualKernel.profStage1 v 1319) 1319)

/-- The check of the node `1319`. -/
theorem nodeLit1319_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1319)
      (fun v ↦ residualKernel.profStage1 v 1319) 1319 nodeLit1319 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
