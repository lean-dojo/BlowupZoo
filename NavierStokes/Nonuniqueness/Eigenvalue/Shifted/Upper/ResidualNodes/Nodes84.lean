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
# The residual pairings of the upper family at the nodes 1260 to 1274

For every node `j` of this range, `nodeLit1260` to `nodeLit1274` store the packed pairings of the 25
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

/-- The packed pairings at the node `1260`. -/
def nodeLit1260 : ℕ := precomputed% 26775 0x056cfca3f6b29f48
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1260)
    (fun v ↦ residualKernel.profStage1 v 1260) 1260)

/-- The check of the node `1260`. -/
theorem nodeLit1260_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1260)
      (fun v ↦ residualKernel.profStage1 v 1260) 1260 nodeLit1260 = true := by
  decide +kernel

/-- The packed pairings at the node `1261`. -/
def nodeLit1261 : ℕ := precomputed% 26775 0x045efd6dbdbc35a0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1261)
    (fun v ↦ residualKernel.profStage1 v 1261) 1261)

/-- The check of the node `1261`. -/
theorem nodeLit1261_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1261)
      (fun v ↦ residualKernel.profStage1 v 1261) 1261 nodeLit1261 = true := by
  decide +kernel

/-- The packed pairings at the node `1262`. -/
def nodeLit1262 : ℕ := precomputed% 26775 0xdd51aedcc6cb580a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1262)
    (fun v ↦ residualKernel.profStage1 v 1262) 1262)

/-- The check of the node `1262`. -/
theorem nodeLit1262_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1262)
      (fun v ↦ residualKernel.profStage1 v 1262) 1262 nodeLit1262 = true := by
  decide +kernel

/-- The packed pairings at the node `1263`. -/
def nodeLit1263 : ℕ := precomputed% 26775 0x6895d7b6399cd2c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1263)
    (fun v ↦ residualKernel.profStage1 v 1263) 1263)

/-- The check of the node `1263`. -/
theorem nodeLit1263_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1263)
      (fun v ↦ residualKernel.profStage1 v 1263) 1263 nodeLit1263 = true := by
  decide +kernel

/-- The packed pairings at the node `1264`. -/
def nodeLit1264 : ℕ := precomputed% 26775 0xfa44f8ea4ac874b1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1264)
    (fun v ↦ residualKernel.profStage1 v 1264) 1264)

/-- The check of the node `1264`. -/
theorem nodeLit1264_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1264)
      (fun v ↦ residualKernel.profStage1 v 1264) 1264 nodeLit1264 = true := by
  decide +kernel

/-- The packed pairings at the node `1265`. -/
def nodeLit1265 : ℕ := precomputed% 26775 0xfcb05ca307112ee3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1265)
    (fun v ↦ residualKernel.profStage1 v 1265) 1265)

/-- The check of the node `1265`. -/
theorem nodeLit1265_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1265)
      (fun v ↦ residualKernel.profStage1 v 1265) 1265 nodeLit1265 = true := by
  decide +kernel

/-- The packed pairings at the node `1266`. -/
def nodeLit1266 : ℕ := precomputed% 26775 0x08d0996bcbac5cbb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1266)
    (fun v ↦ residualKernel.profStage1 v 1266) 1266)

/-- The check of the node `1266`. -/
theorem nodeLit1266_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1266)
      (fun v ↦ residualKernel.profStage1 v 1266) 1266 nodeLit1266 = true := by
  decide +kernel

/-- The packed pairings at the node `1267`. -/
def nodeLit1267 : ℕ := precomputed% 26775 0x7f78ca9a8444074d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1267)
    (fun v ↦ residualKernel.profStage1 v 1267) 1267)

/-- The check of the node `1267`. -/
theorem nodeLit1267_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1267)
      (fun v ↦ residualKernel.profStage1 v 1267) 1267 nodeLit1267 = true := by
  decide +kernel

/-- The packed pairings at the node `1268`. -/
def nodeLit1268 : ℕ := precomputed% 26775 0x07b499cd7269b065
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1268)
    (fun v ↦ residualKernel.profStage1 v 1268) 1268)

/-- The check of the node `1268`. -/
theorem nodeLit1268_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1268)
      (fun v ↦ residualKernel.profStage1 v 1268) 1268 nodeLit1268 = true := by
  decide +kernel

/-- The packed pairings at the node `1269`. -/
def nodeLit1269 : ℕ := precomputed% 26775 0xeacafad7b012055c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1269)
    (fun v ↦ residualKernel.profStage1 v 1269) 1269)

/-- The check of the node `1269`. -/
theorem nodeLit1269_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1269)
      (fun v ↦ residualKernel.profStage1 v 1269) 1269 nodeLit1269 = true := by
  decide +kernel

/-- The packed pairings at the node `1270`. -/
def nodeLit1270 : ℕ := precomputed% 26775 0xbd7993438e788793
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1270)
    (fun v ↦ residualKernel.profStage1 v 1270) 1270)

/-- The check of the node `1270`. -/
theorem nodeLit1270_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1270)
      (fun v ↦ residualKernel.profStage1 v 1270) 1270 nodeLit1270 = true := by
  decide +kernel

/-- The packed pairings at the node `1271`. -/
def nodeLit1271 : ℕ := precomputed% 26775 0xa6027b21e76d2c73
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1271)
    (fun v ↦ residualKernel.profStage1 v 1271) 1271)

/-- The check of the node `1271`. -/
theorem nodeLit1271_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1271)
      (fun v ↦ residualKernel.profStage1 v 1271) 1271 nodeLit1271 = true := by
  decide +kernel

/-- The packed pairings at the node `1272`. -/
def nodeLit1272 : ℕ := precomputed% 26775 0x80c3be2b3658a552
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1272)
    (fun v ↦ residualKernel.profStage1 v 1272) 1272)

/-- The check of the node `1272`. -/
theorem nodeLit1272_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1272)
      (fun v ↦ residualKernel.profStage1 v 1272) 1272 nodeLit1272 = true := by
  decide +kernel

/-- The packed pairings at the node `1273`. -/
def nodeLit1273 : ℕ := precomputed% 26775 0x9aff988bceac012c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1273)
    (fun v ↦ residualKernel.profStage1 v 1273) 1273)

/-- The check of the node `1273`. -/
theorem nodeLit1273_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1273)
      (fun v ↦ residualKernel.profStage1 v 1273) 1273 nodeLit1273 = true := by
  decide +kernel

/-- The packed pairings at the node `1274`. -/
def nodeLit1274 : ℕ := precomputed% 26775 0x293e29e80e7bf5ce
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1274)
    (fun v ↦ residualKernel.profStage1 v 1274) 1274)

/-- The check of the node `1274`. -/
theorem nodeLit1274_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1274)
      (fun v ↦ residualKernel.profStage1 v 1274) 1274 nodeLit1274 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
