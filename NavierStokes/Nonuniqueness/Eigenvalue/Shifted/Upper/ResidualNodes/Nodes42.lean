/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the upper family at the nodes 1260 to 1289

For every node `j` of this range, `nodeLit1260` to `nodeLit1289` store the packed pairings of the 25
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

/-- The packed pairings at the node `1275`. -/
def nodeLit1275 : ℕ := precomputed% 26775 0x5420841d0c513e7a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1275)
    (fun v ↦ residualKernel.profStage1 v 1275) 1275)

/-- The check of the node `1275`. -/
theorem nodeLit1275_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1275)
      (fun v ↦ residualKernel.profStage1 v 1275) 1275 nodeLit1275 = true := by
  decide +kernel

/-- The packed pairings at the node `1276`. -/
def nodeLit1276 : ℕ := precomputed% 26775 0x7a1f7e14328838d5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1276)
    (fun v ↦ residualKernel.profStage1 v 1276) 1276)

/-- The check of the node `1276`. -/
theorem nodeLit1276_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1276)
      (fun v ↦ residualKernel.profStage1 v 1276) 1276 nodeLit1276 = true := by
  decide +kernel

/-- The packed pairings at the node `1277`. -/
def nodeLit1277 : ℕ := precomputed% 26775 0x2ca75578b3b01d86
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1277)
    (fun v ↦ residualKernel.profStage1 v 1277) 1277)

/-- The check of the node `1277`. -/
theorem nodeLit1277_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1277)
      (fun v ↦ residualKernel.profStage1 v 1277) 1277 nodeLit1277 = true := by
  decide +kernel

/-- The packed pairings at the node `1278`. -/
def nodeLit1278 : ℕ := precomputed% 26775 0x5d859db47df7d6a5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1278)
    (fun v ↦ residualKernel.profStage1 v 1278) 1278)

/-- The check of the node `1278`. -/
theorem nodeLit1278_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1278)
      (fun v ↦ residualKernel.profStage1 v 1278) 1278 nodeLit1278 = true := by
  decide +kernel

/-- The packed pairings at the node `1279`. -/
def nodeLit1279 : ℕ := precomputed% 26775 0x9eee260c40af138e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1279)
    (fun v ↦ residualKernel.profStage1 v 1279) 1279)

/-- The check of the node `1279`. -/
theorem nodeLit1279_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1279)
      (fun v ↦ residualKernel.profStage1 v 1279) 1279 nodeLit1279 = true := by
  decide +kernel

/-- The packed pairings at the node `1280`. -/
def nodeLit1280 : ℕ := precomputed% 26775 0xcd039ac99941b16a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1280)
    (fun v ↦ residualKernel.profStage1 v 1280) 1280)

/-- The check of the node `1280`. -/
theorem nodeLit1280_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1280)
      (fun v ↦ residualKernel.profStage1 v 1280) 1280 nodeLit1280 = true := by
  decide +kernel

/-- The packed pairings at the node `1281`. -/
def nodeLit1281 : ℕ := precomputed% 26775 0x59f6178419d5150a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1281)
    (fun v ↦ residualKernel.profStage1 v 1281) 1281)

/-- The check of the node `1281`. -/
theorem nodeLit1281_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1281)
      (fun v ↦ residualKernel.profStage1 v 1281) 1281 nodeLit1281 = true := by
  decide +kernel

/-- The packed pairings at the node `1282`. -/
def nodeLit1282 : ℕ := precomputed% 26775 0xb66afe6809737931
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1282)
    (fun v ↦ residualKernel.profStage1 v 1282) 1282)

/-- The check of the node `1282`. -/
theorem nodeLit1282_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1282)
      (fun v ↦ residualKernel.profStage1 v 1282) 1282 nodeLit1282 = true := by
  decide +kernel

/-- The packed pairings at the node `1283`. -/
def nodeLit1283 : ℕ := precomputed% 26775 0xff207fb32b97faea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1283)
    (fun v ↦ residualKernel.profStage1 v 1283) 1283)

/-- The check of the node `1283`. -/
theorem nodeLit1283_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1283)
      (fun v ↦ residualKernel.profStage1 v 1283) 1283 nodeLit1283 = true := by
  decide +kernel

/-- The packed pairings at the node `1284`. -/
def nodeLit1284 : ℕ := precomputed% 26775 0xd4f7a6d9524cd4b4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1284)
    (fun v ↦ residualKernel.profStage1 v 1284) 1284)

/-- The check of the node `1284`. -/
theorem nodeLit1284_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1284)
      (fun v ↦ residualKernel.profStage1 v 1284) 1284 nodeLit1284 = true := by
  decide +kernel

/-- The packed pairings at the node `1285`. -/
def nodeLit1285 : ℕ := precomputed% 26775 0x3fc60ac59bb9b555
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1285)
    (fun v ↦ residualKernel.profStage1 v 1285) 1285)

/-- The check of the node `1285`. -/
theorem nodeLit1285_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1285)
      (fun v ↦ residualKernel.profStage1 v 1285) 1285 nodeLit1285 = true := by
  decide +kernel

/-- The packed pairings at the node `1286`. -/
def nodeLit1286 : ℕ := precomputed% 26775 0xa9d8ef55611a3d24
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1286)
    (fun v ↦ residualKernel.profStage1 v 1286) 1286)

/-- The check of the node `1286`. -/
theorem nodeLit1286_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1286)
      (fun v ↦ residualKernel.profStage1 v 1286) 1286 nodeLit1286 = true := by
  decide +kernel

/-- The packed pairings at the node `1287`. -/
def nodeLit1287 : ℕ := precomputed% 26775 0x5af71eb9303e6396
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1287)
    (fun v ↦ residualKernel.profStage1 v 1287) 1287)

/-- The check of the node `1287`. -/
theorem nodeLit1287_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1287)
      (fun v ↦ residualKernel.profStage1 v 1287) 1287 nodeLit1287 = true := by
  decide +kernel

/-- The packed pairings at the node `1288`. -/
def nodeLit1288 : ℕ := precomputed% 26775 0xb43173f4937c4354
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1288)
    (fun v ↦ residualKernel.profStage1 v 1288) 1288)

/-- The check of the node `1288`. -/
theorem nodeLit1288_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1288)
      (fun v ↦ residualKernel.profStage1 v 1288) 1288 nodeLit1288 = true := by
  decide +kernel

/-- The packed pairings at the node `1289`. -/
def nodeLit1289 : ℕ := precomputed% 26775 0xfb4a5e6f5bf29b03
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1289)
    (fun v ↦ residualKernel.profStage1 v 1289) 1289)

/-- The check of the node `1289`. -/
theorem nodeLit1289_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1289)
      (fun v ↦ residualKernel.profStage1 v 1289) 1289 nodeLit1289 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
