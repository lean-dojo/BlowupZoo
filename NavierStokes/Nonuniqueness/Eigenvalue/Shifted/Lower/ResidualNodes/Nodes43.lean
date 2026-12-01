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
# The residual pairings of the lower family at the nodes 1290 to 1319

For every node `j` of this range, `nodeLit1290` to `nodeLit1319` store the packed pairings of the 25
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

/-- The packed pairings at the node `1290`. -/
def nodeLit1290 : ℕ := precomputed% 26775 0x6d0fed01e8a9a2bd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1290)
    (fun v ↦ residualKernel.profStage1 v 1290) 1290)

/-- The check of the node `1290`. -/
theorem nodeLit1290_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1290)
      (fun v ↦ residualKernel.profStage1 v 1290) 1290 nodeLit1290 = true := by
  decide +kernel

/-- The packed pairings at the node `1291`. -/
def nodeLit1291 : ℕ := precomputed% 26775 0xe6a8aca82a33d304
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1291)
    (fun v ↦ residualKernel.profStage1 v 1291) 1291)

/-- The check of the node `1291`. -/
theorem nodeLit1291_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1291)
      (fun v ↦ residualKernel.profStage1 v 1291) 1291 nodeLit1291 = true := by
  decide +kernel

/-- The packed pairings at the node `1292`. -/
def nodeLit1292 : ℕ := precomputed% 26775 0x0f7e0d459b0905bb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1292)
    (fun v ↦ residualKernel.profStage1 v 1292) 1292)

/-- The check of the node `1292`. -/
theorem nodeLit1292_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1292)
      (fun v ↦ residualKernel.profStage1 v 1292) 1292 nodeLit1292 = true := by
  decide +kernel

/-- The packed pairings at the node `1293`. -/
def nodeLit1293 : ℕ := precomputed% 26775 0xbde3341be87de19f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1293)
    (fun v ↦ residualKernel.profStage1 v 1293) 1293)

/-- The check of the node `1293`. -/
theorem nodeLit1293_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1293)
      (fun v ↦ residualKernel.profStage1 v 1293) 1293 nodeLit1293 = true := by
  decide +kernel

/-- The packed pairings at the node `1294`. -/
def nodeLit1294 : ℕ := precomputed% 26775 0xda53674ed28cc396
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1294)
    (fun v ↦ residualKernel.profStage1 v 1294) 1294)

/-- The check of the node `1294`. -/
theorem nodeLit1294_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1294)
      (fun v ↦ residualKernel.profStage1 v 1294) 1294 nodeLit1294 = true := by
  decide +kernel

/-- The packed pairings at the node `1295`. -/
def nodeLit1295 : ℕ := precomputed% 26775 0xc2a97dea5a7d394c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1295)
    (fun v ↦ residualKernel.profStage1 v 1295) 1295)

/-- The check of the node `1295`. -/
theorem nodeLit1295_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1295)
      (fun v ↦ residualKernel.profStage1 v 1295) 1295 nodeLit1295 = true := by
  decide +kernel

/-- The packed pairings at the node `1296`. -/
def nodeLit1296 : ℕ := precomputed% 26775 0x3dd64d6cf6ede972
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1296)
    (fun v ↦ residualKernel.profStage1 v 1296) 1296)

/-- The check of the node `1296`. -/
theorem nodeLit1296_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1296)
      (fun v ↦ residualKernel.profStage1 v 1296) 1296 nodeLit1296 = true := by
  decide +kernel

/-- The packed pairings at the node `1297`. -/
def nodeLit1297 : ℕ := precomputed% 26775 0xc14df5737078ee3c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1297)
    (fun v ↦ residualKernel.profStage1 v 1297) 1297)

/-- The check of the node `1297`. -/
theorem nodeLit1297_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1297)
      (fun v ↦ residualKernel.profStage1 v 1297) 1297 nodeLit1297 = true := by
  decide +kernel

/-- The packed pairings at the node `1298`. -/
def nodeLit1298 : ℕ := precomputed% 26775 0x29eb6a39e06679b9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1298)
    (fun v ↦ residualKernel.profStage1 v 1298) 1298)

/-- The check of the node `1298`. -/
theorem nodeLit1298_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1298)
      (fun v ↦ residualKernel.profStage1 v 1298) 1298 nodeLit1298 = true := by
  decide +kernel

/-- The packed pairings at the node `1299`. -/
def nodeLit1299 : ℕ := precomputed% 26775 0x50ddeca19cd5b4da
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1299)
    (fun v ↦ residualKernel.profStage1 v 1299) 1299)

/-- The check of the node `1299`. -/
theorem nodeLit1299_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1299)
      (fun v ↦ residualKernel.profStage1 v 1299) 1299 nodeLit1299 = true := by
  decide +kernel

/-- The packed pairings at the node `1300`. -/
def nodeLit1300 : ℕ := precomputed% 26775 0x7e28142c32503276
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1300)
    (fun v ↦ residualKernel.profStage1 v 1300) 1300)

/-- The check of the node `1300`. -/
theorem nodeLit1300_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1300)
      (fun v ↦ residualKernel.profStage1 v 1300) 1300 nodeLit1300 = true := by
  decide +kernel

/-- The packed pairings at the node `1301`. -/
def nodeLit1301 : ℕ := precomputed% 26775 0xb10af355def00479
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1301)
    (fun v ↦ residualKernel.profStage1 v 1301) 1301)

/-- The check of the node `1301`. -/
theorem nodeLit1301_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1301)
      (fun v ↦ residualKernel.profStage1 v 1301) 1301 nodeLit1301 = true := by
  decide +kernel

/-- The packed pairings at the node `1302`. -/
def nodeLit1302 : ℕ := precomputed% 26775 0xbd222a8862b961c4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1302)
    (fun v ↦ residualKernel.profStage1 v 1302) 1302)

/-- The check of the node `1302`. -/
theorem nodeLit1302_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1302)
      (fun v ↦ residualKernel.profStage1 v 1302) 1302 nodeLit1302 = true := by
  decide +kernel

/-- The packed pairings at the node `1303`. -/
def nodeLit1303 : ℕ := precomputed% 26775 0x779f1f41622ee120
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1303)
    (fun v ↦ residualKernel.profStage1 v 1303) 1303)

/-- The check of the node `1303`. -/
theorem nodeLit1303_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1303)
      (fun v ↦ residualKernel.profStage1 v 1303) 1303 nodeLit1303 = true := by
  decide +kernel

/-- The packed pairings at the node `1304`. -/
def nodeLit1304 : ℕ := precomputed% 26775 0xf19b8761f7cb7d72
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1304)
    (fun v ↦ residualKernel.profStage1 v 1304) 1304)

/-- The check of the node `1304`. -/
theorem nodeLit1304_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1304)
      (fun v ↦ residualKernel.profStage1 v 1304) 1304 nodeLit1304 = true := by
  decide +kernel

/-- The packed pairings at the node `1305`. -/
def nodeLit1305 : ℕ := precomputed% 26775 0xdc0029790bd5f813
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1305)
    (fun v ↦ residualKernel.profStage1 v 1305) 1305)

/-- The check of the node `1305`. -/
theorem nodeLit1305_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1305)
      (fun v ↦ residualKernel.profStage1 v 1305) 1305 nodeLit1305 = true := by
  decide +kernel

/-- The packed pairings at the node `1306`. -/
def nodeLit1306 : ℕ := precomputed% 26775 0xdb9e76103b5c6f2e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1306)
    (fun v ↦ residualKernel.profStage1 v 1306) 1306)

/-- The check of the node `1306`. -/
theorem nodeLit1306_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1306)
      (fun v ↦ residualKernel.profStage1 v 1306) 1306 nodeLit1306 = true := by
  decide +kernel

/-- The packed pairings at the node `1307`. -/
def nodeLit1307 : ℕ := precomputed% 26775 0xe2249861e6230ca7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1307)
    (fun v ↦ residualKernel.profStage1 v 1307) 1307)

/-- The check of the node `1307`. -/
theorem nodeLit1307_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1307)
      (fun v ↦ residualKernel.profStage1 v 1307) 1307 nodeLit1307 = true := by
  decide +kernel

/-- The packed pairings at the node `1308`. -/
def nodeLit1308 : ℕ := precomputed% 26775 0x4d50f79cb0aacbcd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1308)
    (fun v ↦ residualKernel.profStage1 v 1308) 1308)

/-- The check of the node `1308`. -/
theorem nodeLit1308_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1308)
      (fun v ↦ residualKernel.profStage1 v 1308) 1308 nodeLit1308 = true := by
  decide +kernel

/-- The packed pairings at the node `1309`. -/
def nodeLit1309 : ℕ := precomputed% 26775 0xbc34f0148dd9c690
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1309)
    (fun v ↦ residualKernel.profStage1 v 1309) 1309)

/-- The check of the node `1309`. -/
theorem nodeLit1309_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1309)
      (fun v ↦ residualKernel.profStage1 v 1309) 1309 nodeLit1309 = true := by
  decide +kernel

/-- The packed pairings at the node `1310`. -/
def nodeLit1310 : ℕ := precomputed% 26775 0x438fbf74b30f3184
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1310)
    (fun v ↦ residualKernel.profStage1 v 1310) 1310)

/-- The check of the node `1310`. -/
theorem nodeLit1310_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1310)
      (fun v ↦ residualKernel.profStage1 v 1310) 1310 nodeLit1310 = true := by
  decide +kernel

/-- The packed pairings at the node `1311`. -/
def nodeLit1311 : ℕ := precomputed% 26775 0x86184ecf351e020a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1311)
    (fun v ↦ residualKernel.profStage1 v 1311) 1311)

/-- The check of the node `1311`. -/
theorem nodeLit1311_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1311)
      (fun v ↦ residualKernel.profStage1 v 1311) 1311 nodeLit1311 = true := by
  decide +kernel

/-- The packed pairings at the node `1312`. -/
def nodeLit1312 : ℕ := precomputed% 26775 0x19e06eb146a9b1fe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1312)
    (fun v ↦ residualKernel.profStage1 v 1312) 1312)

/-- The check of the node `1312`. -/
theorem nodeLit1312_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1312)
      (fun v ↦ residualKernel.profStage1 v 1312) 1312 nodeLit1312 = true := by
  decide +kernel

/-- The packed pairings at the node `1313`. -/
def nodeLit1313 : ℕ := precomputed% 26775 0xe2c0e58ca9c9437b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1313)
    (fun v ↦ residualKernel.profStage1 v 1313) 1313)

/-- The check of the node `1313`. -/
theorem nodeLit1313_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1313)
      (fun v ↦ residualKernel.profStage1 v 1313) 1313 nodeLit1313 = true := by
  decide +kernel

/-- The packed pairings at the node `1314`. -/
def nodeLit1314 : ℕ := precomputed% 26775 0x39c1899feb82ae04
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1314)
    (fun v ↦ residualKernel.profStage1 v 1314) 1314)

/-- The check of the node `1314`. -/
theorem nodeLit1314_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1314)
      (fun v ↦ residualKernel.profStage1 v 1314) 1314 nodeLit1314 = true := by
  decide +kernel

/-- The packed pairings at the node `1315`. -/
def nodeLit1315 : ℕ := precomputed% 26775 0x5989f03781461946
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1315)
    (fun v ↦ residualKernel.profStage1 v 1315) 1315)

/-- The check of the node `1315`. -/
theorem nodeLit1315_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1315)
      (fun v ↦ residualKernel.profStage1 v 1315) 1315 nodeLit1315 = true := by
  decide +kernel

/-- The packed pairings at the node `1316`. -/
def nodeLit1316 : ℕ := precomputed% 26775 0x23225fc3724d5e74
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1316)
    (fun v ↦ residualKernel.profStage1 v 1316) 1316)

/-- The check of the node `1316`. -/
theorem nodeLit1316_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1316)
      (fun v ↦ residualKernel.profStage1 v 1316) 1316 nodeLit1316 = true := by
  decide +kernel

/-- The packed pairings at the node `1317`. -/
def nodeLit1317 : ℕ := precomputed% 26775 0xb4907e41a3f40186
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1317)
    (fun v ↦ residualKernel.profStage1 v 1317) 1317)

/-- The check of the node `1317`. -/
theorem nodeLit1317_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1317)
      (fun v ↦ residualKernel.profStage1 v 1317) 1317 nodeLit1317 = true := by
  decide +kernel

/-- The packed pairings at the node `1318`. -/
def nodeLit1318 : ℕ := precomputed% 26775 0x69fb66e8920768d2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1318)
    (fun v ↦ residualKernel.profStage1 v 1318) 1318)

/-- The check of the node `1318`. -/
theorem nodeLit1318_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1318)
      (fun v ↦ residualKernel.profStage1 v 1318) 1318 nodeLit1318 = true := by
  decide +kernel

/-- The packed pairings at the node `1319`. -/
def nodeLit1319 : ℕ := precomputed% 26775 0xed3b207e6e18b44b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1319)
    (fun v ↦ residualKernel.profStage1 v 1319) 1319)

/-- The check of the node `1319`. -/
theorem nodeLit1319_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1319)
      (fun v ↦ residualKernel.profStage1 v 1319) 1319 nodeLit1319 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
