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
# The residual pairings of the upper family at the nodes 1320 to 1349

For every node `j` of this range, `nodeLit1320` to `nodeLit1349` store the packed pairings of the 25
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

/-- The packed pairings at the node `1320`. -/
def nodeLit1320 : ℕ := precomputed% 26775 0xd62540538e2719b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1320)
    (fun v ↦ residualKernel.profStage1 v 1320) 1320)

/-- The check of the node `1320`. -/
theorem nodeLit1320_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1320)
      (fun v ↦ residualKernel.profStage1 v 1320) 1320 nodeLit1320 = true := by
  decide +kernel

/-- The packed pairings at the node `1321`. -/
def nodeLit1321 : ℕ := precomputed% 26775 0xdfc253f92276a519
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1321)
    (fun v ↦ residualKernel.profStage1 v 1321) 1321)

/-- The check of the node `1321`. -/
theorem nodeLit1321_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1321)
      (fun v ↦ residualKernel.profStage1 v 1321) 1321 nodeLit1321 = true := by
  decide +kernel

/-- The packed pairings at the node `1322`. -/
def nodeLit1322 : ℕ := precomputed% 26775 0x7775329ebd527469
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1322)
    (fun v ↦ residualKernel.profStage1 v 1322) 1322)

/-- The check of the node `1322`. -/
theorem nodeLit1322_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1322)
      (fun v ↦ residualKernel.profStage1 v 1322) 1322 nodeLit1322 = true := by
  decide +kernel

/-- The packed pairings at the node `1323`. -/
def nodeLit1323 : ℕ := precomputed% 26775 0x79b9925505f4316c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1323)
    (fun v ↦ residualKernel.profStage1 v 1323) 1323)

/-- The check of the node `1323`. -/
theorem nodeLit1323_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1323)
      (fun v ↦ residualKernel.profStage1 v 1323) 1323 nodeLit1323 = true := by
  decide +kernel

/-- The packed pairings at the node `1324`. -/
def nodeLit1324 : ℕ := precomputed% 26775 0xee8dc64d271b4b8d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1324)
    (fun v ↦ residualKernel.profStage1 v 1324) 1324)

/-- The check of the node `1324`. -/
theorem nodeLit1324_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1324)
      (fun v ↦ residualKernel.profStage1 v 1324) 1324 nodeLit1324 = true := by
  decide +kernel

/-- The packed pairings at the node `1325`. -/
def nodeLit1325 : ℕ := precomputed% 26775 0xb249475e8d761414
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1325)
    (fun v ↦ residualKernel.profStage1 v 1325) 1325)

/-- The check of the node `1325`. -/
theorem nodeLit1325_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1325)
      (fun v ↦ residualKernel.profStage1 v 1325) 1325 nodeLit1325 = true := by
  decide +kernel

/-- The packed pairings at the node `1326`. -/
def nodeLit1326 : ℕ := precomputed% 26775 0xebd101b2f8874be1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1326)
    (fun v ↦ residualKernel.profStage1 v 1326) 1326)

/-- The check of the node `1326`. -/
theorem nodeLit1326_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1326)
      (fun v ↦ residualKernel.profStage1 v 1326) 1326 nodeLit1326 = true := by
  decide +kernel

/-- The packed pairings at the node `1327`. -/
def nodeLit1327 : ℕ := precomputed% 26775 0x2dd07a81501545b2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1327)
    (fun v ↦ residualKernel.profStage1 v 1327) 1327)

/-- The check of the node `1327`. -/
theorem nodeLit1327_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1327)
      (fun v ↦ residualKernel.profStage1 v 1327) 1327 nodeLit1327 = true := by
  decide +kernel

/-- The packed pairings at the node `1328`. -/
def nodeLit1328 : ℕ := precomputed% 26775 0xac3448d0f209a4de
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1328)
    (fun v ↦ residualKernel.profStage1 v 1328) 1328)

/-- The check of the node `1328`. -/
theorem nodeLit1328_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1328)
      (fun v ↦ residualKernel.profStage1 v 1328) 1328 nodeLit1328 = true := by
  decide +kernel

/-- The packed pairings at the node `1329`. -/
def nodeLit1329 : ℕ := precomputed% 26775 0x5b6e37347f3f209c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1329)
    (fun v ↦ residualKernel.profStage1 v 1329) 1329)

/-- The check of the node `1329`. -/
theorem nodeLit1329_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1329)
      (fun v ↦ residualKernel.profStage1 v 1329) 1329 nodeLit1329 = true := by
  decide +kernel

/-- The packed pairings at the node `1330`. -/
def nodeLit1330 : ℕ := precomputed% 26775 0x75b24d04f5645623
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1330)
    (fun v ↦ residualKernel.profStage1 v 1330) 1330)

/-- The check of the node `1330`. -/
theorem nodeLit1330_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1330)
      (fun v ↦ residualKernel.profStage1 v 1330) 1330 nodeLit1330 = true := by
  decide +kernel

/-- The packed pairings at the node `1331`. -/
def nodeLit1331 : ℕ := precomputed% 26775 0x10178a6d05127b31
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1331)
    (fun v ↦ residualKernel.profStage1 v 1331) 1331)

/-- The check of the node `1331`. -/
theorem nodeLit1331_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1331)
      (fun v ↦ residualKernel.profStage1 v 1331) 1331 nodeLit1331 = true := by
  decide +kernel

/-- The packed pairings at the node `1332`. -/
def nodeLit1332 : ℕ := precomputed% 26775 0x1cf0787fa8a9ebda
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1332)
    (fun v ↦ residualKernel.profStage1 v 1332) 1332)

/-- The check of the node `1332`. -/
theorem nodeLit1332_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1332)
      (fun v ↦ residualKernel.profStage1 v 1332) 1332 nodeLit1332 = true := by
  decide +kernel

/-- The packed pairings at the node `1333`. -/
def nodeLit1333 : ℕ := precomputed% 26775 0xa296f719c13231b9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1333)
    (fun v ↦ residualKernel.profStage1 v 1333) 1333)

/-- The check of the node `1333`. -/
theorem nodeLit1333_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1333)
      (fun v ↦ residualKernel.profStage1 v 1333) 1333 nodeLit1333 = true := by
  decide +kernel

/-- The packed pairings at the node `1334`. -/
def nodeLit1334 : ℕ := precomputed% 26775 0xd339d91db7d36dd9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1334)
    (fun v ↦ residualKernel.profStage1 v 1334) 1334)

/-- The check of the node `1334`. -/
theorem nodeLit1334_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1334)
      (fun v ↦ residualKernel.profStage1 v 1334) 1334 nodeLit1334 = true := by
  decide +kernel

/-- The packed pairings at the node `1335`. -/
def nodeLit1335 : ℕ := precomputed% 26775 0xd3011a3220462599
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1335)
    (fun v ↦ residualKernel.profStage1 v 1335) 1335)

/-- The check of the node `1335`. -/
theorem nodeLit1335_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1335)
      (fun v ↦ residualKernel.profStage1 v 1335) 1335 nodeLit1335 = true := by
  decide +kernel

/-- The packed pairings at the node `1336`. -/
def nodeLit1336 : ℕ := precomputed% 26775 0x782d249226d1439f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1336)
    (fun v ↦ residualKernel.profStage1 v 1336) 1336)

/-- The check of the node `1336`. -/
theorem nodeLit1336_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1336)
      (fun v ↦ residualKernel.profStage1 v 1336) 1336 nodeLit1336 = true := by
  decide +kernel

/-- The packed pairings at the node `1337`. -/
def nodeLit1337 : ℕ := precomputed% 26775 0x8b37cafa74021637
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1337)
    (fun v ↦ residualKernel.profStage1 v 1337) 1337)

/-- The check of the node `1337`. -/
theorem nodeLit1337_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1337)
      (fun v ↦ residualKernel.profStage1 v 1337) 1337 nodeLit1337 = true := by
  decide +kernel

/-- The packed pairings at the node `1338`. -/
def nodeLit1338 : ℕ := precomputed% 26775 0xfd4bde141c2c1948
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1338)
    (fun v ↦ residualKernel.profStage1 v 1338) 1338)

/-- The check of the node `1338`. -/
theorem nodeLit1338_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1338)
      (fun v ↦ residualKernel.profStage1 v 1338) 1338 nodeLit1338 = true := by
  decide +kernel

/-- The packed pairings at the node `1339`. -/
def nodeLit1339 : ℕ := precomputed% 26775 0x94ef1971e46c2197
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1339)
    (fun v ↦ residualKernel.profStage1 v 1339) 1339)

/-- The check of the node `1339`. -/
theorem nodeLit1339_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1339)
      (fun v ↦ residualKernel.profStage1 v 1339) 1339 nodeLit1339 = true := by
  decide +kernel

/-- The packed pairings at the node `1340`. -/
def nodeLit1340 : ℕ := precomputed% 26775 0x937d23d527f54998
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1340)
    (fun v ↦ residualKernel.profStage1 v 1340) 1340)

/-- The check of the node `1340`. -/
theorem nodeLit1340_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1340)
      (fun v ↦ residualKernel.profStage1 v 1340) 1340 nodeLit1340 = true := by
  decide +kernel

/-- The packed pairings at the node `1341`. -/
def nodeLit1341 : ℕ := precomputed% 26775 0x71270aa895c92c80
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1341)
    (fun v ↦ residualKernel.profStage1 v 1341) 1341)

/-- The check of the node `1341`. -/
theorem nodeLit1341_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1341)
      (fun v ↦ residualKernel.profStage1 v 1341) 1341 nodeLit1341 = true := by
  decide +kernel

/-- The packed pairings at the node `1342`. -/
def nodeLit1342 : ℕ := precomputed% 26775 0x6bd1ab4df454712c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1342)
    (fun v ↦ residualKernel.profStage1 v 1342) 1342)

/-- The check of the node `1342`. -/
theorem nodeLit1342_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1342)
      (fun v ↦ residualKernel.profStage1 v 1342) 1342 nodeLit1342 = true := by
  decide +kernel

/-- The packed pairings at the node `1343`. -/
def nodeLit1343 : ℕ := precomputed% 26775 0xbae8a4ae38b15a35
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1343)
    (fun v ↦ residualKernel.profStage1 v 1343) 1343)

/-- The check of the node `1343`. -/
theorem nodeLit1343_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1343)
      (fun v ↦ residualKernel.profStage1 v 1343) 1343 nodeLit1343 = true := by
  decide +kernel

/-- The packed pairings at the node `1344`. -/
def nodeLit1344 : ℕ := precomputed% 26775 0x69d080400be3e583
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1344)
    (fun v ↦ residualKernel.profStage1 v 1344) 1344)

/-- The check of the node `1344`. -/
theorem nodeLit1344_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1344)
      (fun v ↦ residualKernel.profStage1 v 1344) 1344 nodeLit1344 = true := by
  decide +kernel

/-- The packed pairings at the node `1345`. -/
def nodeLit1345 : ℕ := precomputed% 26775 0xf1cbc9003d6e4a3c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1345)
    (fun v ↦ residualKernel.profStage1 v 1345) 1345)

/-- The check of the node `1345`. -/
theorem nodeLit1345_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1345)
      (fun v ↦ residualKernel.profStage1 v 1345) 1345 nodeLit1345 = true := by
  decide +kernel

/-- The packed pairings at the node `1346`. -/
def nodeLit1346 : ℕ := precomputed% 26775 0x8122163a220e5298
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1346)
    (fun v ↦ residualKernel.profStage1 v 1346) 1346)

/-- The check of the node `1346`. -/
theorem nodeLit1346_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1346)
      (fun v ↦ residualKernel.profStage1 v 1346) 1346 nodeLit1346 = true := by
  decide +kernel

/-- The packed pairings at the node `1347`. -/
def nodeLit1347 : ℕ := precomputed% 26775 0x9ea01456ca422b58
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1347)
    (fun v ↦ residualKernel.profStage1 v 1347) 1347)

/-- The check of the node `1347`. -/
theorem nodeLit1347_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1347)
      (fun v ↦ residualKernel.profStage1 v 1347) 1347 nodeLit1347 = true := by
  decide +kernel

/-- The packed pairings at the node `1348`. -/
def nodeLit1348 : ℕ := precomputed% 26775 0xc303ba47033e106f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1348)
    (fun v ↦ residualKernel.profStage1 v 1348) 1348)

/-- The check of the node `1348`. -/
theorem nodeLit1348_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1348)
      (fun v ↦ residualKernel.profStage1 v 1348) 1348 nodeLit1348 = true := by
  decide +kernel

/-- The packed pairings at the node `1349`. -/
def nodeLit1349 : ℕ := precomputed% 26775 0x11169bb9e7dc419b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1349)
    (fun v ↦ residualKernel.profStage1 v 1349) 1349)

/-- The check of the node `1349`. -/
theorem nodeLit1349_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1349)
      (fun v ↦ residualKernel.profStage1 v 1349) 1349 nodeLit1349 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
