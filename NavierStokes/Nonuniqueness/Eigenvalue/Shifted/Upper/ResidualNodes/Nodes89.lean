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
# The residual pairings of the upper family at the nodes 1335 to 1349

For every node `j` of this range, `nodeLit1335` to `nodeLit1349` store the packed pairings of the 25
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
