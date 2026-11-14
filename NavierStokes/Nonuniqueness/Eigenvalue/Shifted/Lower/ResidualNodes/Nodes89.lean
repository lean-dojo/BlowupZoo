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
# The residual pairings of the lower family at the nodes 1335 to 1349

For every node `j` of this range, `nodeLit1335` to `nodeLit1349` store the packed pairings of the 25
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

/-- The packed pairings at the node `1335`. -/
def nodeLit1335 : ℕ := precomputed% 26775 0xae0df9499a8496fe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1335)
    (fun v ↦ residualKernel.profStage1 v 1335) 1335)

/-- The check of the node `1335`. -/
theorem nodeLit1335_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1335)
      (fun v ↦ residualKernel.profStage1 v 1335) 1335 nodeLit1335 = true := by
  decide +kernel

/-- The packed pairings at the node `1336`. -/
def nodeLit1336 : ℕ := precomputed% 26775 0xb71a66c6724dbf34
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1336)
    (fun v ↦ residualKernel.profStage1 v 1336) 1336)

/-- The check of the node `1336`. -/
theorem nodeLit1336_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1336)
      (fun v ↦ residualKernel.profStage1 v 1336) 1336 nodeLit1336 = true := by
  decide +kernel

/-- The packed pairings at the node `1337`. -/
def nodeLit1337 : ℕ := precomputed% 26775 0x441d4db84e843ce1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1337)
    (fun v ↦ residualKernel.profStage1 v 1337) 1337)

/-- The check of the node `1337`. -/
theorem nodeLit1337_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1337)
      (fun v ↦ residualKernel.profStage1 v 1337) 1337 nodeLit1337 = true := by
  decide +kernel

/-- The packed pairings at the node `1338`. -/
def nodeLit1338 : ℕ := precomputed% 26775 0xfb33b219c4e17d34
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1338)
    (fun v ↦ residualKernel.profStage1 v 1338) 1338)

/-- The check of the node `1338`. -/
theorem nodeLit1338_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1338)
      (fun v ↦ residualKernel.profStage1 v 1338) 1338 nodeLit1338 = true := by
  decide +kernel

/-- The packed pairings at the node `1339`. -/
def nodeLit1339 : ℕ := precomputed% 26775 0x1318ccd96dc5c215
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1339)
    (fun v ↦ residualKernel.profStage1 v 1339) 1339)

/-- The check of the node `1339`. -/
theorem nodeLit1339_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1339)
      (fun v ↦ residualKernel.profStage1 v 1339) 1339 nodeLit1339 = true := by
  decide +kernel

/-- The packed pairings at the node `1340`. -/
def nodeLit1340 : ℕ := precomputed% 26775 0x18b0ca5945191f85
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1340)
    (fun v ↦ residualKernel.profStage1 v 1340) 1340)

/-- The check of the node `1340`. -/
theorem nodeLit1340_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1340)
      (fun v ↦ residualKernel.profStage1 v 1340) 1340 nodeLit1340 = true := by
  decide +kernel

/-- The packed pairings at the node `1341`. -/
def nodeLit1341 : ℕ := precomputed% 26775 0xa2d9cd21b8771c2d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1341)
    (fun v ↦ residualKernel.profStage1 v 1341) 1341)

/-- The check of the node `1341`. -/
theorem nodeLit1341_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1341)
      (fun v ↦ residualKernel.profStage1 v 1341) 1341 nodeLit1341 = true := by
  decide +kernel

/-- The packed pairings at the node `1342`. -/
def nodeLit1342 : ℕ := precomputed% 26775 0x997dff872c305ff5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1342)
    (fun v ↦ residualKernel.profStage1 v 1342) 1342)

/-- The check of the node `1342`. -/
theorem nodeLit1342_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1342)
      (fun v ↦ residualKernel.profStage1 v 1342) 1342 nodeLit1342 = true := by
  decide +kernel

/-- The packed pairings at the node `1343`. -/
def nodeLit1343 : ℕ := precomputed% 26775 0x0f453b172c0b1811
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1343)
    (fun v ↦ residualKernel.profStage1 v 1343) 1343)

/-- The check of the node `1343`. -/
theorem nodeLit1343_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1343)
      (fun v ↦ residualKernel.profStage1 v 1343) 1343 nodeLit1343 = true := by
  decide +kernel

/-- The packed pairings at the node `1344`. -/
def nodeLit1344 : ℕ := precomputed% 26775 0x8ddfb64ec20c023b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1344)
    (fun v ↦ residualKernel.profStage1 v 1344) 1344)

/-- The check of the node `1344`. -/
theorem nodeLit1344_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1344)
      (fun v ↦ residualKernel.profStage1 v 1344) 1344 nodeLit1344 = true := by
  decide +kernel

/-- The packed pairings at the node `1345`. -/
def nodeLit1345 : ℕ := precomputed% 26775 0x27a1dd40537ff27a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1345)
    (fun v ↦ residualKernel.profStage1 v 1345) 1345)

/-- The check of the node `1345`. -/
theorem nodeLit1345_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1345)
      (fun v ↦ residualKernel.profStage1 v 1345) 1345 nodeLit1345 = true := by
  decide +kernel

/-- The packed pairings at the node `1346`. -/
def nodeLit1346 : ℕ := precomputed% 26775 0xaa21cb149b92fa87
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1346)
    (fun v ↦ residualKernel.profStage1 v 1346) 1346)

/-- The check of the node `1346`. -/
theorem nodeLit1346_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1346)
      (fun v ↦ residualKernel.profStage1 v 1346) 1346 nodeLit1346 = true := by
  decide +kernel

/-- The packed pairings at the node `1347`. -/
def nodeLit1347 : ℕ := precomputed% 26775 0x9644d96134a549dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1347)
    (fun v ↦ residualKernel.profStage1 v 1347) 1347)

/-- The check of the node `1347`. -/
theorem nodeLit1347_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1347)
      (fun v ↦ residualKernel.profStage1 v 1347) 1347 nodeLit1347 = true := by
  decide +kernel

/-- The packed pairings at the node `1348`. -/
def nodeLit1348 : ℕ := precomputed% 26775 0x59008f823742391e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1348)
    (fun v ↦ residualKernel.profStage1 v 1348) 1348)

/-- The check of the node `1348`. -/
theorem nodeLit1348_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1348)
      (fun v ↦ residualKernel.profStage1 v 1348) 1348 nodeLit1348 = true := by
  decide +kernel

/-- The packed pairings at the node `1349`. -/
def nodeLit1349 : ℕ := precomputed% 26775 0x8b2197cab581e142
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1349)
    (fun v ↦ residualKernel.profStage1 v 1349) 1349)

/-- The check of the node `1349`. -/
theorem nodeLit1349_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1349)
      (fun v ↦ residualKernel.profStage1 v 1349) 1349 nodeLit1349 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
