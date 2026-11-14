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
# The residual pairings of the lower family at the nodes 1230 to 1244

For every node `j` of this range, `nodeLit1230` to `nodeLit1244` store the packed pairings of the 25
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

/-- The packed pairings at the node `1230`. -/
def nodeLit1230 : ℕ := precomputed% 26775 0x90e1aaff6b1becd7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1230)
    (fun v ↦ residualKernel.profStage1 v 1230) 1230)

/-- The check of the node `1230`. -/
theorem nodeLit1230_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1230)
      (fun v ↦ residualKernel.profStage1 v 1230) 1230 nodeLit1230 = true := by
  decide +kernel

/-- The packed pairings at the node `1231`. -/
def nodeLit1231 : ℕ := precomputed% 26775 0x3f2959c8cdfceb1d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1231)
    (fun v ↦ residualKernel.profStage1 v 1231) 1231)

/-- The check of the node `1231`. -/
theorem nodeLit1231_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1231)
      (fun v ↦ residualKernel.profStage1 v 1231) 1231 nodeLit1231 = true := by
  decide +kernel

/-- The packed pairings at the node `1232`. -/
def nodeLit1232 : ℕ := precomputed% 26775 0x9faa52e85b0350e4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1232)
    (fun v ↦ residualKernel.profStage1 v 1232) 1232)

/-- The check of the node `1232`. -/
theorem nodeLit1232_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1232)
      (fun v ↦ residualKernel.profStage1 v 1232) 1232 nodeLit1232 = true := by
  decide +kernel

/-- The packed pairings at the node `1233`. -/
def nodeLit1233 : ℕ := precomputed% 26775 0xeedbc6f58af9584e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1233)
    (fun v ↦ residualKernel.profStage1 v 1233) 1233)

/-- The check of the node `1233`. -/
theorem nodeLit1233_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1233)
      (fun v ↦ residualKernel.profStage1 v 1233) 1233 nodeLit1233 = true := by
  decide +kernel

/-- The packed pairings at the node `1234`. -/
def nodeLit1234 : ℕ := precomputed% 26775 0x7dd56035955942f3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1234)
    (fun v ↦ residualKernel.profStage1 v 1234) 1234)

/-- The check of the node `1234`. -/
theorem nodeLit1234_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1234)
      (fun v ↦ residualKernel.profStage1 v 1234) 1234 nodeLit1234 = true := by
  decide +kernel

/-- The packed pairings at the node `1235`. -/
def nodeLit1235 : ℕ := precomputed% 26775 0x6500067bbe4bd1a8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1235)
    (fun v ↦ residualKernel.profStage1 v 1235) 1235)

/-- The check of the node `1235`. -/
theorem nodeLit1235_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1235)
      (fun v ↦ residualKernel.profStage1 v 1235) 1235 nodeLit1235 = true := by
  decide +kernel

/-- The packed pairings at the node `1236`. -/
def nodeLit1236 : ℕ := precomputed% 26775 0x5f118584eca69ef4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1236)
    (fun v ↦ residualKernel.profStage1 v 1236) 1236)

/-- The check of the node `1236`. -/
theorem nodeLit1236_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1236)
      (fun v ↦ residualKernel.profStage1 v 1236) 1236 nodeLit1236 = true := by
  decide +kernel

/-- The packed pairings at the node `1237`. -/
def nodeLit1237 : ℕ := precomputed% 26775 0xc7bd2efe346f846f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1237)
    (fun v ↦ residualKernel.profStage1 v 1237) 1237)

/-- The check of the node `1237`. -/
theorem nodeLit1237_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1237)
      (fun v ↦ residualKernel.profStage1 v 1237) 1237 nodeLit1237 = true := by
  decide +kernel

/-- The packed pairings at the node `1238`. -/
def nodeLit1238 : ℕ := precomputed% 26775 0x00c19f5d72bd083f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1238)
    (fun v ↦ residualKernel.profStage1 v 1238) 1238)

/-- The check of the node `1238`. -/
theorem nodeLit1238_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1238)
      (fun v ↦ residualKernel.profStage1 v 1238) 1238 nodeLit1238 = true := by
  decide +kernel

/-- The packed pairings at the node `1239`. -/
def nodeLit1239 : ℕ := precomputed% 26775 0xec687b6f385e044d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1239)
    (fun v ↦ residualKernel.profStage1 v 1239) 1239)

/-- The check of the node `1239`. -/
theorem nodeLit1239_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1239)
      (fun v ↦ residualKernel.profStage1 v 1239) 1239 nodeLit1239 = true := by
  decide +kernel

/-- The packed pairings at the node `1240`. -/
def nodeLit1240 : ℕ := precomputed% 26775 0x91c87011631276b3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1240)
    (fun v ↦ residualKernel.profStage1 v 1240) 1240)

/-- The check of the node `1240`. -/
theorem nodeLit1240_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1240)
      (fun v ↦ residualKernel.profStage1 v 1240) 1240 nodeLit1240 = true := by
  decide +kernel

/-- The packed pairings at the node `1241`. -/
def nodeLit1241 : ℕ := precomputed% 26775 0xa000be33d5ec965c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1241)
    (fun v ↦ residualKernel.profStage1 v 1241) 1241)

/-- The check of the node `1241`. -/
theorem nodeLit1241_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1241)
      (fun v ↦ residualKernel.profStage1 v 1241) 1241 nodeLit1241 = true := by
  decide +kernel

/-- The packed pairings at the node `1242`. -/
def nodeLit1242 : ℕ := precomputed% 26775 0x43d45db0cbce3269
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1242)
    (fun v ↦ residualKernel.profStage1 v 1242) 1242)

/-- The check of the node `1242`. -/
theorem nodeLit1242_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1242)
      (fun v ↦ residualKernel.profStage1 v 1242) 1242 nodeLit1242 = true := by
  decide +kernel

/-- The packed pairings at the node `1243`. -/
def nodeLit1243 : ℕ := precomputed% 26775 0x603336d49e3d74c7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1243)
    (fun v ↦ residualKernel.profStage1 v 1243) 1243)

/-- The check of the node `1243`. -/
theorem nodeLit1243_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1243)
      (fun v ↦ residualKernel.profStage1 v 1243) 1243 nodeLit1243 = true := by
  decide +kernel

/-- The packed pairings at the node `1244`. -/
def nodeLit1244 : ℕ := precomputed% 26775 0xc509ca3be3aa6efc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1244)
    (fun v ↦ residualKernel.profStage1 v 1244) 1244)

/-- The check of the node `1244`. -/
theorem nodeLit1244_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1244)
      (fun v ↦ residualKernel.profStage1 v 1244) 1244 nodeLit1244 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
