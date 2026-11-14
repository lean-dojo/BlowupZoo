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
# The residual pairings of the upper family at the nodes 1200 to 1214

For every node `j` of this range, `nodeLit1200` to `nodeLit1214` store the packed pairings of the 25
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

/-- The packed pairings at the node `1200`. -/
def nodeLit1200 : ℕ := precomputed% 26775 0x0e30300250308acd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1200)
    (fun v ↦ residualKernel.profStage1 v 1200) 1200)

/-- The check of the node `1200`. -/
theorem nodeLit1200_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1200)
      (fun v ↦ residualKernel.profStage1 v 1200) 1200 nodeLit1200 = true := by
  decide +kernel

/-- The packed pairings at the node `1201`. -/
def nodeLit1201 : ℕ := precomputed% 26775 0x1653080c81e78872
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1201)
    (fun v ↦ residualKernel.profStage1 v 1201) 1201)

/-- The check of the node `1201`. -/
theorem nodeLit1201_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1201)
      (fun v ↦ residualKernel.profStage1 v 1201) 1201 nodeLit1201 = true := by
  decide +kernel

/-- The packed pairings at the node `1202`. -/
def nodeLit1202 : ℕ := precomputed% 26775 0x03d9084f6bd97b17
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1202)
    (fun v ↦ residualKernel.profStage1 v 1202) 1202)

/-- The check of the node `1202`. -/
theorem nodeLit1202_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1202)
      (fun v ↦ residualKernel.profStage1 v 1202) 1202 nodeLit1202 = true := by
  decide +kernel

/-- The packed pairings at the node `1203`. -/
def nodeLit1203 : ℕ := precomputed% 26775 0x6703407a10998b3e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1203)
    (fun v ↦ residualKernel.profStage1 v 1203) 1203)

/-- The check of the node `1203`. -/
theorem nodeLit1203_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1203)
      (fun v ↦ residualKernel.profStage1 v 1203) 1203 nodeLit1203 = true := by
  decide +kernel

/-- The packed pairings at the node `1204`. -/
def nodeLit1204 : ℕ := precomputed% 26775 0xf4850d1219b0884a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1204)
    (fun v ↦ residualKernel.profStage1 v 1204) 1204)

/-- The check of the node `1204`. -/
theorem nodeLit1204_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1204)
      (fun v ↦ residualKernel.profStage1 v 1204) 1204 nodeLit1204 = true := by
  decide +kernel

/-- The packed pairings at the node `1205`. -/
def nodeLit1205 : ℕ := precomputed% 26775 0x19cac417925ea5f6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1205)
    (fun v ↦ residualKernel.profStage1 v 1205) 1205)

/-- The check of the node `1205`. -/
theorem nodeLit1205_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1205)
      (fun v ↦ residualKernel.profStage1 v 1205) 1205 nodeLit1205 = true := by
  decide +kernel

/-- The packed pairings at the node `1206`. -/
def nodeLit1206 : ℕ := precomputed% 26775 0xb1bb92424fed4b3d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1206)
    (fun v ↦ residualKernel.profStage1 v 1206) 1206)

/-- The check of the node `1206`. -/
theorem nodeLit1206_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1206)
      (fun v ↦ residualKernel.profStage1 v 1206) 1206 nodeLit1206 = true := by
  decide +kernel

/-- The packed pairings at the node `1207`. -/
def nodeLit1207 : ℕ := precomputed% 26775 0x9ce1a5b3600e6c46
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1207)
    (fun v ↦ residualKernel.profStage1 v 1207) 1207)

/-- The check of the node `1207`. -/
theorem nodeLit1207_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1207)
      (fun v ↦ residualKernel.profStage1 v 1207) 1207 nodeLit1207 = true := by
  decide +kernel

/-- The packed pairings at the node `1208`. -/
def nodeLit1208 : ℕ := precomputed% 26775 0x55fe02240cd02d3e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1208)
    (fun v ↦ residualKernel.profStage1 v 1208) 1208)

/-- The check of the node `1208`. -/
theorem nodeLit1208_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1208)
      (fun v ↦ residualKernel.profStage1 v 1208) 1208 nodeLit1208 = true := by
  decide +kernel

/-- The packed pairings at the node `1209`. -/
def nodeLit1209 : ℕ := precomputed% 26775 0xfb0f9380983c3be2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1209)
    (fun v ↦ residualKernel.profStage1 v 1209) 1209)

/-- The check of the node `1209`. -/
theorem nodeLit1209_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1209)
      (fun v ↦ residualKernel.profStage1 v 1209) 1209 nodeLit1209 = true := by
  decide +kernel

/-- The packed pairings at the node `1210`. -/
def nodeLit1210 : ℕ := precomputed% 26775 0x82c5d8bc9c62ecf1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1210)
    (fun v ↦ residualKernel.profStage1 v 1210) 1210)

/-- The check of the node `1210`. -/
theorem nodeLit1210_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1210)
      (fun v ↦ residualKernel.profStage1 v 1210) 1210 nodeLit1210 = true := by
  decide +kernel

/-- The packed pairings at the node `1211`. -/
def nodeLit1211 : ℕ := precomputed% 26775 0x866fbce529d0b516
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1211)
    (fun v ↦ residualKernel.profStage1 v 1211) 1211)

/-- The check of the node `1211`. -/
theorem nodeLit1211_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1211)
      (fun v ↦ residualKernel.profStage1 v 1211) 1211 nodeLit1211 = true := by
  decide +kernel

/-- The packed pairings at the node `1212`. -/
def nodeLit1212 : ℕ := precomputed% 26775 0x169b75617ffe30ea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1212)
    (fun v ↦ residualKernel.profStage1 v 1212) 1212)

/-- The check of the node `1212`. -/
theorem nodeLit1212_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1212)
      (fun v ↦ residualKernel.profStage1 v 1212) 1212 nodeLit1212 = true := by
  decide +kernel

/-- The packed pairings at the node `1213`. -/
def nodeLit1213 : ℕ := precomputed% 26775 0xfde566f01e121dc7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1213)
    (fun v ↦ residualKernel.profStage1 v 1213) 1213)

/-- The check of the node `1213`. -/
theorem nodeLit1213_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1213)
      (fun v ↦ residualKernel.profStage1 v 1213) 1213 nodeLit1213 = true := by
  decide +kernel

/-- The packed pairings at the node `1214`. -/
def nodeLit1214 : ℕ := precomputed% 26775 0x0f7926c161c7f5f5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1214)
    (fun v ↦ residualKernel.profStage1 v 1214) 1214)

/-- The check of the node `1214`. -/
theorem nodeLit1214_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1214)
      (fun v ↦ residualKernel.profStage1 v 1214) 1214 nodeLit1214 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
