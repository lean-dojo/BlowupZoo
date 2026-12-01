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
# The residual pairings of the lower family at the nodes 1200 to 1229

For every node `j` of this range, `nodeLit1200` to `nodeLit1229` store the packed pairings of the 25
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

/-- The packed pairings at the node `1200`. -/
def nodeLit1200 : ℕ := precomputed% 26775 0x095e18afed69c110
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1200)
    (fun v ↦ residualKernel.profStage1 v 1200) 1200)

/-- The check of the node `1200`. -/
theorem nodeLit1200_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1200)
      (fun v ↦ residualKernel.profStage1 v 1200) 1200 nodeLit1200 = true := by
  decide +kernel

/-- The packed pairings at the node `1201`. -/
def nodeLit1201 : ℕ := precomputed% 26775 0x7c62b59ea7a67844
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1201)
    (fun v ↦ residualKernel.profStage1 v 1201) 1201)

/-- The check of the node `1201`. -/
theorem nodeLit1201_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1201)
      (fun v ↦ residualKernel.profStage1 v 1201) 1201 nodeLit1201 = true := by
  decide +kernel

/-- The packed pairings at the node `1202`. -/
def nodeLit1202 : ℕ := precomputed% 26775 0xae774bd369d0ff2e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1202)
    (fun v ↦ residualKernel.profStage1 v 1202) 1202)

/-- The check of the node `1202`. -/
theorem nodeLit1202_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1202)
      (fun v ↦ residualKernel.profStage1 v 1202) 1202 nodeLit1202 = true := by
  decide +kernel

/-- The packed pairings at the node `1203`. -/
def nodeLit1203 : ℕ := precomputed% 26775 0xcf443ff16ff78239
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1203)
    (fun v ↦ residualKernel.profStage1 v 1203) 1203)

/-- The check of the node `1203`. -/
theorem nodeLit1203_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1203)
      (fun v ↦ residualKernel.profStage1 v 1203) 1203 nodeLit1203 = true := by
  decide +kernel

/-- The packed pairings at the node `1204`. -/
def nodeLit1204 : ℕ := precomputed% 26775 0x4c5826715432289b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1204)
    (fun v ↦ residualKernel.profStage1 v 1204) 1204)

/-- The check of the node `1204`. -/
theorem nodeLit1204_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1204)
      (fun v ↦ residualKernel.profStage1 v 1204) 1204 nodeLit1204 = true := by
  decide +kernel

/-- The packed pairings at the node `1205`. -/
def nodeLit1205 : ℕ := precomputed% 26775 0x179a284f7cb7dbec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1205)
    (fun v ↦ residualKernel.profStage1 v 1205) 1205)

/-- The check of the node `1205`. -/
theorem nodeLit1205_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1205)
      (fun v ↦ residualKernel.profStage1 v 1205) 1205 nodeLit1205 = true := by
  decide +kernel

/-- The packed pairings at the node `1206`. -/
def nodeLit1206 : ℕ := precomputed% 26775 0xe336f409ba71aa2e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1206)
    (fun v ↦ residualKernel.profStage1 v 1206) 1206)

/-- The check of the node `1206`. -/
theorem nodeLit1206_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1206)
      (fun v ↦ residualKernel.profStage1 v 1206) 1206 nodeLit1206 = true := by
  decide +kernel

/-- The packed pairings at the node `1207`. -/
def nodeLit1207 : ℕ := precomputed% 26775 0x08af64cdaf75e132
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1207)
    (fun v ↦ residualKernel.profStage1 v 1207) 1207)

/-- The check of the node `1207`. -/
theorem nodeLit1207_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1207)
      (fun v ↦ residualKernel.profStage1 v 1207) 1207 nodeLit1207 = true := by
  decide +kernel

/-- The packed pairings at the node `1208`. -/
def nodeLit1208 : ℕ := precomputed% 26775 0x8ec23e2b3b8e799d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1208)
    (fun v ↦ residualKernel.profStage1 v 1208) 1208)

/-- The check of the node `1208`. -/
theorem nodeLit1208_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1208)
      (fun v ↦ residualKernel.profStage1 v 1208) 1208 nodeLit1208 = true := by
  decide +kernel

/-- The packed pairings at the node `1209`. -/
def nodeLit1209 : ℕ := precomputed% 26775 0xb3f51ee3e46b927d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1209)
    (fun v ↦ residualKernel.profStage1 v 1209) 1209)

/-- The check of the node `1209`. -/
theorem nodeLit1209_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1209)
      (fun v ↦ residualKernel.profStage1 v 1209) 1209 nodeLit1209 = true := by
  decide +kernel

/-- The packed pairings at the node `1210`. -/
def nodeLit1210 : ℕ := precomputed% 26775 0x21e6aa676fc9a04a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1210)
    (fun v ↦ residualKernel.profStage1 v 1210) 1210)

/-- The check of the node `1210`. -/
theorem nodeLit1210_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1210)
      (fun v ↦ residualKernel.profStage1 v 1210) 1210 nodeLit1210 = true := by
  decide +kernel

/-- The packed pairings at the node `1211`. -/
def nodeLit1211 : ℕ := precomputed% 26775 0x78e5168fa418e0ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1211)
    (fun v ↦ residualKernel.profStage1 v 1211) 1211)

/-- The check of the node `1211`. -/
theorem nodeLit1211_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1211)
      (fun v ↦ residualKernel.profStage1 v 1211) 1211 nodeLit1211 = true := by
  decide +kernel

/-- The packed pairings at the node `1212`. -/
def nodeLit1212 : ℕ := precomputed% 26775 0x9f797eb3ff212db7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1212)
    (fun v ↦ residualKernel.profStage1 v 1212) 1212)

/-- The check of the node `1212`. -/
theorem nodeLit1212_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1212)
      (fun v ↦ residualKernel.profStage1 v 1212) 1212 nodeLit1212 = true := by
  decide +kernel

/-- The packed pairings at the node `1213`. -/
def nodeLit1213 : ℕ := precomputed% 26775 0x811d6265f0efdc81
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1213)
    (fun v ↦ residualKernel.profStage1 v 1213) 1213)

/-- The check of the node `1213`. -/
theorem nodeLit1213_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1213)
      (fun v ↦ residualKernel.profStage1 v 1213) 1213 nodeLit1213 = true := by
  decide +kernel

/-- The packed pairings at the node `1214`. -/
def nodeLit1214 : ℕ := precomputed% 26775 0xae2a6cdc1be21f6d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1214)
    (fun v ↦ residualKernel.profStage1 v 1214) 1214)

/-- The check of the node `1214`. -/
theorem nodeLit1214_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1214)
      (fun v ↦ residualKernel.profStage1 v 1214) 1214 nodeLit1214 = true := by
  decide +kernel

/-- The packed pairings at the node `1215`. -/
def nodeLit1215 : ℕ := precomputed% 26775 0x2603b60862b14320
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1215)
    (fun v ↦ residualKernel.profStage1 v 1215) 1215)

/-- The check of the node `1215`. -/
theorem nodeLit1215_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1215)
      (fun v ↦ residualKernel.profStage1 v 1215) 1215 nodeLit1215 = true := by
  decide +kernel

/-- The packed pairings at the node `1216`. -/
def nodeLit1216 : ℕ := precomputed% 26775 0x3c82413ca466112d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1216)
    (fun v ↦ residualKernel.profStage1 v 1216) 1216)

/-- The check of the node `1216`. -/
theorem nodeLit1216_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1216)
      (fun v ↦ residualKernel.profStage1 v 1216) 1216 nodeLit1216 = true := by
  decide +kernel

/-- The packed pairings at the node `1217`. -/
def nodeLit1217 : ℕ := precomputed% 26775 0x03fa88d4afedad7b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1217)
    (fun v ↦ residualKernel.profStage1 v 1217) 1217)

/-- The check of the node `1217`. -/
theorem nodeLit1217_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1217)
      (fun v ↦ residualKernel.profStage1 v 1217) 1217 nodeLit1217 = true := by
  decide +kernel

/-- The packed pairings at the node `1218`. -/
def nodeLit1218 : ℕ := precomputed% 26775 0x84a85bd8cc636b7f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1218)
    (fun v ↦ residualKernel.profStage1 v 1218) 1218)

/-- The check of the node `1218`. -/
theorem nodeLit1218_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1218)
      (fun v ↦ residualKernel.profStage1 v 1218) 1218 nodeLit1218 = true := by
  decide +kernel

/-- The packed pairings at the node `1219`. -/
def nodeLit1219 : ℕ := precomputed% 26775 0x9a4d3f10b478b4da
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1219)
    (fun v ↦ residualKernel.profStage1 v 1219) 1219)

/-- The check of the node `1219`. -/
theorem nodeLit1219_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1219)
      (fun v ↦ residualKernel.profStage1 v 1219) 1219 nodeLit1219 = true := by
  decide +kernel

/-- The packed pairings at the node `1220`. -/
def nodeLit1220 : ℕ := precomputed% 26775 0x8c0bc0487eb76819
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1220)
    (fun v ↦ residualKernel.profStage1 v 1220) 1220)

/-- The check of the node `1220`. -/
theorem nodeLit1220_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1220)
      (fun v ↦ residualKernel.profStage1 v 1220) 1220 nodeLit1220 = true := by
  decide +kernel

/-- The packed pairings at the node `1221`. -/
def nodeLit1221 : ℕ := precomputed% 26775 0xd6e9ecb8068903e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1221)
    (fun v ↦ residualKernel.profStage1 v 1221) 1221)

/-- The check of the node `1221`. -/
theorem nodeLit1221_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1221)
      (fun v ↦ residualKernel.profStage1 v 1221) 1221 nodeLit1221 = true := by
  decide +kernel

/-- The packed pairings at the node `1222`. -/
def nodeLit1222 : ℕ := precomputed% 26775 0x1f06245faf6d6ffe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1222)
    (fun v ↦ residualKernel.profStage1 v 1222) 1222)

/-- The check of the node `1222`. -/
theorem nodeLit1222_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1222)
      (fun v ↦ residualKernel.profStage1 v 1222) 1222 nodeLit1222 = true := by
  decide +kernel

/-- The packed pairings at the node `1223`. -/
def nodeLit1223 : ℕ := precomputed% 26775 0x71f698574570c8b0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1223)
    (fun v ↦ residualKernel.profStage1 v 1223) 1223)

/-- The check of the node `1223`. -/
theorem nodeLit1223_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1223)
      (fun v ↦ residualKernel.profStage1 v 1223) 1223 nodeLit1223 = true := by
  decide +kernel

/-- The packed pairings at the node `1224`. -/
def nodeLit1224 : ℕ := precomputed% 26775 0x950da45a9056a6e0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1224)
    (fun v ↦ residualKernel.profStage1 v 1224) 1224)

/-- The check of the node `1224`. -/
theorem nodeLit1224_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1224)
      (fun v ↦ residualKernel.profStage1 v 1224) 1224 nodeLit1224 = true := by
  decide +kernel

/-- The packed pairings at the node `1225`. -/
def nodeLit1225 : ℕ := precomputed% 26775 0x48f3d33e6a482f78
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1225)
    (fun v ↦ residualKernel.profStage1 v 1225) 1225)

/-- The check of the node `1225`. -/
theorem nodeLit1225_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1225)
      (fun v ↦ residualKernel.profStage1 v 1225) 1225 nodeLit1225 = true := by
  decide +kernel

/-- The packed pairings at the node `1226`. -/
def nodeLit1226 : ℕ := precomputed% 26775 0xfc49ab7cce088286
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1226)
    (fun v ↦ residualKernel.profStage1 v 1226) 1226)

/-- The check of the node `1226`. -/
theorem nodeLit1226_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1226)
      (fun v ↦ residualKernel.profStage1 v 1226) 1226 nodeLit1226 = true := by
  decide +kernel

/-- The packed pairings at the node `1227`. -/
def nodeLit1227 : ℕ := precomputed% 26775 0xef8aba299a8e2202
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1227)
    (fun v ↦ residualKernel.profStage1 v 1227) 1227)

/-- The check of the node `1227`. -/
theorem nodeLit1227_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1227)
      (fun v ↦ residualKernel.profStage1 v 1227) 1227 nodeLit1227 = true := by
  decide +kernel

/-- The packed pairings at the node `1228`. -/
def nodeLit1228 : ℕ := precomputed% 26775 0x69ef407b81f87600
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1228)
    (fun v ↦ residualKernel.profStage1 v 1228) 1228)

/-- The check of the node `1228`. -/
theorem nodeLit1228_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1228)
      (fun v ↦ residualKernel.profStage1 v 1228) 1228 nodeLit1228 = true := by
  decide +kernel

/-- The packed pairings at the node `1229`. -/
def nodeLit1229 : ℕ := precomputed% 26775 0x6221ba9a48ce9aa2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1229)
    (fun v ↦ residualKernel.profStage1 v 1229) 1229)

/-- The check of the node `1229`. -/
theorem nodeLit1229_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1229)
      (fun v ↦ residualKernel.profStage1 v 1229) 1229 nodeLit1229 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
