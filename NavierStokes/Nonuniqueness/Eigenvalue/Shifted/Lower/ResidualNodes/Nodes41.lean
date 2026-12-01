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
# The residual pairings of the lower family at the nodes 1230 to 1259

For every node `j` of this range, `nodeLit1230` to `nodeLit1259` store the packed pairings of the 25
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

/-- The packed pairings at the node `1245`. -/
def nodeLit1245 : ℕ := precomputed% 26775 0xa286a42f398b421d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1245)
    (fun v ↦ residualKernel.profStage1 v 1245) 1245)

/-- The check of the node `1245`. -/
theorem nodeLit1245_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1245)
      (fun v ↦ residualKernel.profStage1 v 1245) 1245 nodeLit1245 = true := by
  decide +kernel

/-- The packed pairings at the node `1246`. -/
def nodeLit1246 : ℕ := precomputed% 26775 0x09a9d1ac1d345059
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1246)
    (fun v ↦ residualKernel.profStage1 v 1246) 1246)

/-- The check of the node `1246`. -/
theorem nodeLit1246_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1246)
      (fun v ↦ residualKernel.profStage1 v 1246) 1246 nodeLit1246 = true := by
  decide +kernel

/-- The packed pairings at the node `1247`. -/
def nodeLit1247 : ℕ := precomputed% 26775 0xe62b19e7250fb1b9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1247)
    (fun v ↦ residualKernel.profStage1 v 1247) 1247)

/-- The check of the node `1247`. -/
theorem nodeLit1247_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1247)
      (fun v ↦ residualKernel.profStage1 v 1247) 1247 nodeLit1247 = true := by
  decide +kernel

/-- The packed pairings at the node `1248`. -/
def nodeLit1248 : ℕ := precomputed% 26775 0xc79475a015197b27
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1248)
    (fun v ↦ residualKernel.profStage1 v 1248) 1248)

/-- The check of the node `1248`. -/
theorem nodeLit1248_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1248)
      (fun v ↦ residualKernel.profStage1 v 1248) 1248 nodeLit1248 = true := by
  decide +kernel

/-- The packed pairings at the node `1249`. -/
def nodeLit1249 : ℕ := precomputed% 26775 0xb958b39ef15c6d89
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1249)
    (fun v ↦ residualKernel.profStage1 v 1249) 1249)

/-- The check of the node `1249`. -/
theorem nodeLit1249_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1249)
      (fun v ↦ residualKernel.profStage1 v 1249) 1249 nodeLit1249 = true := by
  decide +kernel

/-- The packed pairings at the node `1250`. -/
def nodeLit1250 : ℕ := precomputed% 26775 0x05a9581d3a596649
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1250)
    (fun v ↦ residualKernel.profStage1 v 1250) 1250)

/-- The check of the node `1250`. -/
theorem nodeLit1250_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1250)
      (fun v ↦ residualKernel.profStage1 v 1250) 1250 nodeLit1250 = true := by
  decide +kernel

/-- The packed pairings at the node `1251`. -/
def nodeLit1251 : ℕ := precomputed% 26775 0x63838cca7307e9b8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1251)
    (fun v ↦ residualKernel.profStage1 v 1251) 1251)

/-- The check of the node `1251`. -/
theorem nodeLit1251_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1251)
      (fun v ↦ residualKernel.profStage1 v 1251) 1251 nodeLit1251 = true := by
  decide +kernel

/-- The packed pairings at the node `1252`. -/
def nodeLit1252 : ℕ := precomputed% 26775 0xa7138ccf184079dc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1252)
    (fun v ↦ residualKernel.profStage1 v 1252) 1252)

/-- The check of the node `1252`. -/
theorem nodeLit1252_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1252)
      (fun v ↦ residualKernel.profStage1 v 1252) 1252 nodeLit1252 = true := by
  decide +kernel

/-- The packed pairings at the node `1253`. -/
def nodeLit1253 : ℕ := precomputed% 26775 0x00847218bf38c323
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1253)
    (fun v ↦ residualKernel.profStage1 v 1253) 1253)

/-- The check of the node `1253`. -/
theorem nodeLit1253_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1253)
      (fun v ↦ residualKernel.profStage1 v 1253) 1253 nodeLit1253 = true := by
  decide +kernel

/-- The packed pairings at the node `1254`. -/
def nodeLit1254 : ℕ := precomputed% 26775 0xd85b9a1f0f405cbc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1254)
    (fun v ↦ residualKernel.profStage1 v 1254) 1254)

/-- The check of the node `1254`. -/
theorem nodeLit1254_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1254)
      (fun v ↦ residualKernel.profStage1 v 1254) 1254 nodeLit1254 = true := by
  decide +kernel

/-- The packed pairings at the node `1255`. -/
def nodeLit1255 : ℕ := precomputed% 26775 0x4b4fa33a30a48d6e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1255)
    (fun v ↦ residualKernel.profStage1 v 1255) 1255)

/-- The check of the node `1255`. -/
theorem nodeLit1255_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1255)
      (fun v ↦ residualKernel.profStage1 v 1255) 1255 nodeLit1255 = true := by
  decide +kernel

/-- The packed pairings at the node `1256`. -/
def nodeLit1256 : ℕ := precomputed% 26775 0x3952d541536b3406
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1256)
    (fun v ↦ residualKernel.profStage1 v 1256) 1256)

/-- The check of the node `1256`. -/
theorem nodeLit1256_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1256)
      (fun v ↦ residualKernel.profStage1 v 1256) 1256 nodeLit1256 = true := by
  decide +kernel

/-- The packed pairings at the node `1257`. -/
def nodeLit1257 : ℕ := precomputed% 26775 0xb7ceece0b9716b28
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1257)
    (fun v ↦ residualKernel.profStage1 v 1257) 1257)

/-- The check of the node `1257`. -/
theorem nodeLit1257_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1257)
      (fun v ↦ residualKernel.profStage1 v 1257) 1257 nodeLit1257 = true := by
  decide +kernel

/-- The packed pairings at the node `1258`. -/
def nodeLit1258 : ℕ := precomputed% 26775 0xd0c95610dd7ad651
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1258)
    (fun v ↦ residualKernel.profStage1 v 1258) 1258)

/-- The check of the node `1258`. -/
theorem nodeLit1258_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1258)
      (fun v ↦ residualKernel.profStage1 v 1258) 1258 nodeLit1258 = true := by
  decide +kernel

/-- The packed pairings at the node `1259`. -/
def nodeLit1259 : ℕ := precomputed% 26775 0xfd7fae16425a1c8f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1259)
    (fun v ↦ residualKernel.profStage1 v 1259) 1259)

/-- The check of the node `1259`. -/
theorem nodeLit1259_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1259)
      (fun v ↦ residualKernel.profStage1 v 1259) 1259 nodeLit1259 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
