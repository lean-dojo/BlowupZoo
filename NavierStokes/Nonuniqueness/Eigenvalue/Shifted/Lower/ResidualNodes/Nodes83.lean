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
# The residual pairings of the lower family at the nodes 1245 to 1259

For every node `j` of this range, `nodeLit1245` to `nodeLit1259` store the packed pairings of the 25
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
