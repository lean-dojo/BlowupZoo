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
# The residual pairings of the upper family at the nodes 1215 to 1229

For every node `j` of this range, `nodeLit1215` to `nodeLit1229` store the packed pairings of the 25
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

/-- The packed pairings at the node `1215`. -/
def nodeLit1215 : ℕ := precomputed% 26775 0x9f49545cabe2b467
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1215)
    (fun v ↦ residualKernel.profStage1 v 1215) 1215)

/-- The check of the node `1215`. -/
theorem nodeLit1215_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1215)
      (fun v ↦ residualKernel.profStage1 v 1215) 1215 nodeLit1215 = true := by
  decide +kernel

/-- The packed pairings at the node `1216`. -/
def nodeLit1216 : ℕ := precomputed% 26775 0x58be325317d1b293
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1216)
    (fun v ↦ residualKernel.profStage1 v 1216) 1216)

/-- The check of the node `1216`. -/
theorem nodeLit1216_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1216)
      (fun v ↦ residualKernel.profStage1 v 1216) 1216 nodeLit1216 = true := by
  decide +kernel

/-- The packed pairings at the node `1217`. -/
def nodeLit1217 : ℕ := precomputed% 26775 0x1a4add6e6527b421
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1217)
    (fun v ↦ residualKernel.profStage1 v 1217) 1217)

/-- The check of the node `1217`. -/
theorem nodeLit1217_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1217)
      (fun v ↦ residualKernel.profStage1 v 1217) 1217 nodeLit1217 = true := by
  decide +kernel

/-- The packed pairings at the node `1218`. -/
def nodeLit1218 : ℕ := precomputed% 26775 0x27cacd62c7030b25
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1218)
    (fun v ↦ residualKernel.profStage1 v 1218) 1218)

/-- The check of the node `1218`. -/
theorem nodeLit1218_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1218)
      (fun v ↦ residualKernel.profStage1 v 1218) 1218 nodeLit1218 = true := by
  decide +kernel

/-- The packed pairings at the node `1219`. -/
def nodeLit1219 : ℕ := precomputed% 26775 0x7d8dc307611dc36e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1219)
    (fun v ↦ residualKernel.profStage1 v 1219) 1219)

/-- The check of the node `1219`. -/
theorem nodeLit1219_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1219)
      (fun v ↦ residualKernel.profStage1 v 1219) 1219 nodeLit1219 = true := by
  decide +kernel

/-- The packed pairings at the node `1220`. -/
def nodeLit1220 : ℕ := precomputed% 26775 0xa1a372320de11c74
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1220)
    (fun v ↦ residualKernel.profStage1 v 1220) 1220)

/-- The check of the node `1220`. -/
theorem nodeLit1220_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1220)
      (fun v ↦ residualKernel.profStage1 v 1220) 1220 nodeLit1220 = true := by
  decide +kernel

/-- The packed pairings at the node `1221`. -/
def nodeLit1221 : ℕ := precomputed% 26775 0x8440270ad24f5d7e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1221)
    (fun v ↦ residualKernel.profStage1 v 1221) 1221)

/-- The check of the node `1221`. -/
theorem nodeLit1221_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1221)
      (fun v ↦ residualKernel.profStage1 v 1221) 1221 nodeLit1221 = true := by
  decide +kernel

/-- The packed pairings at the node `1222`. -/
def nodeLit1222 : ℕ := precomputed% 26775 0x3c5955689bf11307
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1222)
    (fun v ↦ residualKernel.profStage1 v 1222) 1222)

/-- The check of the node `1222`. -/
theorem nodeLit1222_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1222)
      (fun v ↦ residualKernel.profStage1 v 1222) 1222 nodeLit1222 = true := by
  decide +kernel

/-- The packed pairings at the node `1223`. -/
def nodeLit1223 : ℕ := precomputed% 26775 0xb98a5f0a3cfee6d3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1223)
    (fun v ↦ residualKernel.profStage1 v 1223) 1223)

/-- The check of the node `1223`. -/
theorem nodeLit1223_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1223)
      (fun v ↦ residualKernel.profStage1 v 1223) 1223 nodeLit1223 = true := by
  decide +kernel

/-- The packed pairings at the node `1224`. -/
def nodeLit1224 : ℕ := precomputed% 26775 0x55ebca2fefe21d68
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1224)
    (fun v ↦ residualKernel.profStage1 v 1224) 1224)

/-- The check of the node `1224`. -/
theorem nodeLit1224_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1224)
      (fun v ↦ residualKernel.profStage1 v 1224) 1224 nodeLit1224 = true := by
  decide +kernel

/-- The packed pairings at the node `1225`. -/
def nodeLit1225 : ℕ := precomputed% 26775 0x385186dfd0d558a4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1225)
    (fun v ↦ residualKernel.profStage1 v 1225) 1225)

/-- The check of the node `1225`. -/
theorem nodeLit1225_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1225)
      (fun v ↦ residualKernel.profStage1 v 1225) 1225 nodeLit1225 = true := by
  decide +kernel

/-- The packed pairings at the node `1226`. -/
def nodeLit1226 : ℕ := precomputed% 26775 0x099cff71aca4e225
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1226)
    (fun v ↦ residualKernel.profStage1 v 1226) 1226)

/-- The check of the node `1226`. -/
theorem nodeLit1226_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1226)
      (fun v ↦ residualKernel.profStage1 v 1226) 1226 nodeLit1226 = true := by
  decide +kernel

/-- The packed pairings at the node `1227`. -/
def nodeLit1227 : ℕ := precomputed% 26775 0xa27aa1e9a7d7fcd1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1227)
    (fun v ↦ residualKernel.profStage1 v 1227) 1227)

/-- The check of the node `1227`. -/
theorem nodeLit1227_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1227)
      (fun v ↦ residualKernel.profStage1 v 1227) 1227 nodeLit1227 = true := by
  decide +kernel

/-- The packed pairings at the node `1228`. -/
def nodeLit1228 : ℕ := precomputed% 26775 0x6c2cc9970c1a4f80
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1228)
    (fun v ↦ residualKernel.profStage1 v 1228) 1228)

/-- The check of the node `1228`. -/
theorem nodeLit1228_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1228)
      (fun v ↦ residualKernel.profStage1 v 1228) 1228 nodeLit1228 = true := by
  decide +kernel

/-- The packed pairings at the node `1229`. -/
def nodeLit1229 : ℕ := precomputed% 26775 0x6b7e4729dddb75a3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1229)
    (fun v ↦ residualKernel.profStage1 v 1229) 1229)

/-- The check of the node `1229`. -/
theorem nodeLit1229_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1229)
      (fun v ↦ residualKernel.profStage1 v 1229) 1229 nodeLit1229 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
