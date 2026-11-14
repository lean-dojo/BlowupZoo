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
# The residual pairings of the upper family at the nodes 210 to 224

For every node `j` of this range, `nodeLit210` to `nodeLit224` store the packed pairings of the 25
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

/-- The packed pairings at the node `210`. -/
def nodeLit210 : ℕ := precomputed% 26775 0xf73a1097e772d0f5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 210)
    (fun v ↦ residualKernel.profStage1 v 210) 210)

/-- The check of the node `210`. -/
theorem nodeLit210_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 210)
      (fun v ↦ residualKernel.profStage1 v 210) 210 nodeLit210 = true := by
  decide +kernel

/-- The packed pairings at the node `211`. -/
def nodeLit211 : ℕ := precomputed% 26775 0xa281990bf63bb811
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 211)
    (fun v ↦ residualKernel.profStage1 v 211) 211)

/-- The check of the node `211`. -/
theorem nodeLit211_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 211)
      (fun v ↦ residualKernel.profStage1 v 211) 211 nodeLit211 = true := by
  decide +kernel

/-- The packed pairings at the node `212`. -/
def nodeLit212 : ℕ := precomputed% 26775 0x6b6fc8a5a0c278d9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 212)
    (fun v ↦ residualKernel.profStage1 v 212) 212)

/-- The check of the node `212`. -/
theorem nodeLit212_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 212)
      (fun v ↦ residualKernel.profStage1 v 212) 212 nodeLit212 = true := by
  decide +kernel

/-- The packed pairings at the node `213`. -/
def nodeLit213 : ℕ := precomputed% 26775 0xf629690b79978150
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 213)
    (fun v ↦ residualKernel.profStage1 v 213) 213)

/-- The check of the node `213`. -/
theorem nodeLit213_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 213)
      (fun v ↦ residualKernel.profStage1 v 213) 213 nodeLit213 = true := by
  decide +kernel

/-- The packed pairings at the node `214`. -/
def nodeLit214 : ℕ := precomputed% 26775 0xe0ff614d3f162bcc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 214)
    (fun v ↦ residualKernel.profStage1 v 214) 214)

/-- The check of the node `214`. -/
theorem nodeLit214_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 214)
      (fun v ↦ residualKernel.profStage1 v 214) 214 nodeLit214 = true := by
  decide +kernel

/-- The packed pairings at the node `215`. -/
def nodeLit215 : ℕ := precomputed% 26775 0x81deba4d2968372b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 215)
    (fun v ↦ residualKernel.profStage1 v 215) 215)

/-- The check of the node `215`. -/
theorem nodeLit215_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 215)
      (fun v ↦ residualKernel.profStage1 v 215) 215 nodeLit215 = true := by
  decide +kernel

/-- The packed pairings at the node `216`. -/
def nodeLit216 : ℕ := precomputed% 26775 0xda9c7c89c31b2291
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 216)
    (fun v ↦ residualKernel.profStage1 v 216) 216)

/-- The check of the node `216`. -/
theorem nodeLit216_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 216)
      (fun v ↦ residualKernel.profStage1 v 216) 216 nodeLit216 = true := by
  decide +kernel

/-- The packed pairings at the node `217`. -/
def nodeLit217 : ℕ := precomputed% 26775 0xc8106d2cfd9ebad6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 217)
    (fun v ↦ residualKernel.profStage1 v 217) 217)

/-- The check of the node `217`. -/
theorem nodeLit217_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 217)
      (fun v ↦ residualKernel.profStage1 v 217) 217 nodeLit217 = true := by
  decide +kernel

/-- The packed pairings at the node `218`. -/
def nodeLit218 : ℕ := precomputed% 26775 0x6f01f2ef63ae85fa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 218)
    (fun v ↦ residualKernel.profStage1 v 218) 218)

/-- The check of the node `218`. -/
theorem nodeLit218_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 218)
      (fun v ↦ residualKernel.profStage1 v 218) 218 nodeLit218 = true := by
  decide +kernel

/-- The packed pairings at the node `219`. -/
def nodeLit219 : ℕ := precomputed% 26775 0x8d5baf5f28e0102e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 219)
    (fun v ↦ residualKernel.profStage1 v 219) 219)

/-- The check of the node `219`. -/
theorem nodeLit219_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 219)
      (fun v ↦ residualKernel.profStage1 v 219) 219 nodeLit219 = true := by
  decide +kernel

/-- The packed pairings at the node `220`. -/
def nodeLit220 : ℕ := precomputed% 26775 0x1058aa2ef5994915
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 220)
    (fun v ↦ residualKernel.profStage1 v 220) 220)

/-- The check of the node `220`. -/
theorem nodeLit220_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 220)
      (fun v ↦ residualKernel.profStage1 v 220) 220 nodeLit220 = true := by
  decide +kernel

/-- The packed pairings at the node `221`. -/
def nodeLit221 : ℕ := precomputed% 26775 0x225f65399f43b2af
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 221)
    (fun v ↦ residualKernel.profStage1 v 221) 221)

/-- The check of the node `221`. -/
theorem nodeLit221_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 221)
      (fun v ↦ residualKernel.profStage1 v 221) 221 nodeLit221 = true := by
  decide +kernel

/-- The packed pairings at the node `222`. -/
def nodeLit222 : ℕ := precomputed% 26775 0x725b62ce2615fdc3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 222)
    (fun v ↦ residualKernel.profStage1 v 222) 222)

/-- The check of the node `222`. -/
theorem nodeLit222_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 222)
      (fun v ↦ residualKernel.profStage1 v 222) 222 nodeLit222 = true := by
  decide +kernel

/-- The packed pairings at the node `223`. -/
def nodeLit223 : ℕ := precomputed% 26775 0x9a547db3c4101c38
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 223)
    (fun v ↦ residualKernel.profStage1 v 223) 223)

/-- The check of the node `223`. -/
theorem nodeLit223_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 223)
      (fun v ↦ residualKernel.profStage1 v 223) 223 nodeLit223 = true := by
  decide +kernel

/-- The packed pairings at the node `224`. -/
def nodeLit224 : ℕ := precomputed% 26775 0xff5a5ea0cb3b3913
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 224)
    (fun v ↦ residualKernel.profStage1 v 224) 224)

/-- The check of the node `224`. -/
theorem nodeLit224_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 224)
      (fun v ↦ residualKernel.profStage1 v 224) 224 nodeLit224 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
