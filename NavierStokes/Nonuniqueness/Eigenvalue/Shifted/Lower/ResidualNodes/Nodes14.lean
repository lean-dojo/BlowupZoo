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
# The residual pairings of the lower family at the nodes 210 to 224

For every node `j` of this range, `nodeLit210` to `nodeLit224` store the packed pairings of the 25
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

/-- The packed pairings at the node `210`. -/
def nodeLit210 : ℕ := precomputed% 26775 0xc23a599bca3be296
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 210)
    (fun v ↦ residualKernel.profStage1 v 210) 210)

/-- The check of the node `210`. -/
theorem nodeLit210_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 210)
      (fun v ↦ residualKernel.profStage1 v 210) 210 nodeLit210 = true := by
  decide +kernel

/-- The packed pairings at the node `211`. -/
def nodeLit211 : ℕ := precomputed% 26775 0x2e3d57bbced5ee35
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 211)
    (fun v ↦ residualKernel.profStage1 v 211) 211)

/-- The check of the node `211`. -/
theorem nodeLit211_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 211)
      (fun v ↦ residualKernel.profStage1 v 211) 211 nodeLit211 = true := by
  decide +kernel

/-- The packed pairings at the node `212`. -/
def nodeLit212 : ℕ := precomputed% 26775 0xa8262596d9301719
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 212)
    (fun v ↦ residualKernel.profStage1 v 212) 212)

/-- The check of the node `212`. -/
theorem nodeLit212_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 212)
      (fun v ↦ residualKernel.profStage1 v 212) 212 nodeLit212 = true := by
  decide +kernel

/-- The packed pairings at the node `213`. -/
def nodeLit213 : ℕ := precomputed% 26775 0xe85e68867f50f200
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 213)
    (fun v ↦ residualKernel.profStage1 v 213) 213)

/-- The check of the node `213`. -/
theorem nodeLit213_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 213)
      (fun v ↦ residualKernel.profStage1 v 213) 213 nodeLit213 = true := by
  decide +kernel

/-- The packed pairings at the node `214`. -/
def nodeLit214 : ℕ := precomputed% 26775 0x0e2390d1d0db556c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 214)
    (fun v ↦ residualKernel.profStage1 v 214) 214)

/-- The check of the node `214`. -/
theorem nodeLit214_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 214)
      (fun v ↦ residualKernel.profStage1 v 214) 214 nodeLit214 = true := by
  decide +kernel

/-- The packed pairings at the node `215`. -/
def nodeLit215 : ℕ := precomputed% 26775 0xd1bc12442e441783
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 215)
    (fun v ↦ residualKernel.profStage1 v 215) 215)

/-- The check of the node `215`. -/
theorem nodeLit215_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 215)
      (fun v ↦ residualKernel.profStage1 v 215) 215 nodeLit215 = true := by
  decide +kernel

/-- The packed pairings at the node `216`. -/
def nodeLit216 : ℕ := precomputed% 26775 0x7a3ff0e579e54bbf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 216)
    (fun v ↦ residualKernel.profStage1 v 216) 216)

/-- The check of the node `216`. -/
theorem nodeLit216_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 216)
      (fun v ↦ residualKernel.profStage1 v 216) 216 nodeLit216 = true := by
  decide +kernel

/-- The packed pairings at the node `217`. -/
def nodeLit217 : ℕ := precomputed% 26775 0x308369c9c850ab42
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 217)
    (fun v ↦ residualKernel.profStage1 v 217) 217)

/-- The check of the node `217`. -/
theorem nodeLit217_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 217)
      (fun v ↦ residualKernel.profStage1 v 217) 217 nodeLit217 = true := by
  decide +kernel

/-- The packed pairings at the node `218`. -/
def nodeLit218 : ℕ := precomputed% 26775 0x6eb845db7b27c3ed
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 218)
    (fun v ↦ residualKernel.profStage1 v 218) 218)

/-- The check of the node `218`. -/
theorem nodeLit218_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 218)
      (fun v ↦ residualKernel.profStage1 v 218) 218 nodeLit218 = true := by
  decide +kernel

/-- The packed pairings at the node `219`. -/
def nodeLit219 : ℕ := precomputed% 26775 0xb705a74ec10f1a54
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 219)
    (fun v ↦ residualKernel.profStage1 v 219) 219)

/-- The check of the node `219`. -/
theorem nodeLit219_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 219)
      (fun v ↦ residualKernel.profStage1 v 219) 219 nodeLit219 = true := by
  decide +kernel

/-- The packed pairings at the node `220`. -/
def nodeLit220 : ℕ := precomputed% 26775 0xfdab9d56c463d07f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 220)
    (fun v ↦ residualKernel.profStage1 v 220) 220)

/-- The check of the node `220`. -/
theorem nodeLit220_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 220)
      (fun v ↦ residualKernel.profStage1 v 220) 220 nodeLit220 = true := by
  decide +kernel

/-- The packed pairings at the node `221`. -/
def nodeLit221 : ℕ := precomputed% 26775 0x8c29dbea9694e076
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 221)
    (fun v ↦ residualKernel.profStage1 v 221) 221)

/-- The check of the node `221`. -/
theorem nodeLit221_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 221)
      (fun v ↦ residualKernel.profStage1 v 221) 221 nodeLit221 = true := by
  decide +kernel

/-- The packed pairings at the node `222`. -/
def nodeLit222 : ℕ := precomputed% 26775 0x96176b41ce2d2682
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 222)
    (fun v ↦ residualKernel.profStage1 v 222) 222)

/-- The check of the node `222`. -/
theorem nodeLit222_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 222)
      (fun v ↦ residualKernel.profStage1 v 222) 222 nodeLit222 = true := by
  decide +kernel

/-- The packed pairings at the node `223`. -/
def nodeLit223 : ℕ := precomputed% 26775 0x2e063776c77f7938
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 223)
    (fun v ↦ residualKernel.profStage1 v 223) 223)

/-- The check of the node `223`. -/
theorem nodeLit223_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 223)
      (fun v ↦ residualKernel.profStage1 v 223) 223 nodeLit223 = true := by
  decide +kernel

/-- The packed pairings at the node `224`. -/
def nodeLit224 : ℕ := precomputed% 26775 0xa646f2b8fd3b187f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 224)
    (fun v ↦ residualKernel.profStage1 v 224) 224)

/-- The check of the node `224`. -/
theorem nodeLit224_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 224)
      (fun v ↦ residualKernel.profStage1 v 224) 224 nodeLit224 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
