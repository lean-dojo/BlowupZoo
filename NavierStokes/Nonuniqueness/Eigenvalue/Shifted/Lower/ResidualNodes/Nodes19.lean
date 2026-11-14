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
# The residual pairings of the lower family at the nodes 285 to 299

For every node `j` of this range, `nodeLit285` to `nodeLit299` store the packed pairings of the 25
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

/-- The packed pairings at the node `285`. -/
def nodeLit285 : ℕ := precomputed% 26775 0xda25836ad5f6e9d1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 285)
    (fun v ↦ residualKernel.profStage1 v 285) 285)

/-- The check of the node `285`. -/
theorem nodeLit285_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 285)
      (fun v ↦ residualKernel.profStage1 v 285) 285 nodeLit285 = true := by
  decide +kernel

/-- The packed pairings at the node `286`. -/
def nodeLit286 : ℕ := precomputed% 26775 0x9db0e9b555205e3a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 286)
    (fun v ↦ residualKernel.profStage1 v 286) 286)

/-- The check of the node `286`. -/
theorem nodeLit286_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 286)
      (fun v ↦ residualKernel.profStage1 v 286) 286 nodeLit286 = true := by
  decide +kernel

/-- The packed pairings at the node `287`. -/
def nodeLit287 : ℕ := precomputed% 26775 0x408432623005ce39
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 287)
    (fun v ↦ residualKernel.profStage1 v 287) 287)

/-- The check of the node `287`. -/
theorem nodeLit287_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 287)
      (fun v ↦ residualKernel.profStage1 v 287) 287 nodeLit287 = true := by
  decide +kernel

/-- The packed pairings at the node `288`. -/
def nodeLit288 : ℕ := precomputed% 26775 0x652d0ba9631c5fcc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 288)
    (fun v ↦ residualKernel.profStage1 v 288) 288)

/-- The check of the node `288`. -/
theorem nodeLit288_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 288)
      (fun v ↦ residualKernel.profStage1 v 288) 288 nodeLit288 = true := by
  decide +kernel

/-- The packed pairings at the node `289`. -/
def nodeLit289 : ℕ := precomputed% 26775 0x317939713c728741
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 289)
    (fun v ↦ residualKernel.profStage1 v 289) 289)

/-- The check of the node `289`. -/
theorem nodeLit289_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 289)
      (fun v ↦ residualKernel.profStage1 v 289) 289 nodeLit289 = true := by
  decide +kernel

/-- The packed pairings at the node `290`. -/
def nodeLit290 : ℕ := precomputed% 26775 0x1af7d312e72a4a46
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 290)
    (fun v ↦ residualKernel.profStage1 v 290) 290)

/-- The check of the node `290`. -/
theorem nodeLit290_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 290)
      (fun v ↦ residualKernel.profStage1 v 290) 290 nodeLit290 = true := by
  decide +kernel

/-- The packed pairings at the node `291`. -/
def nodeLit291 : ℕ := precomputed% 26775 0xef7b23626d142b34
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 291)
    (fun v ↦ residualKernel.profStage1 v 291) 291)

/-- The check of the node `291`. -/
theorem nodeLit291_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 291)
      (fun v ↦ residualKernel.profStage1 v 291) 291 nodeLit291 = true := by
  decide +kernel

/-- The packed pairings at the node `292`. -/
def nodeLit292 : ℕ := precomputed% 26775 0x80a011d64f7b5add
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 292)
    (fun v ↦ residualKernel.profStage1 v 292) 292)

/-- The check of the node `292`. -/
theorem nodeLit292_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 292)
      (fun v ↦ residualKernel.profStage1 v 292) 292 nodeLit292 = true := by
  decide +kernel

/-- The packed pairings at the node `293`. -/
def nodeLit293 : ℕ := precomputed% 26775 0x2d73f04a259954bf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 293)
    (fun v ↦ residualKernel.profStage1 v 293) 293)

/-- The check of the node `293`. -/
theorem nodeLit293_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 293)
      (fun v ↦ residualKernel.profStage1 v 293) 293 nodeLit293 = true := by
  decide +kernel

/-- The packed pairings at the node `294`. -/
def nodeLit294 : ℕ := precomputed% 26775 0xb1dbf7e77c6edbb6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 294)
    (fun v ↦ residualKernel.profStage1 v 294) 294)

/-- The check of the node `294`. -/
theorem nodeLit294_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 294)
      (fun v ↦ residualKernel.profStage1 v 294) 294 nodeLit294 = true := by
  decide +kernel

/-- The packed pairings at the node `295`. -/
def nodeLit295 : ℕ := precomputed% 26775 0x49cd54e8c823cfb8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 295)
    (fun v ↦ residualKernel.profStage1 v 295) 295)

/-- The check of the node `295`. -/
theorem nodeLit295_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 295)
      (fun v ↦ residualKernel.profStage1 v 295) 295 nodeLit295 = true := by
  decide +kernel

/-- The packed pairings at the node `296`. -/
def nodeLit296 : ℕ := precomputed% 26775 0xc441dbbc886e0f4d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 296)
    (fun v ↦ residualKernel.profStage1 v 296) 296)

/-- The check of the node `296`. -/
theorem nodeLit296_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 296)
      (fun v ↦ residualKernel.profStage1 v 296) 296 nodeLit296 = true := by
  decide +kernel

/-- The packed pairings at the node `297`. -/
def nodeLit297 : ℕ := precomputed% 26775 0x1df471d6bb4daeae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 297)
    (fun v ↦ residualKernel.profStage1 v 297) 297)

/-- The check of the node `297`. -/
theorem nodeLit297_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 297)
      (fun v ↦ residualKernel.profStage1 v 297) 297 nodeLit297 = true := by
  decide +kernel

/-- The packed pairings at the node `298`. -/
def nodeLit298 : ℕ := precomputed% 26775 0x0811409a316e4ffb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 298)
    (fun v ↦ residualKernel.profStage1 v 298) 298)

/-- The check of the node `298`. -/
theorem nodeLit298_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 298)
      (fun v ↦ residualKernel.profStage1 v 298) 298 nodeLit298 = true := by
  decide +kernel

/-- The packed pairings at the node `299`. -/
def nodeLit299 : ℕ := precomputed% 26775 0xd4fab00844e2d2f9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 299)
    (fun v ↦ residualKernel.profStage1 v 299) 299)

/-- The check of the node `299`. -/
theorem nodeLit299_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 299)
      (fun v ↦ residualKernel.profStage1 v 299) 299 nodeLit299 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
