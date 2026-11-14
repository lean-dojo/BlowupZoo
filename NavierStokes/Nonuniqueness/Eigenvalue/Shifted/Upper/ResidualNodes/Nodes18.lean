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
# The residual pairings of the upper family at the nodes 270 to 284

For every node `j` of this range, `nodeLit270` to `nodeLit284` store the packed pairings of the 25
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

/-- The packed pairings at the node `270`. -/
def nodeLit270 : ℕ := precomputed% 26775 0xd57b15d901455f6e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 270)
    (fun v ↦ residualKernel.profStage1 v 270) 270)

/-- The check of the node `270`. -/
theorem nodeLit270_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 270)
      (fun v ↦ residualKernel.profStage1 v 270) 270 nodeLit270 = true := by
  decide +kernel

/-- The packed pairings at the node `271`. -/
def nodeLit271 : ℕ := precomputed% 26775 0x572d6d9f0d6ea91a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 271)
    (fun v ↦ residualKernel.profStage1 v 271) 271)

/-- The check of the node `271`. -/
theorem nodeLit271_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 271)
      (fun v ↦ residualKernel.profStage1 v 271) 271 nodeLit271 = true := by
  decide +kernel

/-- The packed pairings at the node `272`. -/
def nodeLit272 : ℕ := precomputed% 26775 0x384f74b813bdf68c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 272)
    (fun v ↦ residualKernel.profStage1 v 272) 272)

/-- The check of the node `272`. -/
theorem nodeLit272_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 272)
      (fun v ↦ residualKernel.profStage1 v 272) 272 nodeLit272 = true := by
  decide +kernel

/-- The packed pairings at the node `273`. -/
def nodeLit273 : ℕ := precomputed% 26775 0x3c927d3505cfc895
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 273)
    (fun v ↦ residualKernel.profStage1 v 273) 273)

/-- The check of the node `273`. -/
theorem nodeLit273_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 273)
      (fun v ↦ residualKernel.profStage1 v 273) 273 nodeLit273 = true := by
  decide +kernel

/-- The packed pairings at the node `274`. -/
def nodeLit274 : ℕ := precomputed% 26775 0x6ef7ebfba3ef5c05
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 274)
    (fun v ↦ residualKernel.profStage1 v 274) 274)

/-- The check of the node `274`. -/
theorem nodeLit274_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 274)
      (fun v ↦ residualKernel.profStage1 v 274) 274 nodeLit274 = true := by
  decide +kernel

/-- The packed pairings at the node `275`. -/
def nodeLit275 : ℕ := precomputed% 26775 0x9b84abcc77cc0163
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 275)
    (fun v ↦ residualKernel.profStage1 v 275) 275)

/-- The check of the node `275`. -/
theorem nodeLit275_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 275)
      (fun v ↦ residualKernel.profStage1 v 275) 275 nodeLit275 = true := by
  decide +kernel

/-- The packed pairings at the node `276`. -/
def nodeLit276 : ℕ := precomputed% 26775 0x22236645c113a5fc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 276)
    (fun v ↦ residualKernel.profStage1 v 276) 276)

/-- The check of the node `276`. -/
theorem nodeLit276_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 276)
      (fun v ↦ residualKernel.profStage1 v 276) 276 nodeLit276 = true := by
  decide +kernel

/-- The packed pairings at the node `277`. -/
def nodeLit277 : ℕ := precomputed% 26775 0x0fcf4d25b7b8092f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 277)
    (fun v ↦ residualKernel.profStage1 v 277) 277)

/-- The check of the node `277`. -/
theorem nodeLit277_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 277)
      (fun v ↦ residualKernel.profStage1 v 277) 277 nodeLit277 = true := by
  decide +kernel

/-- The packed pairings at the node `278`. -/
def nodeLit278 : ℕ := precomputed% 26775 0x75d40332faa3bbd2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 278)
    (fun v ↦ residualKernel.profStage1 v 278) 278)

/-- The check of the node `278`. -/
theorem nodeLit278_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 278)
      (fun v ↦ residualKernel.profStage1 v 278) 278 nodeLit278 = true := by
  decide +kernel

/-- The packed pairings at the node `279`. -/
def nodeLit279 : ℕ := precomputed% 26775 0xc49ce6413d114fb3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 279)
    (fun v ↦ residualKernel.profStage1 v 279) 279)

/-- The check of the node `279`. -/
theorem nodeLit279_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 279)
      (fun v ↦ residualKernel.profStage1 v 279) 279 nodeLit279 = true := by
  decide +kernel

/-- The packed pairings at the node `280`. -/
def nodeLit280 : ℕ := precomputed% 26775 0x1a8faebfdedd5e3d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 280)
    (fun v ↦ residualKernel.profStage1 v 280) 280)

/-- The check of the node `280`. -/
theorem nodeLit280_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 280)
      (fun v ↦ residualKernel.profStage1 v 280) 280 nodeLit280 = true := by
  decide +kernel

/-- The packed pairings at the node `281`. -/
def nodeLit281 : ℕ := precomputed% 26775 0xa8c0a515646acdda
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 281)
    (fun v ↦ residualKernel.profStage1 v 281) 281)

/-- The check of the node `281`. -/
theorem nodeLit281_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 281)
      (fun v ↦ residualKernel.profStage1 v 281) 281 nodeLit281 = true := by
  decide +kernel

/-- The packed pairings at the node `282`. -/
def nodeLit282 : ℕ := precomputed% 26775 0xd5dc091d390ff5e6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 282)
    (fun v ↦ residualKernel.profStage1 v 282) 282)

/-- The check of the node `282`. -/
theorem nodeLit282_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 282)
      (fun v ↦ residualKernel.profStage1 v 282) 282 nodeLit282 = true := by
  decide +kernel

/-- The packed pairings at the node `283`. -/
def nodeLit283 : ℕ := precomputed% 26775 0x15e2d45efc06bb0d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 283)
    (fun v ↦ residualKernel.profStage1 v 283) 283)

/-- The check of the node `283`. -/
theorem nodeLit283_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 283)
      (fun v ↦ residualKernel.profStage1 v 283) 283 nodeLit283 = true := by
  decide +kernel

/-- The packed pairings at the node `284`. -/
def nodeLit284 : ℕ := precomputed% 26775 0x6f244ed8b5856520
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 284)
    (fun v ↦ residualKernel.profStage1 v 284) 284)

/-- The check of the node `284`. -/
theorem nodeLit284_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 284)
      (fun v ↦ residualKernel.profStage1 v 284) 284 nodeLit284 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
