/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the upper family at the nodes 270 to 299

For every node `j` of this range, `nodeLit270` to `nodeLit299` store the packed pairings of the 25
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

/-- The packed pairings at the node `285`. -/
def nodeLit285 : ℕ := precomputed% 26775 0xa2f9de4996e06645
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 285)
    (fun v ↦ residualKernel.profStage1 v 285) 285)

/-- The check of the node `285`. -/
theorem nodeLit285_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 285)
      (fun v ↦ residualKernel.profStage1 v 285) 285 nodeLit285 = true := by
  decide +kernel

/-- The packed pairings at the node `286`. -/
def nodeLit286 : ℕ := precomputed% 26775 0xe78613ea65c3b2ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 286)
    (fun v ↦ residualKernel.profStage1 v 286) 286)

/-- The check of the node `286`. -/
theorem nodeLit286_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 286)
      (fun v ↦ residualKernel.profStage1 v 286) 286 nodeLit286 = true := by
  decide +kernel

/-- The packed pairings at the node `287`. -/
def nodeLit287 : ℕ := precomputed% 26775 0xc4f9646df3dca50f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 287)
    (fun v ↦ residualKernel.profStage1 v 287) 287)

/-- The check of the node `287`. -/
theorem nodeLit287_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 287)
      (fun v ↦ residualKernel.profStage1 v 287) 287 nodeLit287 = true := by
  decide +kernel

/-- The packed pairings at the node `288`. -/
def nodeLit288 : ℕ := precomputed% 26775 0x043a6c3ed4c7ce0c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 288)
    (fun v ↦ residualKernel.profStage1 v 288) 288)

/-- The check of the node `288`. -/
theorem nodeLit288_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 288)
      (fun v ↦ residualKernel.profStage1 v 288) 288 nodeLit288 = true := by
  decide +kernel

/-- The packed pairings at the node `289`. -/
def nodeLit289 : ℕ := precomputed% 26775 0x02ce75da37ba5806
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 289)
    (fun v ↦ residualKernel.profStage1 v 289) 289)

/-- The check of the node `289`. -/
theorem nodeLit289_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 289)
      (fun v ↦ residualKernel.profStage1 v 289) 289 nodeLit289 = true := by
  decide +kernel

/-- The packed pairings at the node `290`. -/
def nodeLit290 : ℕ := precomputed% 26775 0x324e78ffb2a6bae1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 290)
    (fun v ↦ residualKernel.profStage1 v 290) 290)

/-- The check of the node `290`. -/
theorem nodeLit290_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 290)
      (fun v ↦ residualKernel.profStage1 v 290) 290 nodeLit290 = true := by
  decide +kernel

/-- The packed pairings at the node `291`. -/
def nodeLit291 : ℕ := precomputed% 26775 0x874435e47049426f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 291)
    (fun v ↦ residualKernel.profStage1 v 291) 291)

/-- The check of the node `291`. -/
theorem nodeLit291_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 291)
      (fun v ↦ residualKernel.profStage1 v 291) 291 nodeLit291 = true := by
  decide +kernel

/-- The packed pairings at the node `292`. -/
def nodeLit292 : ℕ := precomputed% 26775 0x7ce5cf7afce5d0a3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 292)
    (fun v ↦ residualKernel.profStage1 v 292) 292)

/-- The check of the node `292`. -/
theorem nodeLit292_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 292)
      (fun v ↦ residualKernel.profStage1 v 292) 292 nodeLit292 = true := by
  decide +kernel

/-- The packed pairings at the node `293`. -/
def nodeLit293 : ℕ := precomputed% 26775 0x8baffce55df026bf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 293)
    (fun v ↦ residualKernel.profStage1 v 293) 293)

/-- The check of the node `293`. -/
theorem nodeLit293_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 293)
      (fun v ↦ residualKernel.profStage1 v 293) 293 nodeLit293 = true := by
  decide +kernel

/-- The packed pairings at the node `294`. -/
def nodeLit294 : ℕ := precomputed% 26775 0x4e39d41971792c07
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 294)
    (fun v ↦ residualKernel.profStage1 v 294) 294)

/-- The check of the node `294`. -/
theorem nodeLit294_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 294)
      (fun v ↦ residualKernel.profStage1 v 294) 294 nodeLit294 = true := by
  decide +kernel

/-- The packed pairings at the node `295`. -/
def nodeLit295 : ℕ := precomputed% 26775 0xca0993573534683d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 295)
    (fun v ↦ residualKernel.profStage1 v 295) 295)

/-- The check of the node `295`. -/
theorem nodeLit295_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 295)
      (fun v ↦ residualKernel.profStage1 v 295) 295 nodeLit295 = true := by
  decide +kernel

/-- The packed pairings at the node `296`. -/
def nodeLit296 : ℕ := precomputed% 26775 0xef7fec660e094f98
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 296)
    (fun v ↦ residualKernel.profStage1 v 296) 296)

/-- The check of the node `296`. -/
theorem nodeLit296_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 296)
      (fun v ↦ residualKernel.profStage1 v 296) 296 nodeLit296 = true := by
  decide +kernel

/-- The packed pairings at the node `297`. -/
def nodeLit297 : ℕ := precomputed% 26775 0x09d566e330aa0817
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 297)
    (fun v ↦ residualKernel.profStage1 v 297) 297)

/-- The check of the node `297`. -/
theorem nodeLit297_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 297)
      (fun v ↦ residualKernel.profStage1 v 297) 297 nodeLit297 = true := by
  decide +kernel

/-- The packed pairings at the node `298`. -/
def nodeLit298 : ℕ := precomputed% 26775 0xfac086f8c685860a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 298)
    (fun v ↦ residualKernel.profStage1 v 298) 298)

/-- The check of the node `298`. -/
theorem nodeLit298_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 298)
      (fun v ↦ residualKernel.profStage1 v 298) 298 nodeLit298 = true := by
  decide +kernel

/-- The packed pairings at the node `299`. -/
def nodeLit299 : ℕ := precomputed% 26775 0x02311d55a2bdde18
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 299)
    (fun v ↦ residualKernel.profStage1 v 299) 299)

/-- The check of the node `299`. -/
theorem nodeLit299_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 299)
      (fun v ↦ residualKernel.profStage1 v 299) 299 nodeLit299 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
