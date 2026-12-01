/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.ResidualInstance -- shake: keep

/-!
# The residual pairings at the nodes 275 to 299

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `275`. -/
def resNode275 : ℕ := precomputed% 26775 0x7483bd4a1cf4eb7b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 275)
    (fun v ↦ residualKernel.profStage1 v 275) 275)

/-- At `β = 275π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode275`. -/
theorem resNode275_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 275)
      (fun v ↦ residualKernel.profStage1 v 275) 275 resNode275 = true := by
  decide +kernel

/-- The packed pairings at the node `276`. -/
def resNode276 : ℕ := precomputed% 26775 0x9bb2aa71eea74ed1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 276)
    (fun v ↦ residualKernel.profStage1 v 276) 276)

/-- At `β = 276π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode276`. -/
theorem resNode276_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 276)
      (fun v ↦ residualKernel.profStage1 v 276) 276 resNode276 = true := by
  decide +kernel

/-- The packed pairings at the node `277`. -/
def resNode277 : ℕ := precomputed% 26775 0xcf4b9211a02eb923
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 277)
    (fun v ↦ residualKernel.profStage1 v 277) 277)

/-- At `β = 277π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode277`. -/
theorem resNode277_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 277)
      (fun v ↦ residualKernel.profStage1 v 277) 277 resNode277 = true := by
  decide +kernel

/-- The packed pairings at the node `278`. -/
def resNode278 : ℕ := precomputed% 26775 0xb6f242ad7dc6e57d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 278)
    (fun v ↦ residualKernel.profStage1 v 278) 278)

/-- At `β = 278π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode278`. -/
theorem resNode278_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 278)
      (fun v ↦ residualKernel.profStage1 v 278) 278 resNode278 = true := by
  decide +kernel

/-- The packed pairings at the node `279`. -/
def resNode279 : ℕ := precomputed% 26775 0xf32eed91f4a80b4a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 279)
    (fun v ↦ residualKernel.profStage1 v 279) 279)

/-- At `β = 279π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode279`. -/
theorem resNode279_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 279)
      (fun v ↦ residualKernel.profStage1 v 279) 279 resNode279 = true := by
  decide +kernel

/-- The packed pairings at the node `280`. -/
def resNode280 : ℕ := precomputed% 26775 0x0dc44649db16107f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 280)
    (fun v ↦ residualKernel.profStage1 v 280) 280)

/-- At `β = 280π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode280`. -/
theorem resNode280_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 280)
      (fun v ↦ residualKernel.profStage1 v 280) 280 resNode280 = true := by
  decide +kernel

/-- The packed pairings at the node `281`. -/
def resNode281 : ℕ := precomputed% 26775 0x8e1378531e87bd5d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 281)
    (fun v ↦ residualKernel.profStage1 v 281) 281)

/-- At `β = 281π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode281`. -/
theorem resNode281_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 281)
      (fun v ↦ residualKernel.profStage1 v 281) 281 resNode281 = true := by
  decide +kernel

/-- The packed pairings at the node `282`. -/
def resNode282 : ℕ := precomputed% 26775 0x0de39f12333d81c2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 282)
    (fun v ↦ residualKernel.profStage1 v 282) 282)

/-- At `β = 282π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode282`. -/
theorem resNode282_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 282)
      (fun v ↦ residualKernel.profStage1 v 282) 282 resNode282 = true := by
  decide +kernel

/-- The packed pairings at the node `283`. -/
def resNode283 : ℕ := precomputed% 26775 0x6f67be2c6acd08a2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 283)
    (fun v ↦ residualKernel.profStage1 v 283) 283)

/-- At `β = 283π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode283`. -/
theorem resNode283_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 283)
      (fun v ↦ residualKernel.profStage1 v 283) 283 resNode283 = true := by
  decide +kernel

/-- The packed pairings at the node `284`. -/
def resNode284 : ℕ := precomputed% 26775 0xd59ba72b36c80f35
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 284)
    (fun v ↦ residualKernel.profStage1 v 284) 284)

/-- At `β = 284π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode284`. -/
theorem resNode284_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 284)
      (fun v ↦ residualKernel.profStage1 v 284) 284 resNode284 = true := by
  decide +kernel

/-- The packed pairings at the node `285`. -/
def resNode285 : ℕ := precomputed% 26775 0x6c5c3b0fb2c2af04
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 285)
    (fun v ↦ residualKernel.profStage1 v 285) 285)

/-- At `β = 285π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode285`. -/
theorem resNode285_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 285)
      (fun v ↦ residualKernel.profStage1 v 285) 285 resNode285 = true := by
  decide +kernel

/-- The packed pairings at the node `286`. -/
def resNode286 : ℕ := precomputed% 26775 0xf436e8e6d6ea842b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 286)
    (fun v ↦ residualKernel.profStage1 v 286) 286)

/-- At `β = 286π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode286`. -/
theorem resNode286_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 286)
      (fun v ↦ residualKernel.profStage1 v 286) 286 resNode286 = true := by
  decide +kernel

/-- The packed pairings at the node `287`. -/
def resNode287 : ℕ := precomputed% 26775 0x9e0f6ef30d268fde
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 287)
    (fun v ↦ residualKernel.profStage1 v 287) 287)

/-- At `β = 287π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode287`. -/
theorem resNode287_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 287)
      (fun v ↦ residualKernel.profStage1 v 287) 287 resNode287 = true := by
  decide +kernel

/-- The packed pairings at the node `288`. -/
def resNode288 : ℕ := precomputed% 26775 0xed8b8ee11fafdd61
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 288)
    (fun v ↦ residualKernel.profStage1 v 288) 288)

/-- At `β = 288π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode288`. -/
theorem resNode288_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 288)
      (fun v ↦ residualKernel.profStage1 v 288) 288 resNode288 = true := by
  decide +kernel

/-- The packed pairings at the node `289`. -/
def resNode289 : ℕ := precomputed% 26775 0x68d577af91029372
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 289)
    (fun v ↦ residualKernel.profStage1 v 289) 289)

/-- At `β = 289π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode289`. -/
theorem resNode289_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 289)
      (fun v ↦ residualKernel.profStage1 v 289) 289 resNode289 = true := by
  decide +kernel

/-- The packed pairings at the node `290`. -/
def resNode290 : ℕ := precomputed% 26775 0xa3802fddc5c3b96d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 290)
    (fun v ↦ residualKernel.profStage1 v 290) 290)

/-- At `β = 290π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode290`. -/
theorem resNode290_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 290)
      (fun v ↦ residualKernel.profStage1 v 290) 290 resNode290 = true := by
  decide +kernel

/-- The packed pairings at the node `291`. -/
def resNode291 : ℕ := precomputed% 26775 0x09a0215de14e1d26
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 291)
    (fun v ↦ residualKernel.profStage1 v 291) 291)

/-- At `β = 291π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode291`. -/
theorem resNode291_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 291)
      (fun v ↦ residualKernel.profStage1 v 291) 291 resNode291 = true := by
  decide +kernel

/-- The packed pairings at the node `292`. -/
def resNode292 : ℕ := precomputed% 26775 0xb2f77e66d559ae04
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 292)
    (fun v ↦ residualKernel.profStage1 v 292) 292)

/-- At `β = 292π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode292`. -/
theorem resNode292_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 292)
      (fun v ↦ residualKernel.profStage1 v 292) 292 resNode292 = true := by
  decide +kernel

/-- The packed pairings at the node `293`. -/
def resNode293 : ℕ := precomputed% 26775 0xdb6bd4f9bdfd6657
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 293)
    (fun v ↦ residualKernel.profStage1 v 293) 293)

/-- At `β = 293π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode293`. -/
theorem resNode293_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 293)
      (fun v ↦ residualKernel.profStage1 v 293) 293 resNode293 = true := by
  decide +kernel

/-- The packed pairings at the node `294`. -/
def resNode294 : ℕ := precomputed% 26775 0xa08da9cd35c2b6ee
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 294)
    (fun v ↦ residualKernel.profStage1 v 294) 294)

/-- At `β = 294π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode294`. -/
theorem resNode294_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 294)
      (fun v ↦ residualKernel.profStage1 v 294) 294 resNode294 = true := by
  decide +kernel

/-- The packed pairings at the node `295`. -/
def resNode295 : ℕ := precomputed% 26775 0xe7b0a190b67a15c3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 295)
    (fun v ↦ residualKernel.profStage1 v 295) 295)

/-- At `β = 295π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode295`. -/
theorem resNode295_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 295)
      (fun v ↦ residualKernel.profStage1 v 295) 295 resNode295 = true := by
  decide +kernel

/-- The packed pairings at the node `296`. -/
def resNode296 : ℕ := precomputed% 26775 0x1abdae607a5adee6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 296)
    (fun v ↦ residualKernel.profStage1 v 296) 296)

/-- At `β = 296π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode296`. -/
theorem resNode296_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 296)
      (fun v ↦ residualKernel.profStage1 v 296) 296 resNode296 = true := by
  decide +kernel

/-- The packed pairings at the node `297`. -/
def resNode297 : ℕ := precomputed% 26775 0x6c2f02e53045ba90
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 297)
    (fun v ↦ residualKernel.profStage1 v 297) 297)

/-- At `β = 297π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode297`. -/
theorem resNode297_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 297)
      (fun v ↦ residualKernel.profStage1 v 297) 297 resNode297 = true := by
  decide +kernel

/-- The packed pairings at the node `298`. -/
def resNode298 : ℕ := precomputed% 26775 0xe5ded87e79bcfc38
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 298)
    (fun v ↦ residualKernel.profStage1 v 298) 298)

/-- At `β = 298π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode298`. -/
theorem resNode298_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 298)
      (fun v ↦ residualKernel.profStage1 v 298) 298 resNode298 = true := by
  decide +kernel

/-- The packed pairings at the node `299`. -/
def resNode299 : ℕ := precomputed% 26775 0x26af50d9068d05d0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 299)
    (fun v ↦ residualKernel.profStage1 v 299) 299)

/-- At `β = 299π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode299`. -/
theorem resNode299_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 299)
      (fun v ↦ residualKernel.profStage1 v 299) 299 resNode299 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
