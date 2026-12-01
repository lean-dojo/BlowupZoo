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
# The residual pairings at the nodes 425 to 449

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `425`. -/
def resNode425 : ℕ := precomputed% 26775 0x7cd7bbb5866a70dd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 425)
    (fun v ↦ residualKernel.profStage1 v 425) 425)

/-- At `β = 425π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode425`. -/
theorem resNode425_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 425)
      (fun v ↦ residualKernel.profStage1 v 425) 425 resNode425 = true := by
  decide +kernel

/-- The packed pairings at the node `426`. -/
def resNode426 : ℕ := precomputed% 26775 0x1d45d1f8613ce4a6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 426)
    (fun v ↦ residualKernel.profStage1 v 426) 426)

/-- At `β = 426π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode426`. -/
theorem resNode426_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 426)
      (fun v ↦ residualKernel.profStage1 v 426) 426 resNode426 = true := by
  decide +kernel

/-- The packed pairings at the node `427`. -/
def resNode427 : ℕ := precomputed% 26775 0x498ec9d2408d7e42
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 427)
    (fun v ↦ residualKernel.profStage1 v 427) 427)

/-- At `β = 427π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode427`. -/
theorem resNode427_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 427)
      (fun v ↦ residualKernel.profStage1 v 427) 427 resNode427 = true := by
  decide +kernel

/-- The packed pairings at the node `428`. -/
def resNode428 : ℕ := precomputed% 26775 0x0a8bf68af6aec983
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 428)
    (fun v ↦ residualKernel.profStage1 v 428) 428)

/-- At `β = 428π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode428`. -/
theorem resNode428_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 428)
      (fun v ↦ residualKernel.profStage1 v 428) 428 resNode428 = true := by
  decide +kernel

/-- The packed pairings at the node `429`. -/
def resNode429 : ℕ := precomputed% 26775 0xce18993430397955
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 429)
    (fun v ↦ residualKernel.profStage1 v 429) 429)

/-- At `β = 429π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode429`. -/
theorem resNode429_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 429)
      (fun v ↦ residualKernel.profStage1 v 429) 429 resNode429 = true := by
  decide +kernel

/-- The packed pairings at the node `430`. -/
def resNode430 : ℕ := precomputed% 26775 0x8e13ee02e203f332
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 430)
    (fun v ↦ residualKernel.profStage1 v 430) 430)

/-- At `β = 430π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode430`. -/
theorem resNode430_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 430)
      (fun v ↦ residualKernel.profStage1 v 430) 430 resNode430 = true := by
  decide +kernel

/-- The packed pairings at the node `431`. -/
def resNode431 : ℕ := precomputed% 26775 0x38cbdcf7d90625fa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 431)
    (fun v ↦ residualKernel.profStage1 v 431) 431)

/-- At `β = 431π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode431`. -/
theorem resNode431_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 431)
      (fun v ↦ residualKernel.profStage1 v 431) 431 resNode431 = true := by
  decide +kernel

/-- The packed pairings at the node `432`. -/
def resNode432 : ℕ := precomputed% 26775 0xce917e0f6e1ec88a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 432)
    (fun v ↦ residualKernel.profStage1 v 432) 432)

/-- At `β = 432π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode432`. -/
theorem resNode432_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 432)
      (fun v ↦ residualKernel.profStage1 v 432) 432 resNode432 = true := by
  decide +kernel

/-- The packed pairings at the node `433`. -/
def resNode433 : ℕ := precomputed% 26775 0xb08d4134cb0e269e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 433)
    (fun v ↦ residualKernel.profStage1 v 433) 433)

/-- At `β = 433π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode433`. -/
theorem resNode433_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 433)
      (fun v ↦ residualKernel.profStage1 v 433) 433 resNode433 = true := by
  decide +kernel

/-- The packed pairings at the node `434`. -/
def resNode434 : ℕ := precomputed% 26775 0x17b028a0309edbe4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 434)
    (fun v ↦ residualKernel.profStage1 v 434) 434)

/-- At `β = 434π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode434`. -/
theorem resNode434_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 434)
      (fun v ↦ residualKernel.profStage1 v 434) 434 resNode434 = true := by
  decide +kernel

/-- The packed pairings at the node `435`. -/
def resNode435 : ℕ := precomputed% 26775 0x13b83be4e36b8bbc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 435)
    (fun v ↦ residualKernel.profStage1 v 435) 435)

/-- At `β = 435π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode435`. -/
theorem resNode435_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 435)
      (fun v ↦ residualKernel.profStage1 v 435) 435 resNode435 = true := by
  decide +kernel

/-- The packed pairings at the node `436`. -/
def resNode436 : ℕ := precomputed% 26775 0xf824e976bd5c56ae
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 436)
    (fun v ↦ residualKernel.profStage1 v 436) 436)

/-- At `β = 436π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode436`. -/
theorem resNode436_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 436)
      (fun v ↦ residualKernel.profStage1 v 436) 436 resNode436 = true := by
  decide +kernel

/-- The packed pairings at the node `437`. -/
def resNode437 : ℕ := precomputed% 26775 0xa9c9f878399d1b49
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 437)
    (fun v ↦ residualKernel.profStage1 v 437) 437)

/-- At `β = 437π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode437`. -/
theorem resNode437_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 437)
      (fun v ↦ residualKernel.profStage1 v 437) 437 resNode437 = true := by
  decide +kernel

/-- The packed pairings at the node `438`. -/
def resNode438 : ℕ := precomputed% 26775 0x94600f501dfee170
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 438)
    (fun v ↦ residualKernel.profStage1 v 438) 438)

/-- At `β = 438π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode438`. -/
theorem resNode438_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 438)
      (fun v ↦ residualKernel.profStage1 v 438) 438 resNode438 = true := by
  decide +kernel

/-- The packed pairings at the node `439`. -/
def resNode439 : ℕ := precomputed% 26775 0x59192038512fbeff
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 439)
    (fun v ↦ residualKernel.profStage1 v 439) 439)

/-- At `β = 439π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode439`. -/
theorem resNode439_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 439)
      (fun v ↦ residualKernel.profStage1 v 439) 439 resNode439 = true := by
  decide +kernel

/-- The packed pairings at the node `440`. -/
def resNode440 : ℕ := precomputed% 26775 0x77a8f6a28a4a5867
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 440)
    (fun v ↦ residualKernel.profStage1 v 440) 440)

/-- At `β = 440π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode440`. -/
theorem resNode440_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 440)
      (fun v ↦ residualKernel.profStage1 v 440) 440 resNode440 = true := by
  decide +kernel

/-- The packed pairings at the node `441`. -/
def resNode441 : ℕ := precomputed% 26775 0xabc479bc78a02d56
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 441)
    (fun v ↦ residualKernel.profStage1 v 441) 441)

/-- At `β = 441π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode441`. -/
theorem resNode441_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 441)
      (fun v ↦ residualKernel.profStage1 v 441) 441 resNode441 = true := by
  decide +kernel

/-- The packed pairings at the node `442`. -/
def resNode442 : ℕ := precomputed% 26775 0x3ec463dd7d8dd6ad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 442)
    (fun v ↦ residualKernel.profStage1 v 442) 442)

/-- At `β = 442π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode442`. -/
theorem resNode442_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 442)
      (fun v ↦ residualKernel.profStage1 v 442) 442 resNode442 = true := by
  decide +kernel

/-- The packed pairings at the node `443`. -/
def resNode443 : ℕ := precomputed% 26775 0xe534a042b55d4b8a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 443)
    (fun v ↦ residualKernel.profStage1 v 443) 443)

/-- At `β = 443π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode443`. -/
theorem resNode443_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 443)
      (fun v ↦ residualKernel.profStage1 v 443) 443 resNode443 = true := by
  decide +kernel

/-- The packed pairings at the node `444`. -/
def resNode444 : ℕ := precomputed% 26775 0xff8f986b8ba0999d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 444)
    (fun v ↦ residualKernel.profStage1 v 444) 444)

/-- At `β = 444π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode444`. -/
theorem resNode444_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 444)
      (fun v ↦ residualKernel.profStage1 v 444) 444 resNode444 = true := by
  decide +kernel

/-- The packed pairings at the node `445`. -/
def resNode445 : ℕ := precomputed% 26775 0x7c2fb37718728f29
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 445)
    (fun v ↦ residualKernel.profStage1 v 445) 445)

/-- At `β = 445π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode445`. -/
theorem resNode445_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 445)
      (fun v ↦ residualKernel.profStage1 v 445) 445 resNode445 = true := by
  decide +kernel

/-- The packed pairings at the node `446`. -/
def resNode446 : ℕ := precomputed% 26775 0x0207e21b4e8e2222
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 446)
    (fun v ↦ residualKernel.profStage1 v 446) 446)

/-- At `β = 446π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode446`. -/
theorem resNode446_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 446)
      (fun v ↦ residualKernel.profStage1 v 446) 446 resNode446 = true := by
  decide +kernel

/-- The packed pairings at the node `447`. -/
def resNode447 : ℕ := precomputed% 26775 0xbe33c3a5612fa0f9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 447)
    (fun v ↦ residualKernel.profStage1 v 447) 447)

/-- At `β = 447π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode447`. -/
theorem resNode447_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 447)
      (fun v ↦ residualKernel.profStage1 v 447) 447 resNode447 = true := by
  decide +kernel

/-- The packed pairings at the node `448`. -/
def resNode448 : ℕ := precomputed% 26775 0x38290b7d86a83b3c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 448)
    (fun v ↦ residualKernel.profStage1 v 448) 448)

/-- At `β = 448π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode448`. -/
theorem resNode448_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 448)
      (fun v ↦ residualKernel.profStage1 v 448) 448 resNode448 = true := by
  decide +kernel

/-- The packed pairings at the node `449`. -/
def resNode449 : ℕ := precomputed% 26775 0xa18526d5ae8315a3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 449)
    (fun v ↦ residualKernel.profStage1 v 449) 449)

/-- At `β = 449π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode449`. -/
theorem resNode449_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 449)
      (fun v ↦ residualKernel.profStage1 v 449) 449 resNode449 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
