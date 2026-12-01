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
# The residual pairings at the nodes 400 to 424

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `400`. -/
def resNode400 : ℕ := precomputed% 26775 0xd48eb987678f3644
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 400)
    (fun v ↦ residualKernel.profStage1 v 400) 400)

/-- At `β = 400π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode400`. -/
theorem resNode400_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 400)
      (fun v ↦ residualKernel.profStage1 v 400) 400 resNode400 = true := by
  decide +kernel

/-- The packed pairings at the node `401`. -/
def resNode401 : ℕ := precomputed% 26775 0xe2d948e79e6d968f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 401)
    (fun v ↦ residualKernel.profStage1 v 401) 401)

/-- At `β = 401π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode401`. -/
theorem resNode401_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 401)
      (fun v ↦ residualKernel.profStage1 v 401) 401 resNode401 = true := by
  decide +kernel

/-- The packed pairings at the node `402`. -/
def resNode402 : ℕ := precomputed% 26775 0x4d10c06801111bf3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 402)
    (fun v ↦ residualKernel.profStage1 v 402) 402)

/-- At `β = 402π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode402`. -/
theorem resNode402_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 402)
      (fun v ↦ residualKernel.profStage1 v 402) 402 resNode402 = true := by
  decide +kernel

/-- The packed pairings at the node `403`. -/
def resNode403 : ℕ := precomputed% 26775 0x5f3db834ab586fd7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 403)
    (fun v ↦ residualKernel.profStage1 v 403) 403)

/-- At `β = 403π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode403`. -/
theorem resNode403_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 403)
      (fun v ↦ residualKernel.profStage1 v 403) 403 resNode403 = true := by
  decide +kernel

/-- The packed pairings at the node `404`. -/
def resNode404 : ℕ := precomputed% 26775 0x3361296035c5c9e3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 404)
    (fun v ↦ residualKernel.profStage1 v 404) 404)

/-- At `β = 404π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode404`. -/
theorem resNode404_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 404)
      (fun v ↦ residualKernel.profStage1 v 404) 404 resNode404 = true := by
  decide +kernel

/-- The packed pairings at the node `405`. -/
def resNode405 : ℕ := precomputed% 26775 0xa966831cfe995345
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 405)
    (fun v ↦ residualKernel.profStage1 v 405) 405)

/-- At `β = 405π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode405`. -/
theorem resNode405_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 405)
      (fun v ↦ residualKernel.profStage1 v 405) 405 resNode405 = true := by
  decide +kernel

/-- The packed pairings at the node `406`. -/
def resNode406 : ℕ := precomputed% 26775 0x76c2a809e4503ed2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 406)
    (fun v ↦ residualKernel.profStage1 v 406) 406)

/-- At `β = 406π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode406`. -/
theorem resNode406_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 406)
      (fun v ↦ residualKernel.profStage1 v 406) 406 resNode406 = true := by
  decide +kernel

/-- The packed pairings at the node `407`. -/
def resNode407 : ℕ := precomputed% 26775 0x2c5b313554f699ae
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 407)
    (fun v ↦ residualKernel.profStage1 v 407) 407)

/-- At `β = 407π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode407`. -/
theorem resNode407_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 407)
      (fun v ↦ residualKernel.profStage1 v 407) 407 resNode407 = true := by
  decide +kernel

/-- The packed pairings at the node `408`. -/
def resNode408 : ℕ := precomputed% 26775 0x3e98e22f9ae6c9e1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 408)
    (fun v ↦ residualKernel.profStage1 v 408) 408)

/-- At `β = 408π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode408`. -/
theorem resNode408_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 408)
      (fun v ↦ residualKernel.profStage1 v 408) 408 resNode408 = true := by
  decide +kernel

/-- The packed pairings at the node `409`. -/
def resNode409 : ℕ := precomputed% 26775 0x6b4da2c71590c887
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 409)
    (fun v ↦ residualKernel.profStage1 v 409) 409)

/-- At `β = 409π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode409`. -/
theorem resNode409_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 409)
      (fun v ↦ residualKernel.profStage1 v 409) 409 resNode409 = true := by
  decide +kernel

/-- The packed pairings at the node `410`. -/
def resNode410 : ℕ := precomputed% 26775 0x3e800baaf1b65bb5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 410)
    (fun v ↦ residualKernel.profStage1 v 410) 410)

/-- At `β = 410π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode410`. -/
theorem resNode410_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 410)
      (fun v ↦ residualKernel.profStage1 v 410) 410 resNode410 = true := by
  decide +kernel

/-- The packed pairings at the node `411`. -/
def resNode411 : ℕ := precomputed% 26775 0x9c97e3283685afa2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 411)
    (fun v ↦ residualKernel.profStage1 v 411) 411)

/-- At `β = 411π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode411`. -/
theorem resNode411_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 411)
      (fun v ↦ residualKernel.profStage1 v 411) 411 resNode411 = true := by
  decide +kernel

/-- The packed pairings at the node `412`. -/
def resNode412 : ℕ := precomputed% 26775 0xa967283d49d6467e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 412)
    (fun v ↦ residualKernel.profStage1 v 412) 412)

/-- At `β = 412π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode412`. -/
theorem resNode412_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 412)
      (fun v ↦ residualKernel.profStage1 v 412) 412 resNode412 = true := by
  decide +kernel

/-- The packed pairings at the node `413`. -/
def resNode413 : ℕ := precomputed% 26775 0xbf13f35f58f8aa31
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 413)
    (fun v ↦ residualKernel.profStage1 v 413) 413)

/-- At `β = 413π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode413`. -/
theorem resNode413_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 413)
      (fun v ↦ residualKernel.profStage1 v 413) 413 resNode413 = true := by
  decide +kernel

/-- The packed pairings at the node `414`. -/
def resNode414 : ℕ := precomputed% 26775 0xd931904af28d8f76
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 414)
    (fun v ↦ residualKernel.profStage1 v 414) 414)

/-- At `β = 414π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode414`. -/
theorem resNode414_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 414)
      (fun v ↦ residualKernel.profStage1 v 414) 414 resNode414 = true := by
  decide +kernel

/-- The packed pairings at the node `415`. -/
def resNode415 : ℕ := precomputed% 26775 0x5020ecfa51b8e95b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 415)
    (fun v ↦ residualKernel.profStage1 v 415) 415)

/-- At `β = 415π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode415`. -/
theorem resNode415_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 415)
      (fun v ↦ residualKernel.profStage1 v 415) 415 resNode415 = true := by
  decide +kernel

/-- The packed pairings at the node `416`. -/
def resNode416 : ℕ := precomputed% 26775 0x7c2dd969da5ae3cd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 416)
    (fun v ↦ residualKernel.profStage1 v 416) 416)

/-- At `β = 416π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode416`. -/
theorem resNode416_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 416)
      (fun v ↦ residualKernel.profStage1 v 416) 416 resNode416 = true := by
  decide +kernel

/-- The packed pairings at the node `417`. -/
def resNode417 : ℕ := precomputed% 26775 0x26cb238a43a0c170
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 417)
    (fun v ↦ residualKernel.profStage1 v 417) 417)

/-- At `β = 417π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode417`. -/
theorem resNode417_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 417)
      (fun v ↦ residualKernel.profStage1 v 417) 417 resNode417 = true := by
  decide +kernel

/-- The packed pairings at the node `418`. -/
def resNode418 : ℕ := precomputed% 26775 0x963f6fb701831465
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 418)
    (fun v ↦ residualKernel.profStage1 v 418) 418)

/-- At `β = 418π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode418`. -/
theorem resNode418_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 418)
      (fun v ↦ residualKernel.profStage1 v 418) 418 resNode418 = true := by
  decide +kernel

/-- The packed pairings at the node `419`. -/
def resNode419 : ℕ := precomputed% 26775 0xd0c6a44894bfac51
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 419)
    (fun v ↦ residualKernel.profStage1 v 419) 419)

/-- At `β = 419π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode419`. -/
theorem resNode419_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 419)
      (fun v ↦ residualKernel.profStage1 v 419) 419 resNode419 = true := by
  decide +kernel

/-- The packed pairings at the node `420`. -/
def resNode420 : ℕ := precomputed% 26775 0xc1d003716ab392f5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 420)
    (fun v ↦ residualKernel.profStage1 v 420) 420)

/-- At `β = 420π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode420`. -/
theorem resNode420_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 420)
      (fun v ↦ residualKernel.profStage1 v 420) 420 resNode420 = true := by
  decide +kernel

/-- The packed pairings at the node `421`. -/
def resNode421 : ℕ := precomputed% 26775 0xd263d5be623802f8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 421)
    (fun v ↦ residualKernel.profStage1 v 421) 421)

/-- At `β = 421π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode421`. -/
theorem resNode421_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 421)
      (fun v ↦ residualKernel.profStage1 v 421) 421 resNode421 = true := by
  decide +kernel

/-- The packed pairings at the node `422`. -/
def resNode422 : ℕ := precomputed% 26775 0xce8fbdb88351916e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 422)
    (fun v ↦ residualKernel.profStage1 v 422) 422)

/-- At `β = 422π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode422`. -/
theorem resNode422_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 422)
      (fun v ↦ residualKernel.profStage1 v 422) 422 resNode422 = true := by
  decide +kernel

/-- The packed pairings at the node `423`. -/
def resNode423 : ℕ := precomputed% 26775 0xc88dc5125974136d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 423)
    (fun v ↦ residualKernel.profStage1 v 423) 423)

/-- At `β = 423π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode423`. -/
theorem resNode423_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 423)
      (fun v ↦ residualKernel.profStage1 v 423) 423 resNode423 = true := by
  decide +kernel

/-- The packed pairings at the node `424`. -/
def resNode424 : ℕ := precomputed% 26775 0xbf01b5855ea93e02
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 424)
    (fun v ↦ residualKernel.profStage1 v 424) 424)

/-- At `β = 424π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode424`. -/
theorem resNode424_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 424)
      (fun v ↦ residualKernel.profStage1 v 424) 424 resNode424 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
