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
# The residual pairings at the nodes 500 to 524

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `500`. -/
def resNode500 : ℕ := precomputed% 26775 0x75650f519db403e1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 500)
    (fun v ↦ residualKernel.profStage1 v 500) 500)

/-- At `β = 500π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode500`. -/
theorem resNode500_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 500)
      (fun v ↦ residualKernel.profStage1 v 500) 500 resNode500 = true := by
  decide +kernel

/-- The packed pairings at the node `501`. -/
def resNode501 : ℕ := precomputed% 26775 0x8e1c6ac9e562afe5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 501)
    (fun v ↦ residualKernel.profStage1 v 501) 501)

/-- At `β = 501π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode501`. -/
theorem resNode501_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 501)
      (fun v ↦ residualKernel.profStage1 v 501) 501 resNode501 = true := by
  decide +kernel

/-- The packed pairings at the node `502`. -/
def resNode502 : ℕ := precomputed% 26775 0x4223e93ed6f3038d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 502)
    (fun v ↦ residualKernel.profStage1 v 502) 502)

/-- At `β = 502π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode502`. -/
theorem resNode502_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 502)
      (fun v ↦ residualKernel.profStage1 v 502) 502 resNode502 = true := by
  decide +kernel

/-- The packed pairings at the node `503`. -/
def resNode503 : ℕ := precomputed% 26775 0xf1413d8b264e13bd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 503)
    (fun v ↦ residualKernel.profStage1 v 503) 503)

/-- At `β = 503π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode503`. -/
theorem resNode503_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 503)
      (fun v ↦ residualKernel.profStage1 v 503) 503 resNode503 = true := by
  decide +kernel

/-- The packed pairings at the node `504`. -/
def resNode504 : ℕ := precomputed% 26775 0x1c8e28a478867f2b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 504)
    (fun v ↦ residualKernel.profStage1 v 504) 504)

/-- At `β = 504π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode504`. -/
theorem resNode504_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 504)
      (fun v ↦ residualKernel.profStage1 v 504) 504 resNode504 = true := by
  decide +kernel

/-- The packed pairings at the node `505`. -/
def resNode505 : ℕ := precomputed% 26775 0xbf7b0b88c382b599
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 505)
    (fun v ↦ residualKernel.profStage1 v 505) 505)

/-- At `β = 505π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode505`. -/
theorem resNode505_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 505)
      (fun v ↦ residualKernel.profStage1 v 505) 505 resNode505 = true := by
  decide +kernel

/-- The packed pairings at the node `506`. -/
def resNode506 : ℕ := precomputed% 26775 0x79f825fdfe5bf251
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 506)
    (fun v ↦ residualKernel.profStage1 v 506) 506)

/-- At `β = 506π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode506`. -/
theorem resNode506_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 506)
      (fun v ↦ residualKernel.profStage1 v 506) 506 resNode506 = true := by
  decide +kernel

/-- The packed pairings at the node `507`. -/
def resNode507 : ℕ := precomputed% 26775 0xfc7a712bf6ddc8a3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 507)
    (fun v ↦ residualKernel.profStage1 v 507) 507)

/-- At `β = 507π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode507`. -/
theorem resNode507_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 507)
      (fun v ↦ residualKernel.profStage1 v 507) 507 resNode507 = true := by
  decide +kernel

/-- The packed pairings at the node `508`. -/
def resNode508 : ℕ := precomputed% 26775 0x13d8af5fba4f6c59
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 508)
    (fun v ↦ residualKernel.profStage1 v 508) 508)

/-- At `β = 508π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode508`. -/
theorem resNode508_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 508)
      (fun v ↦ residualKernel.profStage1 v 508) 508 resNode508 = true := by
  decide +kernel

/-- The packed pairings at the node `509`. -/
def resNode509 : ℕ := precomputed% 26775 0x9fef2d625d603923
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 509)
    (fun v ↦ residualKernel.profStage1 v 509) 509)

/-- At `β = 509π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode509`. -/
theorem resNode509_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 509)
      (fun v ↦ residualKernel.profStage1 v 509) 509 resNode509 = true := by
  decide +kernel

/-- The packed pairings at the node `510`. -/
def resNode510 : ℕ := precomputed% 26775 0x9d5ffc7cd79c631a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 510)
    (fun v ↦ residualKernel.profStage1 v 510) 510)

/-- At `β = 510π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode510`. -/
theorem resNode510_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 510)
      (fun v ↦ residualKernel.profStage1 v 510) 510 resNode510 = true := by
  decide +kernel

/-- The packed pairings at the node `511`. -/
def resNode511 : ℕ := precomputed% 26775 0x1ef9375ee7582aaf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 511)
    (fun v ↦ residualKernel.profStage1 v 511) 511)

/-- At `β = 511π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode511`. -/
theorem resNode511_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 511)
      (fun v ↦ residualKernel.profStage1 v 511) 511 resNode511 = true := by
  decide +kernel

/-- The packed pairings at the node `512`. -/
def resNode512 : ℕ := precomputed% 26775 0xf13f56d29a95f5d0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 512)
    (fun v ↦ residualKernel.profStage1 v 512) 512)

/-- At `β = 512π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode512`. -/
theorem resNode512_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 512)
      (fun v ↦ residualKernel.profStage1 v 512) 512 resNode512 = true := by
  decide +kernel

/-- The packed pairings at the node `513`. -/
def resNode513 : ℕ := precomputed% 26775 0xda8f59f4f4831d2c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 513)
    (fun v ↦ residualKernel.profStage1 v 513) 513)

/-- At `β = 513π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode513`. -/
theorem resNode513_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 513)
      (fun v ↦ residualKernel.profStage1 v 513) 513 resNode513 = true := by
  decide +kernel

/-- The packed pairings at the node `514`. -/
def resNode514 : ℕ := precomputed% 26775 0xb11b7d04a00155d5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 514)
    (fun v ↦ residualKernel.profStage1 v 514) 514)

/-- At `β = 514π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode514`. -/
theorem resNode514_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 514)
      (fun v ↦ residualKernel.profStage1 v 514) 514 resNode514 = true := by
  decide +kernel

/-- The packed pairings at the node `515`. -/
def resNode515 : ℕ := precomputed% 26775 0xa53ebd345f9eccfa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 515)
    (fun v ↦ residualKernel.profStage1 v 515) 515)

/-- At `β = 515π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode515`. -/
theorem resNode515_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 515)
      (fun v ↦ residualKernel.profStage1 v 515) 515 resNode515 = true := by
  decide +kernel

/-- The packed pairings at the node `516`. -/
def resNode516 : ℕ := precomputed% 26775 0x5efc11b5daee4f21
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 516)
    (fun v ↦ residualKernel.profStage1 v 516) 516)

/-- At `β = 516π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode516`. -/
theorem resNode516_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 516)
      (fun v ↦ residualKernel.profStage1 v 516) 516 resNode516 = true := by
  decide +kernel

/-- The packed pairings at the node `517`. -/
def resNode517 : ℕ := precomputed% 26775 0x17d602208fc14138
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 517)
    (fun v ↦ residualKernel.profStage1 v 517) 517)

/-- At `β = 517π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode517`. -/
theorem resNode517_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 517)
      (fun v ↦ residualKernel.profStage1 v 517) 517 resNode517 = true := by
  decide +kernel

/-- The packed pairings at the node `518`. -/
def resNode518 : ℕ := precomputed% 26775 0x2fea553f81f960f4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 518)
    (fun v ↦ residualKernel.profStage1 v 518) 518)

/-- At `β = 518π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode518`. -/
theorem resNode518_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 518)
      (fun v ↦ residualKernel.profStage1 v 518) 518 resNode518 = true := by
  decide +kernel

/-- The packed pairings at the node `519`. -/
def resNode519 : ℕ := precomputed% 26775 0x0d0b8fffe2339ea1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 519)
    (fun v ↦ residualKernel.profStage1 v 519) 519)

/-- At `β = 519π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode519`. -/
theorem resNode519_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 519)
      (fun v ↦ residualKernel.profStage1 v 519) 519 resNode519 = true := by
  decide +kernel

/-- The packed pairings at the node `520`. -/
def resNode520 : ℕ := precomputed% 26775 0x6f40bbd9dab97c33
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 520)
    (fun v ↦ residualKernel.profStage1 v 520) 520)

/-- At `β = 520π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode520`. -/
theorem resNode520_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 520)
      (fun v ↦ residualKernel.profStage1 v 520) 520 resNode520 = true := by
  decide +kernel

/-- The packed pairings at the node `521`. -/
def resNode521 : ℕ := precomputed% 26775 0x93421e94b904623c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 521)
    (fun v ↦ residualKernel.profStage1 v 521) 521)

/-- At `β = 521π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode521`. -/
theorem resNode521_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 521)
      (fun v ↦ residualKernel.profStage1 v 521) 521 resNode521 = true := by
  decide +kernel

/-- The packed pairings at the node `522`. -/
def resNode522 : ℕ := precomputed% 26775 0x341bb91972b7f53e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 522)
    (fun v ↦ residualKernel.profStage1 v 522) 522)

/-- At `β = 522π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode522`. -/
theorem resNode522_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 522)
      (fun v ↦ residualKernel.profStage1 v 522) 522 resNode522 = true := by
  decide +kernel

/-- The packed pairings at the node `523`. -/
def resNode523 : ℕ := precomputed% 26775 0x262fec9a602f11ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 523)
    (fun v ↦ residualKernel.profStage1 v 523) 523)

/-- At `β = 523π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode523`. -/
theorem resNode523_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 523)
      (fun v ↦ residualKernel.profStage1 v 523) 523 resNode523 = true := by
  decide +kernel

/-- The packed pairings at the node `524`. -/
def resNode524 : ℕ := precomputed% 26775 0x8b5c547c62a60dfc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 524)
    (fun v ↦ residualKernel.profStage1 v 524) 524)

/-- At `β = 524π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode524`. -/
theorem resNode524_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 524)
      (fun v ↦ residualKernel.profStage1 v 524) 524 resNode524 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
