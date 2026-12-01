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
# The residual pairings at the nodes 600 to 624

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `600`. -/
def resNode600 : ℕ := precomputed% 26775 0x33480eae66d48890
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 600)
    (fun v ↦ residualKernel.profStage1 v 600) 600)

/-- At `β = 600π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode600`. -/
theorem resNode600_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 600)
      (fun v ↦ residualKernel.profStage1 v 600) 600 resNode600 = true := by
  decide +kernel

/-- The packed pairings at the node `601`. -/
def resNode601 : ℕ := precomputed% 26775 0xa7f5d8a83abf8863
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 601)
    (fun v ↦ residualKernel.profStage1 v 601) 601)

/-- At `β = 601π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode601`. -/
theorem resNode601_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 601)
      (fun v ↦ residualKernel.profStage1 v 601) 601 resNode601 = true := by
  decide +kernel

/-- The packed pairings at the node `602`. -/
def resNode602 : ℕ := precomputed% 26775 0x93a5de8da9af7f1f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 602)
    (fun v ↦ residualKernel.profStage1 v 602) 602)

/-- At `β = 602π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode602`. -/
theorem resNode602_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 602)
      (fun v ↦ residualKernel.profStage1 v 602) 602 resNode602 = true := by
  decide +kernel

/-- The packed pairings at the node `603`. -/
def resNode603 : ℕ := precomputed% 26775 0xaceef0db23d561b2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 603)
    (fun v ↦ residualKernel.profStage1 v 603) 603)

/-- At `β = 603π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode603`. -/
theorem resNode603_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 603)
      (fun v ↦ residualKernel.profStage1 v 603) 603 resNode603 = true := by
  decide +kernel

/-- The packed pairings at the node `604`. -/
def resNode604 : ℕ := precomputed% 26775 0x2bfc376d7fe8e20f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 604)
    (fun v ↦ residualKernel.profStage1 v 604) 604)

/-- At `β = 604π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode604`. -/
theorem resNode604_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 604)
      (fun v ↦ residualKernel.profStage1 v 604) 604 resNode604 = true := by
  decide +kernel

/-- The packed pairings at the node `605`. -/
def resNode605 : ℕ := precomputed% 26775 0xa50c6da6445c50ef
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 605)
    (fun v ↦ residualKernel.profStage1 v 605) 605)

/-- At `β = 605π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode605`. -/
theorem resNode605_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 605)
      (fun v ↦ residualKernel.profStage1 v 605) 605 resNode605 = true := by
  decide +kernel

/-- The packed pairings at the node `606`. -/
def resNode606 : ℕ := precomputed% 26775 0x1631557aaa7d8cf8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 606)
    (fun v ↦ residualKernel.profStage1 v 606) 606)

/-- At `β = 606π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode606`. -/
theorem resNode606_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 606)
      (fun v ↦ residualKernel.profStage1 v 606) 606 resNode606 = true := by
  decide +kernel

/-- The packed pairings at the node `607`. -/
def resNode607 : ℕ := precomputed% 26775 0x277638935a2b41aa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 607)
    (fun v ↦ residualKernel.profStage1 v 607) 607)

/-- At `β = 607π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode607`. -/
theorem resNode607_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 607)
      (fun v ↦ residualKernel.profStage1 v 607) 607 resNode607 = true := by
  decide +kernel

/-- The packed pairings at the node `608`. -/
def resNode608 : ℕ := precomputed% 26775 0xc49edd3d237b53e4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 608)
    (fun v ↦ residualKernel.profStage1 v 608) 608)

/-- At `β = 608π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode608`. -/
theorem resNode608_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 608)
      (fun v ↦ residualKernel.profStage1 v 608) 608 resNode608 = true := by
  decide +kernel

/-- The packed pairings at the node `609`. -/
def resNode609 : ℕ := precomputed% 26775 0x95f440a3f8037a9b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 609)
    (fun v ↦ residualKernel.profStage1 v 609) 609)

/-- At `β = 609π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode609`. -/
theorem resNode609_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 609)
      (fun v ↦ residualKernel.profStage1 v 609) 609 resNode609 = true := by
  decide +kernel

/-- The packed pairings at the node `610`. -/
def resNode610 : ℕ := precomputed% 26775 0x47a8d0bcf3baeb04
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 610)
    (fun v ↦ residualKernel.profStage1 v 610) 610)

/-- At `β = 610π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode610`. -/
theorem resNode610_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 610)
      (fun v ↦ residualKernel.profStage1 v 610) 610 resNode610 = true := by
  decide +kernel

/-- The packed pairings at the node `611`. -/
def resNode611 : ℕ := precomputed% 26775 0x506d713c69156f1f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 611)
    (fun v ↦ residualKernel.profStage1 v 611) 611)

/-- At `β = 611π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode611`. -/
theorem resNode611_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 611)
      (fun v ↦ residualKernel.profStage1 v 611) 611 resNode611 = true := by
  decide +kernel

/-- The packed pairings at the node `612`. -/
def resNode612 : ℕ := precomputed% 26775 0x6806acd544d44ac8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 612)
    (fun v ↦ residualKernel.profStage1 v 612) 612)

/-- At `β = 612π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode612`. -/
theorem resNode612_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 612)
      (fun v ↦ residualKernel.profStage1 v 612) 612 resNode612 = true := by
  decide +kernel

/-- The packed pairings at the node `613`. -/
def resNode613 : ℕ := precomputed% 26775 0x6a6c98aa5c0c7397
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 613)
    (fun v ↦ residualKernel.profStage1 v 613) 613)

/-- At `β = 613π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode613`. -/
theorem resNode613_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 613)
      (fun v ↦ residualKernel.profStage1 v 613) 613 resNode613 = true := by
  decide +kernel

/-- The packed pairings at the node `614`. -/
def resNode614 : ℕ := precomputed% 26775 0xe0ee7a2834b22459
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 614)
    (fun v ↦ residualKernel.profStage1 v 614) 614)

/-- At `β = 614π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode614`. -/
theorem resNode614_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 614)
      (fun v ↦ residualKernel.profStage1 v 614) 614 resNode614 = true := by
  decide +kernel

/-- The packed pairings at the node `615`. -/
def resNode615 : ℕ := precomputed% 26775 0x1e85ce6d030927c4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 615)
    (fun v ↦ residualKernel.profStage1 v 615) 615)

/-- At `β = 615π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode615`. -/
theorem resNode615_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 615)
      (fun v ↦ residualKernel.profStage1 v 615) 615 resNode615 = true := by
  decide +kernel

/-- The packed pairings at the node `616`. -/
def resNode616 : ℕ := precomputed% 26775 0x8026620a96e5044e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 616)
    (fun v ↦ residualKernel.profStage1 v 616) 616)

/-- At `β = 616π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode616`. -/
theorem resNode616_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 616)
      (fun v ↦ residualKernel.profStage1 v 616) 616 resNode616 = true := by
  decide +kernel

/-- The packed pairings at the node `617`. -/
def resNode617 : ℕ := precomputed% 26775 0x73989698b3450c37
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 617)
    (fun v ↦ residualKernel.profStage1 v 617) 617)

/-- At `β = 617π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode617`. -/
theorem resNode617_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 617)
      (fun v ↦ residualKernel.profStage1 v 617) 617 resNode617 = true := by
  decide +kernel

/-- The packed pairings at the node `618`. -/
def resNode618 : ℕ := precomputed% 26775 0xdeccaec032ef87bf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 618)
    (fun v ↦ residualKernel.profStage1 v 618) 618)

/-- At `β = 618π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode618`. -/
theorem resNode618_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 618)
      (fun v ↦ residualKernel.profStage1 v 618) 618 resNode618 = true := by
  decide +kernel

/-- The packed pairings at the node `619`. -/
def resNode619 : ℕ := precomputed% 26775 0x81f82f1f869293ac
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 619)
    (fun v ↦ residualKernel.profStage1 v 619) 619)

/-- At `β = 619π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode619`. -/
theorem resNode619_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 619)
      (fun v ↦ residualKernel.profStage1 v 619) 619 resNode619 = true := by
  decide +kernel

/-- The packed pairings at the node `620`. -/
def resNode620 : ℕ := precomputed% 26775 0x311f9a7f5bcdc980
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 620)
    (fun v ↦ residualKernel.profStage1 v 620) 620)

/-- At `β = 620π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode620`. -/
theorem resNode620_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 620)
      (fun v ↦ residualKernel.profStage1 v 620) 620 resNode620 = true := by
  decide +kernel

/-- The packed pairings at the node `621`. -/
def resNode621 : ℕ := precomputed% 26775 0x4c45586b4aec6677
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 621)
    (fun v ↦ residualKernel.profStage1 v 621) 621)

/-- At `β = 621π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode621`. -/
theorem resNode621_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 621)
      (fun v ↦ residualKernel.profStage1 v 621) 621 resNode621 = true := by
  decide +kernel

/-- The packed pairings at the node `622`. -/
def resNode622 : ℕ := precomputed% 26775 0xce7d905b5d9b7757
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 622)
    (fun v ↦ residualKernel.profStage1 v 622) 622)

/-- At `β = 622π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode622`. -/
theorem resNode622_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 622)
      (fun v ↦ residualKernel.profStage1 v 622) 622 resNode622 = true := by
  decide +kernel

/-- The packed pairings at the node `623`. -/
def resNode623 : ℕ := precomputed% 26775 0x73e20ea97e7045ce
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 623)
    (fun v ↦ residualKernel.profStage1 v 623) 623)

/-- At `β = 623π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode623`. -/
theorem resNode623_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 623)
      (fun v ↦ residualKernel.profStage1 v 623) 623 resNode623 = true := by
  decide +kernel

/-- The packed pairings at the node `624`. -/
def resNode624 : ℕ := precomputed% 26775 0x626693b939f0a45f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 624)
    (fun v ↦ residualKernel.profStage1 v 624) 624)

/-- At `β = 624π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode624`. -/
theorem resNode624_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 624)
      (fun v ↦ residualKernel.profStage1 v 624) 624 resNode624 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
