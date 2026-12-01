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
# The residual pairings at the nodes 1525 to 1549

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1525`. -/
def resNode1525 : ℕ := precomputed% 26775 0xf6fd5727fa315aa0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1525)
    (fun v ↦ residualKernel.profStage1 v 1525) 1525)

/-- At `β = 1525π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1525`. -/
theorem resNode1525_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1525)
      (fun v ↦ residualKernel.profStage1 v 1525) 1525 resNode1525 = true := by
  decide +kernel

/-- The packed pairings at the node `1526`. -/
def resNode1526 : ℕ := precomputed% 26775 0xba34d98c46e1a85f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1526)
    (fun v ↦ residualKernel.profStage1 v 1526) 1526)

/-- At `β = 1526π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1526`. -/
theorem resNode1526_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1526)
      (fun v ↦ residualKernel.profStage1 v 1526) 1526 resNode1526 = true := by
  decide +kernel

/-- The packed pairings at the node `1527`. -/
def resNode1527 : ℕ := precomputed% 26775 0x7782470257253181
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1527)
    (fun v ↦ residualKernel.profStage1 v 1527) 1527)

/-- At `β = 1527π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1527`. -/
theorem resNode1527_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1527)
      (fun v ↦ residualKernel.profStage1 v 1527) 1527 resNode1527 = true := by
  decide +kernel

/-- The packed pairings at the node `1528`. -/
def resNode1528 : ℕ := precomputed% 26775 0x55d94bfad4a77ced
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1528)
    (fun v ↦ residualKernel.profStage1 v 1528) 1528)

/-- At `β = 1528π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1528`. -/
theorem resNode1528_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1528)
      (fun v ↦ residualKernel.profStage1 v 1528) 1528 resNode1528 = true := by
  decide +kernel

/-- The packed pairings at the node `1529`. -/
def resNode1529 : ℕ := precomputed% 26775 0x23ff65edb4c5ad20
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1529)
    (fun v ↦ residualKernel.profStage1 v 1529) 1529)

/-- At `β = 1529π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1529`. -/
theorem resNode1529_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1529)
      (fun v ↦ residualKernel.profStage1 v 1529) 1529 resNode1529 = true := by
  decide +kernel

/-- The packed pairings at the node `1530`. -/
def resNode1530 : ℕ := precomputed% 26775 0xab451608d81797a9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1530)
    (fun v ↦ residualKernel.profStage1 v 1530) 1530)

/-- At `β = 1530π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1530`. -/
theorem resNode1530_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1530)
      (fun v ↦ residualKernel.profStage1 v 1530) 1530 resNode1530 = true := by
  decide +kernel

/-- The packed pairings at the node `1531`. -/
def resNode1531 : ℕ := precomputed% 26775 0x5cbcd9807624a02d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1531)
    (fun v ↦ residualKernel.profStage1 v 1531) 1531)

/-- At `β = 1531π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1531`. -/
theorem resNode1531_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1531)
      (fun v ↦ residualKernel.profStage1 v 1531) 1531 resNode1531 = true := by
  decide +kernel

/-- The packed pairings at the node `1532`. -/
def resNode1532 : ℕ := precomputed% 26775 0x15603c5aff1dac78
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1532)
    (fun v ↦ residualKernel.profStage1 v 1532) 1532)

/-- At `β = 1532π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1532`. -/
theorem resNode1532_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1532)
      (fun v ↦ residualKernel.profStage1 v 1532) 1532 resNode1532 = true := by
  decide +kernel

/-- The packed pairings at the node `1533`. -/
def resNode1533 : ℕ := precomputed% 26775 0x882833e8e363d830
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1533)
    (fun v ↦ residualKernel.profStage1 v 1533) 1533)

/-- At `β = 1533π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1533`. -/
theorem resNode1533_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1533)
      (fun v ↦ residualKernel.profStage1 v 1533) 1533 resNode1533 = true := by
  decide +kernel

/-- The packed pairings at the node `1534`. -/
def resNode1534 : ℕ := precomputed% 26775 0x4fc5f58c6842c707
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1534)
    (fun v ↦ residualKernel.profStage1 v 1534) 1534)

/-- At `β = 1534π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1534`. -/
theorem resNode1534_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1534)
      (fun v ↦ residualKernel.profStage1 v 1534) 1534 resNode1534 = true := by
  decide +kernel

/-- The packed pairings at the node `1535`. -/
def resNode1535 : ℕ := precomputed% 26775 0xcbcf242383e47e03
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1535)
    (fun v ↦ residualKernel.profStage1 v 1535) 1535)

/-- At `β = 1535π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1535`. -/
theorem resNode1535_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1535)
      (fun v ↦ residualKernel.profStage1 v 1535) 1535 resNode1535 = true := by
  decide +kernel

/-- The packed pairings at the node `1536`. -/
def resNode1536 : ℕ := precomputed% 26775 0x10f271523ffaf898
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1536)
    (fun v ↦ residualKernel.profStage1 v 1536) 1536)

/-- At `β = 1536π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1536`. -/
theorem resNode1536_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1536)
      (fun v ↦ residualKernel.profStage1 v 1536) 1536 resNode1536 = true := by
  decide +kernel

/-- The packed pairings at the node `1537`. -/
def resNode1537 : ℕ := precomputed% 26775 0x9a45e594dbe845cf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1537)
    (fun v ↦ residualKernel.profStage1 v 1537) 1537)

/-- At `β = 1537π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1537`. -/
theorem resNode1537_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1537)
      (fun v ↦ residualKernel.profStage1 v 1537) 1537 resNode1537 = true := by
  decide +kernel

/-- The packed pairings at the node `1538`. -/
def resNode1538 : ℕ := precomputed% 26775 0x93123b44b434ab38
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1538)
    (fun v ↦ residualKernel.profStage1 v 1538) 1538)

/-- At `β = 1538π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1538`. -/
theorem resNode1538_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1538)
      (fun v ↦ residualKernel.profStage1 v 1538) 1538 resNode1538 = true := by
  decide +kernel

/-- The packed pairings at the node `1539`. -/
def resNode1539 : ℕ := precomputed% 26775 0x6b6c80372837da7d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1539)
    (fun v ↦ residualKernel.profStage1 v 1539) 1539)

/-- At `β = 1539π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1539`. -/
theorem resNode1539_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1539)
      (fun v ↦ residualKernel.profStage1 v 1539) 1539 resNode1539 = true := by
  decide +kernel

/-- The packed pairings at the node `1540`. -/
def resNode1540 : ℕ := precomputed% 26775 0x542797e654676536
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1540)
    (fun v ↦ residualKernel.profStage1 v 1540) 1540)

/-- At `β = 1540π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1540`. -/
theorem resNode1540_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1540)
      (fun v ↦ residualKernel.profStage1 v 1540) 1540 resNode1540 = true := by
  decide +kernel

/-- The packed pairings at the node `1541`. -/
def resNode1541 : ℕ := precomputed% 26775 0x99c577ca62dd7d5b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1541)
    (fun v ↦ residualKernel.profStage1 v 1541) 1541)

/-- At `β = 1541π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1541`. -/
theorem resNode1541_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1541)
      (fun v ↦ residualKernel.profStage1 v 1541) 1541 resNode1541 = true := by
  decide +kernel

/-- The packed pairings at the node `1542`. -/
def resNode1542 : ℕ := precomputed% 26775 0x12212e42316b1d9a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1542)
    (fun v ↦ residualKernel.profStage1 v 1542) 1542)

/-- At `β = 1542π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1542`. -/
theorem resNode1542_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1542)
      (fun v ↦ residualKernel.profStage1 v 1542) 1542 resNode1542 = true := by
  decide +kernel

/-- The packed pairings at the node `1543`. -/
def resNode1543 : ℕ := precomputed% 26775 0x94317296c36fea0a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1543)
    (fun v ↦ residualKernel.profStage1 v 1543) 1543)

/-- At `β = 1543π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1543`. -/
theorem resNode1543_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1543)
      (fun v ↦ residualKernel.profStage1 v 1543) 1543 resNode1543 = true := by
  decide +kernel

/-- The packed pairings at the node `1544`. -/
def resNode1544 : ℕ := precomputed% 26775 0x2f35ea9aa78f64c7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1544)
    (fun v ↦ residualKernel.profStage1 v 1544) 1544)

/-- At `β = 1544π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1544`. -/
theorem resNode1544_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1544)
      (fun v ↦ residualKernel.profStage1 v 1544) 1544 resNode1544 = true := by
  decide +kernel

/-- The packed pairings at the node `1545`. -/
def resNode1545 : ℕ := precomputed% 26775 0xb2b2fc87e07b258e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1545)
    (fun v ↦ residualKernel.profStage1 v 1545) 1545)

/-- At `β = 1545π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1545`. -/
theorem resNode1545_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1545)
      (fun v ↦ residualKernel.profStage1 v 1545) 1545 resNode1545 = true := by
  decide +kernel

/-- The packed pairings at the node `1546`. -/
def resNode1546 : ℕ := precomputed% 26775 0x4d070c42d54b3a2c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1546)
    (fun v ↦ residualKernel.profStage1 v 1546) 1546)

/-- At `β = 1546π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1546`. -/
theorem resNode1546_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1546)
      (fun v ↦ residualKernel.profStage1 v 1546) 1546 resNode1546 = true := by
  decide +kernel

/-- The packed pairings at the node `1547`. -/
def resNode1547 : ℕ := precomputed% 26775 0xf4fa08db5f2cb354
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1547)
    (fun v ↦ residualKernel.profStage1 v 1547) 1547)

/-- At `β = 1547π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1547`. -/
theorem resNode1547_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1547)
      (fun v ↦ residualKernel.profStage1 v 1547) 1547 resNode1547 = true := by
  decide +kernel

/-- The packed pairings at the node `1548`. -/
def resNode1548 : ℕ := precomputed% 26775 0xd5643678ef64b74a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1548)
    (fun v ↦ residualKernel.profStage1 v 1548) 1548)

/-- At `β = 1548π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1548`. -/
theorem resNode1548_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1548)
      (fun v ↦ residualKernel.profStage1 v 1548) 1548 resNode1548 = true := by
  decide +kernel

/-- The packed pairings at the node `1549`. -/
def resNode1549 : ℕ := precomputed% 26775 0xdd3f7adcdd1dccfe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1549)
    (fun v ↦ residualKernel.profStage1 v 1549) 1549)

/-- At `β = 1549π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1549`. -/
theorem resNode1549_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1549)
      (fun v ↦ residualKernel.profStage1 v 1549) 1549 resNode1549 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
