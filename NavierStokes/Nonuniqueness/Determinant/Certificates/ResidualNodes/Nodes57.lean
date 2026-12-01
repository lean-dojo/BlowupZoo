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
# The residual pairings at the nodes 1425 to 1449

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1425`. -/
def resNode1425 : ℕ := precomputed% 26775 0x4680f45bf291394e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1425)
    (fun v ↦ residualKernel.profStage1 v 1425) 1425)

/-- At `β = 1425π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1425`. -/
theorem resNode1425_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1425)
      (fun v ↦ residualKernel.profStage1 v 1425) 1425 resNode1425 = true := by
  decide +kernel

/-- The packed pairings at the node `1426`. -/
def resNode1426 : ℕ := precomputed% 26775 0xe9463c65b2c48ee7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1426)
    (fun v ↦ residualKernel.profStage1 v 1426) 1426)

/-- At `β = 1426π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1426`. -/
theorem resNode1426_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1426)
      (fun v ↦ residualKernel.profStage1 v 1426) 1426 resNode1426 = true := by
  decide +kernel

/-- The packed pairings at the node `1427`. -/
def resNode1427 : ℕ := precomputed% 26775 0x9f8f1e77fc104508
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1427)
    (fun v ↦ residualKernel.profStage1 v 1427) 1427)

/-- At `β = 1427π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1427`. -/
theorem resNode1427_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1427)
      (fun v ↦ residualKernel.profStage1 v 1427) 1427 resNode1427 = true := by
  decide +kernel

/-- The packed pairings at the node `1428`. -/
def resNode1428 : ℕ := precomputed% 26775 0xa685e8936fa52af5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1428)
    (fun v ↦ residualKernel.profStage1 v 1428) 1428)

/-- At `β = 1428π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1428`. -/
theorem resNode1428_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1428)
      (fun v ↦ residualKernel.profStage1 v 1428) 1428 resNode1428 = true := by
  decide +kernel

/-- The packed pairings at the node `1429`. -/
def resNode1429 : ℕ := precomputed% 26775 0x041abf98b4275e2d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1429)
    (fun v ↦ residualKernel.profStage1 v 1429) 1429)

/-- At `β = 1429π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1429`. -/
theorem resNode1429_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1429)
      (fun v ↦ residualKernel.profStage1 v 1429) 1429 resNode1429 = true := by
  decide +kernel

/-- The packed pairings at the node `1430`. -/
def resNode1430 : ℕ := precomputed% 26775 0x1377c21165e2a6ce
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1430)
    (fun v ↦ residualKernel.profStage1 v 1430) 1430)

/-- At `β = 1430π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1430`. -/
theorem resNode1430_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1430)
      (fun v ↦ residualKernel.profStage1 v 1430) 1430 resNode1430 = true := by
  decide +kernel

/-- The packed pairings at the node `1431`. -/
def resNode1431 : ℕ := precomputed% 26775 0xd96071daf3636f36
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1431)
    (fun v ↦ residualKernel.profStage1 v 1431) 1431)

/-- At `β = 1431π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1431`. -/
theorem resNode1431_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1431)
      (fun v ↦ residualKernel.profStage1 v 1431) 1431 resNode1431 = true := by
  decide +kernel

/-- The packed pairings at the node `1432`. -/
def resNode1432 : ℕ := precomputed% 26775 0x2916302e9f1d12b7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1432)
    (fun v ↦ residualKernel.profStage1 v 1432) 1432)

/-- At `β = 1432π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1432`. -/
theorem resNode1432_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1432)
      (fun v ↦ residualKernel.profStage1 v 1432) 1432 resNode1432 = true := by
  decide +kernel

/-- The packed pairings at the node `1433`. -/
def resNode1433 : ℕ := precomputed% 26775 0xeb15da561b0bbbd4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1433)
    (fun v ↦ residualKernel.profStage1 v 1433) 1433)

/-- At `β = 1433π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1433`. -/
theorem resNode1433_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1433)
      (fun v ↦ residualKernel.profStage1 v 1433) 1433 resNode1433 = true := by
  decide +kernel

/-- The packed pairings at the node `1434`. -/
def resNode1434 : ℕ := precomputed% 26775 0x3eb11c7e39e47cf3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1434)
    (fun v ↦ residualKernel.profStage1 v 1434) 1434)

/-- At `β = 1434π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1434`. -/
theorem resNode1434_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1434)
      (fun v ↦ residualKernel.profStage1 v 1434) 1434 resNode1434 = true := by
  decide +kernel

/-- The packed pairings at the node `1435`. -/
def resNode1435 : ℕ := precomputed% 26775 0xcb1bd61346c5ab09
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1435)
    (fun v ↦ residualKernel.profStage1 v 1435) 1435)

/-- At `β = 1435π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1435`. -/
theorem resNode1435_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1435)
      (fun v ↦ residualKernel.profStage1 v 1435) 1435 resNode1435 = true := by
  decide +kernel

/-- The packed pairings at the node `1436`. -/
def resNode1436 : ℕ := precomputed% 26775 0x6c3a9d30110dccfb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1436)
    (fun v ↦ residualKernel.profStage1 v 1436) 1436)

/-- At `β = 1436π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1436`. -/
theorem resNode1436_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1436)
      (fun v ↦ residualKernel.profStage1 v 1436) 1436 resNode1436 = true := by
  decide +kernel

/-- The packed pairings at the node `1437`. -/
def resNode1437 : ℕ := precomputed% 26775 0x96de3ab40ef60b78
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1437)
    (fun v ↦ residualKernel.profStage1 v 1437) 1437)

/-- At `β = 1437π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1437`. -/
theorem resNode1437_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1437)
      (fun v ↦ residualKernel.profStage1 v 1437) 1437 resNode1437 = true := by
  decide +kernel

/-- The packed pairings at the node `1438`. -/
def resNode1438 : ℕ := precomputed% 26775 0x9b1b578760b122d3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1438)
    (fun v ↦ residualKernel.profStage1 v 1438) 1438)

/-- At `β = 1438π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1438`. -/
theorem resNode1438_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1438)
      (fun v ↦ residualKernel.profStage1 v 1438) 1438 resNode1438 = true := by
  decide +kernel

/-- The packed pairings at the node `1439`. -/
def resNode1439 : ℕ := precomputed% 26775 0x4bfc4be85ca0cd5c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1439)
    (fun v ↦ residualKernel.profStage1 v 1439) 1439)

/-- At `β = 1439π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1439`. -/
theorem resNode1439_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1439)
      (fun v ↦ residualKernel.profStage1 v 1439) 1439 resNode1439 = true := by
  decide +kernel

/-- The packed pairings at the node `1440`. -/
def resNode1440 : ℕ := precomputed% 26775 0xa2c85616692cf6fe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1440)
    (fun v ↦ residualKernel.profStage1 v 1440) 1440)

/-- At `β = 1440π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1440`. -/
theorem resNode1440_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1440)
      (fun v ↦ residualKernel.profStage1 v 1440) 1440 resNode1440 = true := by
  decide +kernel

/-- The packed pairings at the node `1441`. -/
def resNode1441 : ℕ := precomputed% 26775 0xd46914320ffb21b1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1441)
    (fun v ↦ residualKernel.profStage1 v 1441) 1441)

/-- At `β = 1441π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1441`. -/
theorem resNode1441_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1441)
      (fun v ↦ residualKernel.profStage1 v 1441) 1441 resNode1441 = true := by
  decide +kernel

/-- The packed pairings at the node `1442`. -/
def resNode1442 : ℕ := precomputed% 26775 0x0fe2ce7bf9ccb607
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1442)
    (fun v ↦ residualKernel.profStage1 v 1442) 1442)

/-- At `β = 1442π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1442`. -/
theorem resNode1442_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1442)
      (fun v ↦ residualKernel.profStage1 v 1442) 1442 resNode1442 = true := by
  decide +kernel

/-- The packed pairings at the node `1443`. -/
def resNode1443 : ℕ := precomputed% 26775 0x0d1f2447e326898d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1443)
    (fun v ↦ residualKernel.profStage1 v 1443) 1443)

/-- At `β = 1443π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1443`. -/
theorem resNode1443_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1443)
      (fun v ↦ residualKernel.profStage1 v 1443) 1443 resNode1443 = true := by
  decide +kernel

/-- The packed pairings at the node `1444`. -/
def resNode1444 : ℕ := precomputed% 26775 0xe6f011f2efb780f7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1444)
    (fun v ↦ residualKernel.profStage1 v 1444) 1444)

/-- At `β = 1444π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1444`. -/
theorem resNode1444_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1444)
      (fun v ↦ residualKernel.profStage1 v 1444) 1444 resNode1444 = true := by
  decide +kernel

/-- The packed pairings at the node `1445`. -/
def resNode1445 : ℕ := precomputed% 26775 0x725a55f9bfe210f5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1445)
    (fun v ↦ residualKernel.profStage1 v 1445) 1445)

/-- At `β = 1445π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1445`. -/
theorem resNode1445_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1445)
      (fun v ↦ residualKernel.profStage1 v 1445) 1445 resNode1445 = true := by
  decide +kernel

/-- The packed pairings at the node `1446`. -/
def resNode1446 : ℕ := precomputed% 26775 0xd1c6bea5210ca7c4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1446)
    (fun v ↦ residualKernel.profStage1 v 1446) 1446)

/-- At `β = 1446π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1446`. -/
theorem resNode1446_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1446)
      (fun v ↦ residualKernel.profStage1 v 1446) 1446 resNode1446 = true := by
  decide +kernel

/-- The packed pairings at the node `1447`. -/
def resNode1447 : ℕ := precomputed% 26775 0x160bec6925e7afd8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1447)
    (fun v ↦ residualKernel.profStage1 v 1447) 1447)

/-- At `β = 1447π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1447`. -/
theorem resNode1447_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1447)
      (fun v ↦ residualKernel.profStage1 v 1447) 1447 resNode1447 = true := by
  decide +kernel

/-- The packed pairings at the node `1448`. -/
def resNode1448 : ℕ := precomputed% 26775 0xf5f0a2af6330ff0b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1448)
    (fun v ↦ residualKernel.profStage1 v 1448) 1448)

/-- At `β = 1448π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1448`. -/
theorem resNode1448_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1448)
      (fun v ↦ residualKernel.profStage1 v 1448) 1448 resNode1448 = true := by
  decide +kernel

/-- The packed pairings at the node `1449`. -/
def resNode1449 : ℕ := precomputed% 26775 0x688f882f19058dae
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1449)
    (fun v ↦ residualKernel.profStage1 v 1449) 1449)

/-- At `β = 1449π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1449`. -/
theorem resNode1449_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1449)
      (fun v ↦ residualKernel.profStage1 v 1449) 1449 resNode1449 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
