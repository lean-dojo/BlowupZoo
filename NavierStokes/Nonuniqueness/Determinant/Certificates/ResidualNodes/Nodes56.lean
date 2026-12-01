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
# The residual pairings at the nodes 1400 to 1424

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1400`. -/
def resNode1400 : ℕ := precomputed% 26775 0x8fbd55f8fa38a2ff
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1400)
    (fun v ↦ residualKernel.profStage1 v 1400) 1400)

/-- At `β = 1400π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1400`. -/
theorem resNode1400_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1400)
      (fun v ↦ residualKernel.profStage1 v 1400) 1400 resNode1400 = true := by
  decide +kernel

/-- The packed pairings at the node `1401`. -/
def resNode1401 : ℕ := precomputed% 26775 0x7402c957e5043935
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1401)
    (fun v ↦ residualKernel.profStage1 v 1401) 1401)

/-- At `β = 1401π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1401`. -/
theorem resNode1401_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1401)
      (fun v ↦ residualKernel.profStage1 v 1401) 1401 resNode1401 = true := by
  decide +kernel

/-- The packed pairings at the node `1402`. -/
def resNode1402 : ℕ := precomputed% 26775 0xf6e2d3023e9cf031
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1402)
    (fun v ↦ residualKernel.profStage1 v 1402) 1402)

/-- At `β = 1402π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1402`. -/
theorem resNode1402_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1402)
      (fun v ↦ residualKernel.profStage1 v 1402) 1402 resNode1402 = true := by
  decide +kernel

/-- The packed pairings at the node `1403`. -/
def resNode1403 : ℕ := precomputed% 26775 0x0e11b236798f56d3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1403)
    (fun v ↦ residualKernel.profStage1 v 1403) 1403)

/-- At `β = 1403π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1403`. -/
theorem resNode1403_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1403)
      (fun v ↦ residualKernel.profStage1 v 1403) 1403 resNode1403 = true := by
  decide +kernel

/-- The packed pairings at the node `1404`. -/
def resNode1404 : ℕ := precomputed% 26775 0xe4885945ddfa21d6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1404)
    (fun v ↦ residualKernel.profStage1 v 1404) 1404)

/-- At `β = 1404π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1404`. -/
theorem resNode1404_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1404)
      (fun v ↦ residualKernel.profStage1 v 1404) 1404 resNode1404 = true := by
  decide +kernel

/-- The packed pairings at the node `1405`. -/
def resNode1405 : ℕ := precomputed% 26775 0xce2def914f80abed
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1405)
    (fun v ↦ residualKernel.profStage1 v 1405) 1405)

/-- At `β = 1405π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1405`. -/
theorem resNode1405_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1405)
      (fun v ↦ residualKernel.profStage1 v 1405) 1405 resNode1405 = true := by
  decide +kernel

/-- The packed pairings at the node `1406`. -/
def resNode1406 : ℕ := precomputed% 26775 0x001469ce99fbd5d6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1406)
    (fun v ↦ residualKernel.profStage1 v 1406) 1406)

/-- At `β = 1406π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1406`. -/
theorem resNode1406_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1406)
      (fun v ↦ residualKernel.profStage1 v 1406) 1406 resNode1406 = true := by
  decide +kernel

/-- The packed pairings at the node `1407`. -/
def resNode1407 : ℕ := precomputed% 26775 0xec8fabfa0120b6e2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1407)
    (fun v ↦ residualKernel.profStage1 v 1407) 1407)

/-- At `β = 1407π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1407`. -/
theorem resNode1407_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1407)
      (fun v ↦ residualKernel.profStage1 v 1407) 1407 resNode1407 = true := by
  decide +kernel

/-- The packed pairings at the node `1408`. -/
def resNode1408 : ℕ := precomputed% 26775 0xdbc61fa60e730dab
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1408)
    (fun v ↦ residualKernel.profStage1 v 1408) 1408)

/-- At `β = 1408π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1408`. -/
theorem resNode1408_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1408)
      (fun v ↦ residualKernel.profStage1 v 1408) 1408 resNode1408 = true := by
  decide +kernel

/-- The packed pairings at the node `1409`. -/
def resNode1409 : ℕ := precomputed% 26775 0x11a18e397b4d2054
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1409)
    (fun v ↦ residualKernel.profStage1 v 1409) 1409)

/-- At `β = 1409π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1409`. -/
theorem resNode1409_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1409)
      (fun v ↦ residualKernel.profStage1 v 1409) 1409 resNode1409 = true := by
  decide +kernel

/-- The packed pairings at the node `1410`. -/
def resNode1410 : ℕ := precomputed% 26775 0xe30392ac21793f06
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1410)
    (fun v ↦ residualKernel.profStage1 v 1410) 1410)

/-- At `β = 1410π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1410`. -/
theorem resNode1410_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1410)
      (fun v ↦ residualKernel.profStage1 v 1410) 1410 resNode1410 = true := by
  decide +kernel

/-- The packed pairings at the node `1411`. -/
def resNode1411 : ℕ := precomputed% 26775 0x24983d4768dba398
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1411)
    (fun v ↦ residualKernel.profStage1 v 1411) 1411)

/-- At `β = 1411π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1411`. -/
theorem resNode1411_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1411)
      (fun v ↦ residualKernel.profStage1 v 1411) 1411 resNode1411 = true := by
  decide +kernel

/-- The packed pairings at the node `1412`. -/
def resNode1412 : ℕ := precomputed% 26775 0x89298be089fbf2c4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1412)
    (fun v ↦ residualKernel.profStage1 v 1412) 1412)

/-- At `β = 1412π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1412`. -/
theorem resNode1412_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1412)
      (fun v ↦ residualKernel.profStage1 v 1412) 1412 resNode1412 = true := by
  decide +kernel

/-- The packed pairings at the node `1413`. -/
def resNode1413 : ℕ := precomputed% 26775 0x498c9f09af71a0ec
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1413)
    (fun v ↦ residualKernel.profStage1 v 1413) 1413)

/-- At `β = 1413π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1413`. -/
theorem resNode1413_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1413)
      (fun v ↦ residualKernel.profStage1 v 1413) 1413 resNode1413 = true := by
  decide +kernel

/-- The packed pairings at the node `1414`. -/
def resNode1414 : ℕ := precomputed% 26775 0x6985c68975aa3efe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1414)
    (fun v ↦ residualKernel.profStage1 v 1414) 1414)

/-- At `β = 1414π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1414`. -/
theorem resNode1414_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1414)
      (fun v ↦ residualKernel.profStage1 v 1414) 1414 resNode1414 = true := by
  decide +kernel

/-- The packed pairings at the node `1415`. -/
def resNode1415 : ℕ := precomputed% 26775 0x40ce3a9830b73935
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1415)
    (fun v ↦ residualKernel.profStage1 v 1415) 1415)

/-- At `β = 1415π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1415`. -/
theorem resNode1415_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1415)
      (fun v ↦ residualKernel.profStage1 v 1415) 1415 resNode1415 = true := by
  decide +kernel

/-- The packed pairings at the node `1416`. -/
def resNode1416 : ℕ := precomputed% 26775 0x7f7cddf4b5284a6f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1416)
    (fun v ↦ residualKernel.profStage1 v 1416) 1416)

/-- At `β = 1416π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1416`. -/
theorem resNode1416_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1416)
      (fun v ↦ residualKernel.profStage1 v 1416) 1416 resNode1416 = true := by
  decide +kernel

/-- The packed pairings at the node `1417`. -/
def resNode1417 : ℕ := precomputed% 26775 0xb5837bfee4e57226
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1417)
    (fun v ↦ residualKernel.profStage1 v 1417) 1417)

/-- At `β = 1417π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1417`. -/
theorem resNode1417_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1417)
      (fun v ↦ residualKernel.profStage1 v 1417) 1417 resNode1417 = true := by
  decide +kernel

/-- The packed pairings at the node `1418`. -/
def resNode1418 : ℕ := precomputed% 26775 0x3aca9ea494134fb4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1418)
    (fun v ↦ residualKernel.profStage1 v 1418) 1418)

/-- At `β = 1418π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1418`. -/
theorem resNode1418_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1418)
      (fun v ↦ residualKernel.profStage1 v 1418) 1418 resNode1418 = true := by
  decide +kernel

/-- The packed pairings at the node `1419`. -/
def resNode1419 : ℕ := precomputed% 26775 0xa334a052b5192a56
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1419)
    (fun v ↦ residualKernel.profStage1 v 1419) 1419)

/-- At `β = 1419π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1419`. -/
theorem resNode1419_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1419)
      (fun v ↦ residualKernel.profStage1 v 1419) 1419 resNode1419 = true := by
  decide +kernel

/-- The packed pairings at the node `1420`. -/
def resNode1420 : ℕ := precomputed% 26775 0x1319b3b3c531be7a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1420)
    (fun v ↦ residualKernel.profStage1 v 1420) 1420)

/-- At `β = 1420π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1420`. -/
theorem resNode1420_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1420)
      (fun v ↦ residualKernel.profStage1 v 1420) 1420 resNode1420 = true := by
  decide +kernel

/-- The packed pairings at the node `1421`. -/
def resNode1421 : ℕ := precomputed% 26775 0x808fca8575d47337
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1421)
    (fun v ↦ residualKernel.profStage1 v 1421) 1421)

/-- At `β = 1421π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1421`. -/
theorem resNode1421_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1421)
      (fun v ↦ residualKernel.profStage1 v 1421) 1421 resNode1421 = true := by
  decide +kernel

/-- The packed pairings at the node `1422`. -/
def resNode1422 : ℕ := precomputed% 26775 0xf9571b668ea0f0f1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1422)
    (fun v ↦ residualKernel.profStage1 v 1422) 1422)

/-- At `β = 1422π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1422`. -/
theorem resNode1422_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1422)
      (fun v ↦ residualKernel.profStage1 v 1422) 1422 resNode1422 = true := by
  decide +kernel

/-- The packed pairings at the node `1423`. -/
def resNode1423 : ℕ := precomputed% 26775 0x645df15d9dc599b1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1423)
    (fun v ↦ residualKernel.profStage1 v 1423) 1423)

/-- At `β = 1423π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1423`. -/
theorem resNode1423_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1423)
      (fun v ↦ residualKernel.profStage1 v 1423) 1423 resNode1423 = true := by
  decide +kernel

/-- The packed pairings at the node `1424`. -/
def resNode1424 : ℕ := precomputed% 26775 0x83549be07ad6ed44
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1424)
    (fun v ↦ residualKernel.profStage1 v 1424) 1424)

/-- At `β = 1424π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1424`. -/
theorem resNode1424_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1424)
      (fun v ↦ residualKernel.profStage1 v 1424) 1424 resNode1424 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
