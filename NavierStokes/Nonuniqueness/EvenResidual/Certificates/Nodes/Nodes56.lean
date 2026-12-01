/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Instance -- shake: keep

/-!
# The even residual pairings at the nodes 1400 to 1424

For every node `j` of this range, `evNode j` stores the packed pairings of the 19 stored even
fields, each with itself, and the squared norms of their rounded rows at `β = jπ/3612` (computed
beforehand by the compiled code of `evNodePack` and read from its data file by `precomputed%`), and
the kernel checks `evNodeCheck` with it: the bounds of the node constants, the guards of the
scalars, of the series and of the rounded residual rows, and the packed values equal to the stored
value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The packed values at the node `1400`. -/
def evNode1400 : ℕ := precomputed% 2280 0x7b503ce2b28b391f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1400)
    (fun v ↦ evenKernel.profStage1 v 1400) 1400)

/-- At `β = 1400π/3612`, the stored values `evNode1400` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1400_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1400)
      (fun v ↦ evenKernel.profStage1 v 1400) 1400 evNode1400 = true := by
  decide +kernel

/-- The packed values at the node `1401`. -/
def evNode1401 : ℕ := precomputed% 2280 0x7e5fbacf7fabb894
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1401)
    (fun v ↦ evenKernel.profStage1 v 1401) 1401)

/-- At `β = 1401π/3612`, the stored values `evNode1401` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1401_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1401)
      (fun v ↦ evenKernel.profStage1 v 1401) 1401 evNode1401 = true := by
  decide +kernel

/-- The packed values at the node `1402`. -/
def evNode1402 : ℕ := precomputed% 2280 0xfe35ca5448a4bd95
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1402)
    (fun v ↦ evenKernel.profStage1 v 1402) 1402)

/-- At `β = 1402π/3612`, the stored values `evNode1402` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1402_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1402)
      (fun v ↦ evenKernel.profStage1 v 1402) 1402 evNode1402 = true := by
  decide +kernel

/-- The packed values at the node `1403`. -/
def evNode1403 : ℕ := precomputed% 2280 0x3321a033820b9908
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1403)
    (fun v ↦ evenKernel.profStage1 v 1403) 1403)

/-- At `β = 1403π/3612`, the stored values `evNode1403` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1403_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1403)
      (fun v ↦ evenKernel.profStage1 v 1403) 1403 evNode1403 = true := by
  decide +kernel

/-- The packed values at the node `1404`. -/
def evNode1404 : ℕ := precomputed% 2280 0x6be49d8f4571a2c2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1404)
    (fun v ↦ evenKernel.profStage1 v 1404) 1404)

/-- At `β = 1404π/3612`, the stored values `evNode1404` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1404_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1404)
      (fun v ↦ evenKernel.profStage1 v 1404) 1404 evNode1404 = true := by
  decide +kernel

/-- The packed values at the node `1405`. -/
def evNode1405 : ℕ := precomputed% 2280 0x375c39a58a7b5e19
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1405)
    (fun v ↦ evenKernel.profStage1 v 1405) 1405)

/-- At `β = 1405π/3612`, the stored values `evNode1405` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1405_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1405)
      (fun v ↦ evenKernel.profStage1 v 1405) 1405 evNode1405 = true := by
  decide +kernel

/-- The packed values at the node `1406`. -/
def evNode1406 : ℕ := precomputed% 2280 0xf6f6bfd5b5ed4d2f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1406)
    (fun v ↦ evenKernel.profStage1 v 1406) 1406)

/-- At `β = 1406π/3612`, the stored values `evNode1406` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1406_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1406)
      (fun v ↦ evenKernel.profStage1 v 1406) 1406 evNode1406 = true := by
  decide +kernel

/-- The packed values at the node `1407`. -/
def evNode1407 : ℕ := precomputed% 2280 0x1ca9a38b476c1a72
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1407)
    (fun v ↦ evenKernel.profStage1 v 1407) 1407)

/-- At `β = 1407π/3612`, the stored values `evNode1407` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1407_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1407)
      (fun v ↦ evenKernel.profStage1 v 1407) 1407 evNode1407 = true := by
  decide +kernel

/-- The packed values at the node `1408`. -/
def evNode1408 : ℕ := precomputed% 2280 0x1571f149d23a6a54
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1408)
    (fun v ↦ evenKernel.profStage1 v 1408) 1408)

/-- At `β = 1408π/3612`, the stored values `evNode1408` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1408_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1408)
      (fun v ↦ evenKernel.profStage1 v 1408) 1408 evNode1408 = true := by
  decide +kernel

/-- The packed values at the node `1409`. -/
def evNode1409 : ℕ := precomputed% 2280 0x12ff8ff0606fc01a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1409)
    (fun v ↦ evenKernel.profStage1 v 1409) 1409)

/-- At `β = 1409π/3612`, the stored values `evNode1409` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1409_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1409)
      (fun v ↦ evenKernel.profStage1 v 1409) 1409 evNode1409 = true := by
  decide +kernel

/-- The packed values at the node `1410`. -/
def evNode1410 : ℕ := precomputed% 2280 0x8eb1f136df0008ed
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1410)
    (fun v ↦ evenKernel.profStage1 v 1410) 1410)

/-- At `β = 1410π/3612`, the stored values `evNode1410` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1410_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1410)
      (fun v ↦ evenKernel.profStage1 v 1410) 1410 evNode1410 = true := by
  decide +kernel

/-- The packed values at the node `1411`. -/
def evNode1411 : ℕ := precomputed% 2280 0x9cb3222ada0efbfa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1411)
    (fun v ↦ evenKernel.profStage1 v 1411) 1411)

/-- At `β = 1411π/3612`, the stored values `evNode1411` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1411_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1411)
      (fun v ↦ evenKernel.profStage1 v 1411) 1411 evNode1411 = true := by
  decide +kernel

/-- The packed values at the node `1412`. -/
def evNode1412 : ℕ := precomputed% 2280 0x942253f9ea945d2c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1412)
    (fun v ↦ evenKernel.profStage1 v 1412) 1412)

/-- At `β = 1412π/3612`, the stored values `evNode1412` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1412_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1412)
      (fun v ↦ evenKernel.profStage1 v 1412) 1412 evNode1412 = true := by
  decide +kernel

/-- The packed values at the node `1413`. -/
def evNode1413 : ℕ := precomputed% 2280 0x9000f5f14cc59b42
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1413)
    (fun v ↦ evenKernel.profStage1 v 1413) 1413)

/-- At `β = 1413π/3612`, the stored values `evNode1413` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1413_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1413)
      (fun v ↦ evenKernel.profStage1 v 1413) 1413 evNode1413 = true := by
  decide +kernel

/-- The packed values at the node `1414`. -/
def evNode1414 : ℕ := precomputed% 2280 0x87e8146aae70d09a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1414)
    (fun v ↦ evenKernel.profStage1 v 1414) 1414)

/-- At `β = 1414π/3612`, the stored values `evNode1414` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1414_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1414)
      (fun v ↦ evenKernel.profStage1 v 1414) 1414 evNode1414 = true := by
  decide +kernel

/-- The packed values at the node `1415`. -/
def evNode1415 : ℕ := precomputed% 2280 0x6d127e5ded9139e5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1415)
    (fun v ↦ evenKernel.profStage1 v 1415) 1415)

/-- At `β = 1415π/3612`, the stored values `evNode1415` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1415_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1415)
      (fun v ↦ evenKernel.profStage1 v 1415) 1415 evNode1415 = true := by
  decide +kernel

/-- The packed values at the node `1416`. -/
def evNode1416 : ℕ := precomputed% 2280 0x547a1efc7956025b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1416)
    (fun v ↦ evenKernel.profStage1 v 1416) 1416)

/-- At `β = 1416π/3612`, the stored values `evNode1416` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1416_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1416)
      (fun v ↦ evenKernel.profStage1 v 1416) 1416 evNode1416 = true := by
  decide +kernel

/-- The packed values at the node `1417`. -/
def evNode1417 : ℕ := precomputed% 2280 0x5cbf696139282746
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1417)
    (fun v ↦ evenKernel.profStage1 v 1417) 1417)

/-- At `β = 1417π/3612`, the stored values `evNode1417` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1417_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1417)
      (fun v ↦ evenKernel.profStage1 v 1417) 1417 evNode1417 = true := by
  decide +kernel

/-- The packed values at the node `1418`. -/
def evNode1418 : ℕ := precomputed% 2280 0xd99ff38a00cd2259
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1418)
    (fun v ↦ evenKernel.profStage1 v 1418) 1418)

/-- At `β = 1418π/3612`, the stored values `evNode1418` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1418_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1418)
      (fun v ↦ evenKernel.profStage1 v 1418) 1418 evNode1418 = true := by
  decide +kernel

/-- The packed values at the node `1419`. -/
def evNode1419 : ℕ := precomputed% 2280 0x8829b731d97e7c4d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1419)
    (fun v ↦ evenKernel.profStage1 v 1419) 1419)

/-- At `β = 1419π/3612`, the stored values `evNode1419` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1419_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1419)
      (fun v ↦ evenKernel.profStage1 v 1419) 1419 evNode1419 = true := by
  decide +kernel

/-- The packed values at the node `1420`. -/
def evNode1420 : ℕ := precomputed% 2280 0x0331129650ed48b2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1420)
    (fun v ↦ evenKernel.profStage1 v 1420) 1420)

/-- At `β = 1420π/3612`, the stored values `evNode1420` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1420_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1420)
      (fun v ↦ evenKernel.profStage1 v 1420) 1420 evNode1420 = true := by
  decide +kernel

/-- The packed values at the node `1421`. -/
def evNode1421 : ℕ := precomputed% 2280 0xf588f04c188b3336
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1421)
    (fun v ↦ evenKernel.profStage1 v 1421) 1421)

/-- At `β = 1421π/3612`, the stored values `evNode1421` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1421_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1421)
      (fun v ↦ evenKernel.profStage1 v 1421) 1421 evNode1421 = true := by
  decide +kernel

/-- The packed values at the node `1422`. -/
def evNode1422 : ℕ := precomputed% 2280 0x4ba3c2d3c9629f09
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1422)
    (fun v ↦ evenKernel.profStage1 v 1422) 1422)

/-- At `β = 1422π/3612`, the stored values `evNode1422` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1422_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1422)
      (fun v ↦ evenKernel.profStage1 v 1422) 1422 evNode1422 = true := by
  decide +kernel

/-- The packed values at the node `1423`. -/
def evNode1423 : ℕ := precomputed% 2280 0x1732b09eaef2244c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1423)
    (fun v ↦ evenKernel.profStage1 v 1423) 1423)

/-- At `β = 1423π/3612`, the stored values `evNode1423` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1423_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1423)
      (fun v ↦ evenKernel.profStage1 v 1423) 1423 evNode1423 = true := by
  decide +kernel

/-- The packed values at the node `1424`. -/
def evNode1424 : ℕ := precomputed% 2280 0x18092516cc4d3156
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1424)
    (fun v ↦ evenKernel.profStage1 v 1424) 1424)

/-- At `β = 1424π/3612`, the stored values `evNode1424` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1424_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1424)
      (fun v ↦ evenKernel.profStage1 v 1424) 1424 evNode1424 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
