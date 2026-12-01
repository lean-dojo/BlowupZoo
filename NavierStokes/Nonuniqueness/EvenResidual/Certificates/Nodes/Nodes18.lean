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
# The even residual pairings at the nodes 450 to 474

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

/-- The packed values at the node `450`. -/
def evNode450 : ℕ := precomputed% 2280 0x8af2ddef7856016b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 450)
    (fun v ↦ evenKernel.profStage1 v 450) 450)

/-- At `β = 450π/3612`, the stored values `evNode450` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode450_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 450)
      (fun v ↦ evenKernel.profStage1 v 450) 450 evNode450 = true := by
  decide +kernel

/-- The packed values at the node `451`. -/
def evNode451 : ℕ := precomputed% 2280 0x34b085b329b0715b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 451)
    (fun v ↦ evenKernel.profStage1 v 451) 451)

/-- At `β = 451π/3612`, the stored values `evNode451` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode451_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 451)
      (fun v ↦ evenKernel.profStage1 v 451) 451 evNode451 = true := by
  decide +kernel

/-- The packed values at the node `452`. -/
def evNode452 : ℕ := precomputed% 2280 0x7f5165330b2bcef6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 452)
    (fun v ↦ evenKernel.profStage1 v 452) 452)

/-- At `β = 452π/3612`, the stored values `evNode452` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode452_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 452)
      (fun v ↦ evenKernel.profStage1 v 452) 452 evNode452 = true := by
  decide +kernel

/-- The packed values at the node `453`. -/
def evNode453 : ℕ := precomputed% 2280 0x2cc8ed6a95111f94
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 453)
    (fun v ↦ evenKernel.profStage1 v 453) 453)

/-- At `β = 453π/3612`, the stored values `evNode453` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode453_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 453)
      (fun v ↦ evenKernel.profStage1 v 453) 453 evNode453 = true := by
  decide +kernel

/-- The packed values at the node `454`. -/
def evNode454 : ℕ := precomputed% 2280 0xd7268621f0489892
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 454)
    (fun v ↦ evenKernel.profStage1 v 454) 454)

/-- At `β = 454π/3612`, the stored values `evNode454` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode454_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 454)
      (fun v ↦ evenKernel.profStage1 v 454) 454 evNode454 = true := by
  decide +kernel

/-- The packed values at the node `455`. -/
def evNode455 : ℕ := precomputed% 2280 0xe925f917f43c6e05
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 455)
    (fun v ↦ evenKernel.profStage1 v 455) 455)

/-- At `β = 455π/3612`, the stored values `evNode455` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode455_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 455)
      (fun v ↦ evenKernel.profStage1 v 455) 455 evNode455 = true := by
  decide +kernel

/-- The packed values at the node `456`. -/
def evNode456 : ℕ := precomputed% 2280 0x97e6125d97b08a38
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 456)
    (fun v ↦ evenKernel.profStage1 v 456) 456)

/-- At `β = 456π/3612`, the stored values `evNode456` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode456_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 456)
      (fun v ↦ evenKernel.profStage1 v 456) 456 evNode456 = true := by
  decide +kernel

/-- The packed values at the node `457`. -/
def evNode457 : ℕ := precomputed% 2280 0x04361f81b63355f9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 457)
    (fun v ↦ evenKernel.profStage1 v 457) 457)

/-- At `β = 457π/3612`, the stored values `evNode457` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode457_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 457)
      (fun v ↦ evenKernel.profStage1 v 457) 457 evNode457 = true := by
  decide +kernel

/-- The packed values at the node `458`. -/
def evNode458 : ℕ := precomputed% 2280 0x1cd98a3b91412a3d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 458)
    (fun v ↦ evenKernel.profStage1 v 458) 458)

/-- At `β = 458π/3612`, the stored values `evNode458` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode458_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 458)
      (fun v ↦ evenKernel.profStage1 v 458) 458 evNode458 = true := by
  decide +kernel

/-- The packed values at the node `459`. -/
def evNode459 : ℕ := precomputed% 2280 0xf72ebff64773c2ca
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 459)
    (fun v ↦ evenKernel.profStage1 v 459) 459)

/-- At `β = 459π/3612`, the stored values `evNode459` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode459_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 459)
      (fun v ↦ evenKernel.profStage1 v 459) 459 evNode459 = true := by
  decide +kernel

/-- The packed values at the node `460`. -/
def evNode460 : ℕ := precomputed% 2280 0xd2a3504c86470da4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 460)
    (fun v ↦ evenKernel.profStage1 v 460) 460)

/-- At `β = 460π/3612`, the stored values `evNode460` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode460_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 460)
      (fun v ↦ evenKernel.profStage1 v 460) 460 evNode460 = true := by
  decide +kernel

/-- The packed values at the node `461`. -/
def evNode461 : ℕ := precomputed% 2280 0x47c482ca60310db3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 461)
    (fun v ↦ evenKernel.profStage1 v 461) 461)

/-- At `β = 461π/3612`, the stored values `evNode461` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode461_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 461)
      (fun v ↦ evenKernel.profStage1 v 461) 461 evNode461 = true := by
  decide +kernel

/-- The packed values at the node `462`. -/
def evNode462 : ℕ := precomputed% 2280 0x66eb52211e4a6b39
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 462)
    (fun v ↦ evenKernel.profStage1 v 462) 462)

/-- At `β = 462π/3612`, the stored values `evNode462` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode462_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 462)
      (fun v ↦ evenKernel.profStage1 v 462) 462 evNode462 = true := by
  decide +kernel

/-- The packed values at the node `463`. -/
def evNode463 : ℕ := precomputed% 2280 0xe3a2a42d6486d92f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 463)
    (fun v ↦ evenKernel.profStage1 v 463) 463)

/-- At `β = 463π/3612`, the stored values `evNode463` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode463_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 463)
      (fun v ↦ evenKernel.profStage1 v 463) 463 evNode463 = true := by
  decide +kernel

/-- The packed values at the node `464`. -/
def evNode464 : ℕ := precomputed% 2280 0x10c5b663113bf149
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 464)
    (fun v ↦ evenKernel.profStage1 v 464) 464)

/-- At `β = 464π/3612`, the stored values `evNode464` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode464_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 464)
      (fun v ↦ evenKernel.profStage1 v 464) 464 evNode464 = true := by
  decide +kernel

/-- The packed values at the node `465`. -/
def evNode465 : ℕ := precomputed% 2280 0xad36d14081a7e210
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 465)
    (fun v ↦ evenKernel.profStage1 v 465) 465)

/-- At `β = 465π/3612`, the stored values `evNode465` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode465_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 465)
      (fun v ↦ evenKernel.profStage1 v 465) 465 evNode465 = true := by
  decide +kernel

/-- The packed values at the node `466`. -/
def evNode466 : ℕ := precomputed% 2280 0xf7dd86db996fe815
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 466)
    (fun v ↦ evenKernel.profStage1 v 466) 466)

/-- At `β = 466π/3612`, the stored values `evNode466` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode466_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 466)
      (fun v ↦ evenKernel.profStage1 v 466) 466 evNode466 = true := by
  decide +kernel

/-- The packed values at the node `467`. -/
def evNode467 : ℕ := precomputed% 2280 0x6a2efcfb69334e98
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 467)
    (fun v ↦ evenKernel.profStage1 v 467) 467)

/-- At `β = 467π/3612`, the stored values `evNode467` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode467_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 467)
      (fun v ↦ evenKernel.profStage1 v 467) 467 evNode467 = true := by
  decide +kernel

/-- The packed values at the node `468`. -/
def evNode468 : ℕ := precomputed% 2280 0x8b8f19cc755e34d1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 468)
    (fun v ↦ evenKernel.profStage1 v 468) 468)

/-- At `β = 468π/3612`, the stored values `evNode468` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode468_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 468)
      (fun v ↦ evenKernel.profStage1 v 468) 468 evNode468 = true := by
  decide +kernel

/-- The packed values at the node `469`. -/
def evNode469 : ℕ := precomputed% 2280 0x5a90df8e09dc2a4e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 469)
    (fun v ↦ evenKernel.profStage1 v 469) 469)

/-- At `β = 469π/3612`, the stored values `evNode469` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode469_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 469)
      (fun v ↦ evenKernel.profStage1 v 469) 469 evNode469 = true := by
  decide +kernel

/-- The packed values at the node `470`. -/
def evNode470 : ℕ := precomputed% 2280 0x67eb52a4638270d7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 470)
    (fun v ↦ evenKernel.profStage1 v 470) 470)

/-- At `β = 470π/3612`, the stored values `evNode470` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode470_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 470)
      (fun v ↦ evenKernel.profStage1 v 470) 470 evNode470 = true := by
  decide +kernel

/-- The packed values at the node `471`. -/
def evNode471 : ℕ := precomputed% 2280 0x994723e2caaec818
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 471)
    (fun v ↦ evenKernel.profStage1 v 471) 471)

/-- At `β = 471π/3612`, the stored values `evNode471` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode471_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 471)
      (fun v ↦ evenKernel.profStage1 v 471) 471 evNode471 = true := by
  decide +kernel

/-- The packed values at the node `472`. -/
def evNode472 : ℕ := precomputed% 2280 0xf6616761306d04ef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 472)
    (fun v ↦ evenKernel.profStage1 v 472) 472)

/-- At `β = 472π/3612`, the stored values `evNode472` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode472_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 472)
      (fun v ↦ evenKernel.profStage1 v 472) 472 evNode472 = true := by
  decide +kernel

/-- The packed values at the node `473`. -/
def evNode473 : ℕ := precomputed% 2280 0xcd75d9c7808c144a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 473)
    (fun v ↦ evenKernel.profStage1 v 473) 473)

/-- At `β = 473π/3612`, the stored values `evNode473` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode473_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 473)
      (fun v ↦ evenKernel.profStage1 v 473) 473 evNode473 = true := by
  decide +kernel

/-- The packed values at the node `474`. -/
def evNode474 : ℕ := precomputed% 2280 0xdb9e0a4e470654a3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 474)
    (fun v ↦ evenKernel.profStage1 v 474) 474)

/-- At `β = 474π/3612`, the stored values `evNode474` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode474_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 474)
      (fun v ↦ evenKernel.profStage1 v 474) 474 evNode474 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
