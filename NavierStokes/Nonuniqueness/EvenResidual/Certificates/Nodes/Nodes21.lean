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
# The even residual pairings at the nodes 525 to 549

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

/-- The packed values at the node `525`. -/
def evNode525 : ℕ := precomputed% 2280 0x66a5637848e2412d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 525)
    (fun v ↦ evenKernel.profStage1 v 525) 525)

/-- At `β = 525π/3612`, the stored values `evNode525` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode525_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 525)
      (fun v ↦ evenKernel.profStage1 v 525) 525 evNode525 = true := by
  decide +kernel

/-- The packed values at the node `526`. -/
def evNode526 : ℕ := precomputed% 2280 0x1235f9616b532d54
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 526)
    (fun v ↦ evenKernel.profStage1 v 526) 526)

/-- At `β = 526π/3612`, the stored values `evNode526` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode526_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 526)
      (fun v ↦ evenKernel.profStage1 v 526) 526 evNode526 = true := by
  decide +kernel

/-- The packed values at the node `527`. -/
def evNode527 : ℕ := precomputed% 2280 0x8c94714fe752a266
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 527)
    (fun v ↦ evenKernel.profStage1 v 527) 527)

/-- At `β = 527π/3612`, the stored values `evNode527` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode527_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 527)
      (fun v ↦ evenKernel.profStage1 v 527) 527 evNode527 = true := by
  decide +kernel

/-- The packed values at the node `528`. -/
def evNode528 : ℕ := precomputed% 2280 0x8968cdfc11c3f295
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 528)
    (fun v ↦ evenKernel.profStage1 v 528) 528)

/-- At `β = 528π/3612`, the stored values `evNode528` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode528_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 528)
      (fun v ↦ evenKernel.profStage1 v 528) 528 evNode528 = true := by
  decide +kernel

/-- The packed values at the node `529`. -/
def evNode529 : ℕ := precomputed% 2280 0x93ac3733e4c0ac0d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 529)
    (fun v ↦ evenKernel.profStage1 v 529) 529)

/-- At `β = 529π/3612`, the stored values `evNode529` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode529_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 529)
      (fun v ↦ evenKernel.profStage1 v 529) 529 evNode529 = true := by
  decide +kernel

/-- The packed values at the node `530`. -/
def evNode530 : ℕ := precomputed% 2280 0x4b225184521a7ed3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 530)
    (fun v ↦ evenKernel.profStage1 v 530) 530)

/-- At `β = 530π/3612`, the stored values `evNode530` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode530_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 530)
      (fun v ↦ evenKernel.profStage1 v 530) 530 evNode530 = true := by
  decide +kernel

/-- The packed values at the node `531`. -/
def evNode531 : ℕ := precomputed% 2280 0xa54d571805ee2458
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 531)
    (fun v ↦ evenKernel.profStage1 v 531) 531)

/-- At `β = 531π/3612`, the stored values `evNode531` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode531_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 531)
      (fun v ↦ evenKernel.profStage1 v 531) 531 evNode531 = true := by
  decide +kernel

/-- The packed values at the node `532`. -/
def evNode532 : ℕ := precomputed% 2280 0x30b30b26d4b47909
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 532)
    (fun v ↦ evenKernel.profStage1 v 532) 532)

/-- At `β = 532π/3612`, the stored values `evNode532` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode532_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 532)
      (fun v ↦ evenKernel.profStage1 v 532) 532 evNode532 = true := by
  decide +kernel

/-- The packed values at the node `533`. -/
def evNode533 : ℕ := precomputed% 2280 0x3aadf4142a65bbe9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 533)
    (fun v ↦ evenKernel.profStage1 v 533) 533)

/-- At `β = 533π/3612`, the stored values `evNode533` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode533_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 533)
      (fun v ↦ evenKernel.profStage1 v 533) 533 evNode533 = true := by
  decide +kernel

/-- The packed values at the node `534`. -/
def evNode534 : ℕ := precomputed% 2280 0x2ce72c670bfa5847
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 534)
    (fun v ↦ evenKernel.profStage1 v 534) 534)

/-- At `β = 534π/3612`, the stored values `evNode534` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode534_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 534)
      (fun v ↦ evenKernel.profStage1 v 534) 534 evNode534 = true := by
  decide +kernel

/-- The packed values at the node `535`. -/
def evNode535 : ℕ := precomputed% 2280 0x684ff650f0878c0e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 535)
    (fun v ↦ evenKernel.profStage1 v 535) 535)

/-- At `β = 535π/3612`, the stored values `evNode535` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode535_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 535)
      (fun v ↦ evenKernel.profStage1 v 535) 535 evNode535 = true := by
  decide +kernel

/-- The packed values at the node `536`. -/
def evNode536 : ℕ := precomputed% 2280 0xbf7205fd026dd023
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 536)
    (fun v ↦ evenKernel.profStage1 v 536) 536)

/-- At `β = 536π/3612`, the stored values `evNode536` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode536_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 536)
      (fun v ↦ evenKernel.profStage1 v 536) 536 evNode536 = true := by
  decide +kernel

/-- The packed values at the node `537`. -/
def evNode537 : ℕ := precomputed% 2280 0x92e885e707d67013
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 537)
    (fun v ↦ evenKernel.profStage1 v 537) 537)

/-- At `β = 537π/3612`, the stored values `evNode537` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode537_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 537)
      (fun v ↦ evenKernel.profStage1 v 537) 537 evNode537 = true := by
  decide +kernel

/-- The packed values at the node `538`. -/
def evNode538 : ℕ := precomputed% 2280 0x3def3a70f24b70b8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 538)
    (fun v ↦ evenKernel.profStage1 v 538) 538)

/-- At `β = 538π/3612`, the stored values `evNode538` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode538_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 538)
      (fun v ↦ evenKernel.profStage1 v 538) 538 evNode538 = true := by
  decide +kernel

/-- The packed values at the node `539`. -/
def evNode539 : ℕ := precomputed% 2280 0xf19f4883e3453f0b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 539)
    (fun v ↦ evenKernel.profStage1 v 539) 539)

/-- At `β = 539π/3612`, the stored values `evNode539` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode539_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 539)
      (fun v ↦ evenKernel.profStage1 v 539) 539 evNode539 = true := by
  decide +kernel

/-- The packed values at the node `540`. -/
def evNode540 : ℕ := precomputed% 2280 0xe090eec13310a31c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 540)
    (fun v ↦ evenKernel.profStage1 v 540) 540)

/-- At `β = 540π/3612`, the stored values `evNode540` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode540_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 540)
      (fun v ↦ evenKernel.profStage1 v 540) 540 evNode540 = true := by
  decide +kernel

/-- The packed values at the node `541`. -/
def evNode541 : ℕ := precomputed% 2280 0xbe0e10b6a14a864b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 541)
    (fun v ↦ evenKernel.profStage1 v 541) 541)

/-- At `β = 541π/3612`, the stored values `evNode541` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode541_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 541)
      (fun v ↦ evenKernel.profStage1 v 541) 541 evNode541 = true := by
  decide +kernel

/-- The packed values at the node `542`. -/
def evNode542 : ℕ := precomputed% 2280 0x8201d7313330ce40
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 542)
    (fun v ↦ evenKernel.profStage1 v 542) 542)

/-- At `β = 542π/3612`, the stored values `evNode542` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode542_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 542)
      (fun v ↦ evenKernel.profStage1 v 542) 542 evNode542 = true := by
  decide +kernel

/-- The packed values at the node `543`. -/
def evNode543 : ℕ := precomputed% 2280 0x057e29f52ef8651f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 543)
    (fun v ↦ evenKernel.profStage1 v 543) 543)

/-- At `β = 543π/3612`, the stored values `evNode543` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode543_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 543)
      (fun v ↦ evenKernel.profStage1 v 543) 543 evNode543 = true := by
  decide +kernel

/-- The packed values at the node `544`. -/
def evNode544 : ℕ := precomputed% 2280 0x65ff38a25ece855f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 544)
    (fun v ↦ evenKernel.profStage1 v 544) 544)

/-- At `β = 544π/3612`, the stored values `evNode544` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode544_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 544)
      (fun v ↦ evenKernel.profStage1 v 544) 544 evNode544 = true := by
  decide +kernel

/-- The packed values at the node `545`. -/
def evNode545 : ℕ := precomputed% 2280 0x5f1792b7281f2bd4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 545)
    (fun v ↦ evenKernel.profStage1 v 545) 545)

/-- At `β = 545π/3612`, the stored values `evNode545` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode545_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 545)
      (fun v ↦ evenKernel.profStage1 v 545) 545 evNode545 = true := by
  decide +kernel

/-- The packed values at the node `546`. -/
def evNode546 : ℕ := precomputed% 2280 0xbe2fe201243a2d91
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 546)
    (fun v ↦ evenKernel.profStage1 v 546) 546)

/-- At `β = 546π/3612`, the stored values `evNode546` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode546_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 546)
      (fun v ↦ evenKernel.profStage1 v 546) 546 evNode546 = true := by
  decide +kernel

/-- The packed values at the node `547`. -/
def evNode547 : ℕ := precomputed% 2280 0x96168139bde77c32
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 547)
    (fun v ↦ evenKernel.profStage1 v 547) 547)

/-- At `β = 547π/3612`, the stored values `evNode547` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode547_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 547)
      (fun v ↦ evenKernel.profStage1 v 547) 547 evNode547 = true := by
  decide +kernel

/-- The packed values at the node `548`. -/
def evNode548 : ℕ := precomputed% 2280 0xde24120559cbffbe
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 548)
    (fun v ↦ evenKernel.profStage1 v 548) 548)

/-- At `β = 548π/3612`, the stored values `evNode548` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode548_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 548)
      (fun v ↦ evenKernel.profStage1 v 548) 548 evNode548 = true := by
  decide +kernel

/-- The packed values at the node `549`. -/
def evNode549 : ℕ := precomputed% 2280 0x8a5e969883a2f953
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 549)
    (fun v ↦ evenKernel.profStage1 v 549) 549)

/-- At `β = 549π/3612`, the stored values `evNode549` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode549_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 549)
      (fun v ↦ evenKernel.profStage1 v 549) 549 evNode549 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
