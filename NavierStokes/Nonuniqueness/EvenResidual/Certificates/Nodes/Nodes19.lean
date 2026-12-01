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
# The even residual pairings at the nodes 475 to 499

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

/-- The packed values at the node `475`. -/
def evNode475 : ℕ := precomputed% 2280 0x0006028b34d9a5c1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 475)
    (fun v ↦ evenKernel.profStage1 v 475) 475)

/-- At `β = 475π/3612`, the stored values `evNode475` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode475_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 475)
      (fun v ↦ evenKernel.profStage1 v 475) 475 evNode475 = true := by
  decide +kernel

/-- The packed values at the node `476`. -/
def evNode476 : ℕ := precomputed% 2280 0x7ed7762afeb61607
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 476)
    (fun v ↦ evenKernel.profStage1 v 476) 476)

/-- At `β = 476π/3612`, the stored values `evNode476` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode476_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 476)
      (fun v ↦ evenKernel.profStage1 v 476) 476 evNode476 = true := by
  decide +kernel

/-- The packed values at the node `477`. -/
def evNode477 : ℕ := precomputed% 2280 0xa8d0f072c9d8fe44
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 477)
    (fun v ↦ evenKernel.profStage1 v 477) 477)

/-- At `β = 477π/3612`, the stored values `evNode477` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode477_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 477)
      (fun v ↦ evenKernel.profStage1 v 477) 477 evNode477 = true := by
  decide +kernel

/-- The packed values at the node `478`. -/
def evNode478 : ℕ := precomputed% 2280 0x698bfaad479ad3db
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 478)
    (fun v ↦ evenKernel.profStage1 v 478) 478)

/-- At `β = 478π/3612`, the stored values `evNode478` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode478_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 478)
      (fun v ↦ evenKernel.profStage1 v 478) 478 evNode478 = true := by
  decide +kernel

/-- The packed values at the node `479`. -/
def evNode479 : ℕ := precomputed% 2280 0x816e27bb60f117bf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 479)
    (fun v ↦ evenKernel.profStage1 v 479) 479)

/-- At `β = 479π/3612`, the stored values `evNode479` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode479_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 479)
      (fun v ↦ evenKernel.profStage1 v 479) 479 evNode479 = true := by
  decide +kernel

/-- The packed values at the node `480`. -/
def evNode480 : ℕ := precomputed% 2280 0xbf5f6292a513cea2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 480)
    (fun v ↦ evenKernel.profStage1 v 480) 480)

/-- At `β = 480π/3612`, the stored values `evNode480` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode480_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 480)
      (fun v ↦ evenKernel.profStage1 v 480) 480 evNode480 = true := by
  decide +kernel

/-- The packed values at the node `481`. -/
def evNode481 : ℕ := precomputed% 2280 0xbdf73461e1be9dd8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 481)
    (fun v ↦ evenKernel.profStage1 v 481) 481)

/-- At `β = 481π/3612`, the stored values `evNode481` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode481_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 481)
      (fun v ↦ evenKernel.profStage1 v 481) 481 evNode481 = true := by
  decide +kernel

/-- The packed values at the node `482`. -/
def evNode482 : ℕ := precomputed% 2280 0x9deaef85be991bef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 482)
    (fun v ↦ evenKernel.profStage1 v 482) 482)

/-- At `β = 482π/3612`, the stored values `evNode482` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode482_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 482)
      (fun v ↦ evenKernel.profStage1 v 482) 482 evNode482 = true := by
  decide +kernel

/-- The packed values at the node `483`. -/
def evNode483 : ℕ := precomputed% 2280 0x346d619f8a7e24db
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 483)
    (fun v ↦ evenKernel.profStage1 v 483) 483)

/-- At `β = 483π/3612`, the stored values `evNode483` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode483_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 483)
      (fun v ↦ evenKernel.profStage1 v 483) 483 evNode483 = true := by
  decide +kernel

/-- The packed values at the node `484`. -/
def evNode484 : ℕ := precomputed% 2280 0xb3ff4b9eebbf7081
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 484)
    (fun v ↦ evenKernel.profStage1 v 484) 484)

/-- At `β = 484π/3612`, the stored values `evNode484` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode484_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 484)
      (fun v ↦ evenKernel.profStage1 v 484) 484 evNode484 = true := by
  decide +kernel

/-- The packed values at the node `485`. -/
def evNode485 : ℕ := precomputed% 2280 0x9970d99ec26508b8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 485)
    (fun v ↦ evenKernel.profStage1 v 485) 485)

/-- At `β = 485π/3612`, the stored values `evNode485` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode485_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 485)
      (fun v ↦ evenKernel.profStage1 v 485) 485 evNode485 = true := by
  decide +kernel

/-- The packed values at the node `486`. -/
def evNode486 : ℕ := precomputed% 2280 0xa1980704bfb3f1ab
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 486)
    (fun v ↦ evenKernel.profStage1 v 486) 486)

/-- At `β = 486π/3612`, the stored values `evNode486` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode486_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 486)
      (fun v ↦ evenKernel.profStage1 v 486) 486 evNode486 = true := by
  decide +kernel

/-- The packed values at the node `487`. -/
def evNode487 : ℕ := precomputed% 2280 0x194e94c861996de5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 487)
    (fun v ↦ evenKernel.profStage1 v 487) 487)

/-- At `β = 487π/3612`, the stored values `evNode487` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode487_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 487)
      (fun v ↦ evenKernel.profStage1 v 487) 487 evNode487 = true := by
  decide +kernel

/-- The packed values at the node `488`. -/
def evNode488 : ℕ := precomputed% 2280 0x83906eac75d10c9c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 488)
    (fun v ↦ evenKernel.profStage1 v 488) 488)

/-- At `β = 488π/3612`, the stored values `evNode488` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode488_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 488)
      (fun v ↦ evenKernel.profStage1 v 488) 488 evNode488 = true := by
  decide +kernel

/-- The packed values at the node `489`. -/
def evNode489 : ℕ := precomputed% 2280 0x9542d16f5845155a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 489)
    (fun v ↦ evenKernel.profStage1 v 489) 489)

/-- At `β = 489π/3612`, the stored values `evNode489` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode489_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 489)
      (fun v ↦ evenKernel.profStage1 v 489) 489 evNode489 = true := by
  decide +kernel

/-- The packed values at the node `490`. -/
def evNode490 : ℕ := precomputed% 2280 0xc280cafe7bd8bf02
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 490)
    (fun v ↦ evenKernel.profStage1 v 490) 490)

/-- At `β = 490π/3612`, the stored values `evNode490` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode490_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 490)
      (fun v ↦ evenKernel.profStage1 v 490) 490 evNode490 = true := by
  decide +kernel

/-- The packed values at the node `491`. -/
def evNode491 : ℕ := precomputed% 2280 0xb2884df4eb36b95c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 491)
    (fun v ↦ evenKernel.profStage1 v 491) 491)

/-- At `β = 491π/3612`, the stored values `evNode491` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode491_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 491)
      (fun v ↦ evenKernel.profStage1 v 491) 491 evNode491 = true := by
  decide +kernel

/-- The packed values at the node `492`. -/
def evNode492 : ℕ := precomputed% 2280 0xce24381472515541
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 492)
    (fun v ↦ evenKernel.profStage1 v 492) 492)

/-- At `β = 492π/3612`, the stored values `evNode492` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode492_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 492)
      (fun v ↦ evenKernel.profStage1 v 492) 492 evNode492 = true := by
  decide +kernel

/-- The packed values at the node `493`. -/
def evNode493 : ℕ := precomputed% 2280 0xdf2fb2963bf68a66
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 493)
    (fun v ↦ evenKernel.profStage1 v 493) 493)

/-- At `β = 493π/3612`, the stored values `evNode493` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode493_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 493)
      (fun v ↦ evenKernel.profStage1 v 493) 493 evNode493 = true := by
  decide +kernel

/-- The packed values at the node `494`. -/
def evNode494 : ℕ := precomputed% 2280 0xe14522971e3b5309
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 494)
    (fun v ↦ evenKernel.profStage1 v 494) 494)

/-- At `β = 494π/3612`, the stored values `evNode494` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode494_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 494)
      (fun v ↦ evenKernel.profStage1 v 494) 494 evNode494 = true := by
  decide +kernel

/-- The packed values at the node `495`. -/
def evNode495 : ℕ := precomputed% 2280 0xfbdde38218c77726
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 495)
    (fun v ↦ evenKernel.profStage1 v 495) 495)

/-- At `β = 495π/3612`, the stored values `evNode495` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode495_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 495)
      (fun v ↦ evenKernel.profStage1 v 495) 495 evNode495 = true := by
  decide +kernel

/-- The packed values at the node `496`. -/
def evNode496 : ℕ := precomputed% 2280 0x4691f1cb47a79c17
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 496)
    (fun v ↦ evenKernel.profStage1 v 496) 496)

/-- At `β = 496π/3612`, the stored values `evNode496` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode496_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 496)
      (fun v ↦ evenKernel.profStage1 v 496) 496 evNode496 = true := by
  decide +kernel

/-- The packed values at the node `497`. -/
def evNode497 : ℕ := precomputed% 2280 0x1354173560223aa5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 497)
    (fun v ↦ evenKernel.profStage1 v 497) 497)

/-- At `β = 497π/3612`, the stored values `evNode497` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode497_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 497)
      (fun v ↦ evenKernel.profStage1 v 497) 497 evNode497 = true := by
  decide +kernel

/-- The packed values at the node `498`. -/
def evNode498 : ℕ := precomputed% 2280 0x2f9bfac00ed36df5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 498)
    (fun v ↦ evenKernel.profStage1 v 498) 498)

/-- At `β = 498π/3612`, the stored values `evNode498` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode498_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 498)
      (fun v ↦ evenKernel.profStage1 v 498) 498 evNode498 = true := by
  decide +kernel

/-- The packed values at the node `499`. -/
def evNode499 : ℕ := precomputed% 2280 0x4486d166d63bc9a1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 499)
    (fun v ↦ evenKernel.profStage1 v 499) 499)

/-- At `β = 499π/3612`, the stored values `evNode499` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode499_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 499)
      (fun v ↦ evenKernel.profStage1 v 499) 499 evNode499 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
