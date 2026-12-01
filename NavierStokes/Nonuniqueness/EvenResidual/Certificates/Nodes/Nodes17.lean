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
# The even residual pairings at the nodes 425 to 449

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

/-- The packed values at the node `425`. -/
def evNode425 : ℕ := precomputed% 2280 0x4196487ef70c4749
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 425)
    (fun v ↦ evenKernel.profStage1 v 425) 425)

/-- At `β = 425π/3612`, the stored values `evNode425` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode425_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 425)
      (fun v ↦ evenKernel.profStage1 v 425) 425 evNode425 = true := by
  decide +kernel

/-- The packed values at the node `426`. -/
def evNode426 : ℕ := precomputed% 2280 0xf07e13df75080e76
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 426)
    (fun v ↦ evenKernel.profStage1 v 426) 426)

/-- At `β = 426π/3612`, the stored values `evNode426` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode426_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 426)
      (fun v ↦ evenKernel.profStage1 v 426) 426 evNode426 = true := by
  decide +kernel

/-- The packed values at the node `427`. -/
def evNode427 : ℕ := precomputed% 2280 0xb016388a949228ca
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 427)
    (fun v ↦ evenKernel.profStage1 v 427) 427)

/-- At `β = 427π/3612`, the stored values `evNode427` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode427_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 427)
      (fun v ↦ evenKernel.profStage1 v 427) 427 evNode427 = true := by
  decide +kernel

/-- The packed values at the node `428`. -/
def evNode428 : ℕ := precomputed% 2280 0x3945fdb888073483
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 428)
    (fun v ↦ evenKernel.profStage1 v 428) 428)

/-- At `β = 428π/3612`, the stored values `evNode428` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode428_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 428)
      (fun v ↦ evenKernel.profStage1 v 428) 428 evNode428 = true := by
  decide +kernel

/-- The packed values at the node `429`. -/
def evNode429 : ℕ := precomputed% 2280 0x3dd77dfeaf605688
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 429)
    (fun v ↦ evenKernel.profStage1 v 429) 429)

/-- At `β = 429π/3612`, the stored values `evNode429` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode429_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 429)
      (fun v ↦ evenKernel.profStage1 v 429) 429 evNode429 = true := by
  decide +kernel

/-- The packed values at the node `430`. -/
def evNode430 : ℕ := precomputed% 2280 0x2dc2b00136e3bb47
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 430)
    (fun v ↦ evenKernel.profStage1 v 430) 430)

/-- At `β = 430π/3612`, the stored values `evNode430` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode430_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 430)
      (fun v ↦ evenKernel.profStage1 v 430) 430 evNode430 = true := by
  decide +kernel

/-- The packed values at the node `431`. -/
def evNode431 : ℕ := precomputed% 2280 0xe7b8fccd7bb66a4b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 431)
    (fun v ↦ evenKernel.profStage1 v 431) 431)

/-- At `β = 431π/3612`, the stored values `evNode431` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode431_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 431)
      (fun v ↦ evenKernel.profStage1 v 431) 431 evNode431 = true := by
  decide +kernel

/-- The packed values at the node `432`. -/
def evNode432 : ℕ := precomputed% 2280 0x4af04e44afc6b836
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 432)
    (fun v ↦ evenKernel.profStage1 v 432) 432)

/-- At `β = 432π/3612`, the stored values `evNode432` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode432_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 432)
      (fun v ↦ evenKernel.profStage1 v 432) 432 evNode432 = true := by
  decide +kernel

/-- The packed values at the node `433`. -/
def evNode433 : ℕ := precomputed% 2280 0x19869190cade0fc9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 433)
    (fun v ↦ evenKernel.profStage1 v 433) 433)

/-- At `β = 433π/3612`, the stored values `evNode433` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode433_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 433)
      (fun v ↦ evenKernel.profStage1 v 433) 433 evNode433 = true := by
  decide +kernel

/-- The packed values at the node `434`. -/
def evNode434 : ℕ := precomputed% 2280 0xf451d01feb06d0d3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 434)
    (fun v ↦ evenKernel.profStage1 v 434) 434)

/-- At `β = 434π/3612`, the stored values `evNode434` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode434_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 434)
      (fun v ↦ evenKernel.profStage1 v 434) 434 evNode434 = true := by
  decide +kernel

/-- The packed values at the node `435`. -/
def evNode435 : ℕ := precomputed% 2280 0x70a2247312cd11b8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 435)
    (fun v ↦ evenKernel.profStage1 v 435) 435)

/-- At `β = 435π/3612`, the stored values `evNode435` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode435_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 435)
      (fun v ↦ evenKernel.profStage1 v 435) 435 evNode435 = true := by
  decide +kernel

/-- The packed values at the node `436`. -/
def evNode436 : ℕ := precomputed% 2280 0xdc24601f77da00c1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 436)
    (fun v ↦ evenKernel.profStage1 v 436) 436)

/-- At `β = 436π/3612`, the stored values `evNode436` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode436_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 436)
      (fun v ↦ evenKernel.profStage1 v 436) 436 evNode436 = true := by
  decide +kernel

/-- The packed values at the node `437`. -/
def evNode437 : ℕ := precomputed% 2280 0x9b18fc350aba0dfe
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 437)
    (fun v ↦ evenKernel.profStage1 v 437) 437)

/-- At `β = 437π/3612`, the stored values `evNode437` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode437_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 437)
      (fun v ↦ evenKernel.profStage1 v 437) 437 evNode437 = true := by
  decide +kernel

/-- The packed values at the node `438`. -/
def evNode438 : ℕ := precomputed% 2280 0x107657e4c8a3dfc5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 438)
    (fun v ↦ evenKernel.profStage1 v 438) 438)

/-- At `β = 438π/3612`, the stored values `evNode438` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode438_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 438)
      (fun v ↦ evenKernel.profStage1 v 438) 438 evNode438 = true := by
  decide +kernel

/-- The packed values at the node `439`. -/
def evNode439 : ℕ := precomputed% 2280 0x7b7d0917437702ff
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 439)
    (fun v ↦ evenKernel.profStage1 v 439) 439)

/-- At `β = 439π/3612`, the stored values `evNode439` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode439_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 439)
      (fun v ↦ evenKernel.profStage1 v 439) 439 evNode439 = true := by
  decide +kernel

/-- The packed values at the node `440`. -/
def evNode440 : ℕ := precomputed% 2280 0xfa1bd060cc9ea24a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 440)
    (fun v ↦ evenKernel.profStage1 v 440) 440)

/-- At `β = 440π/3612`, the stored values `evNode440` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode440_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 440)
      (fun v ↦ evenKernel.profStage1 v 440) 440 evNode440 = true := by
  decide +kernel

/-- The packed values at the node `441`. -/
def evNode441 : ℕ := precomputed% 2280 0xbf628d07f112de02
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 441)
    (fun v ↦ evenKernel.profStage1 v 441) 441)

/-- At `β = 441π/3612`, the stored values `evNode441` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode441_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 441)
      (fun v ↦ evenKernel.profStage1 v 441) 441 evNode441 = true := by
  decide +kernel

/-- The packed values at the node `442`. -/
def evNode442 : ℕ := precomputed% 2280 0xd2c9b138cde403a0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 442)
    (fun v ↦ evenKernel.profStage1 v 442) 442)

/-- At `β = 442π/3612`, the stored values `evNode442` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode442_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 442)
      (fun v ↦ evenKernel.profStage1 v 442) 442 evNode442 = true := by
  decide +kernel

/-- The packed values at the node `443`. -/
def evNode443 : ℕ := precomputed% 2280 0x351d56a2c9006e87
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 443)
    (fun v ↦ evenKernel.profStage1 v 443) 443)

/-- At `β = 443π/3612`, the stored values `evNode443` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode443_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 443)
      (fun v ↦ evenKernel.profStage1 v 443) 443 evNode443 = true := by
  decide +kernel

/-- The packed values at the node `444`. -/
def evNode444 : ℕ := precomputed% 2280 0x64b44842eae6f505
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 444)
    (fun v ↦ evenKernel.profStage1 v 444) 444)

/-- At `β = 444π/3612`, the stored values `evNode444` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode444_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 444)
      (fun v ↦ evenKernel.profStage1 v 444) 444 evNode444 = true := by
  decide +kernel

/-- The packed values at the node `445`. -/
def evNode445 : ℕ := precomputed% 2280 0x272631089f534c29
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 445)
    (fun v ↦ evenKernel.profStage1 v 445) 445)

/-- At `β = 445π/3612`, the stored values `evNode445` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode445_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 445)
      (fun v ↦ evenKernel.profStage1 v 445) 445 evNode445 = true := by
  decide +kernel

/-- The packed values at the node `446`. -/
def evNode446 : ℕ := precomputed% 2280 0xa0f48322513b45be
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 446)
    (fun v ↦ evenKernel.profStage1 v 446) 446)

/-- At `β = 446π/3612`, the stored values `evNode446` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode446_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 446)
      (fun v ↦ evenKernel.profStage1 v 446) 446 evNode446 = true := by
  decide +kernel

/-- The packed values at the node `447`. -/
def evNode447 : ℕ := precomputed% 2280 0x697137435cf2fe72
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 447)
    (fun v ↦ evenKernel.profStage1 v 447) 447)

/-- At `β = 447π/3612`, the stored values `evNode447` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode447_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 447)
      (fun v ↦ evenKernel.profStage1 v 447) 447 evNode447 = true := by
  decide +kernel

/-- The packed values at the node `448`. -/
def evNode448 : ℕ := precomputed% 2280 0xd7d52c56cd036f55
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 448)
    (fun v ↦ evenKernel.profStage1 v 448) 448)

/-- At `β = 448π/3612`, the stored values `evNode448` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode448_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 448)
      (fun v ↦ evenKernel.profStage1 v 448) 448 evNode448 = true := by
  decide +kernel

/-- The packed values at the node `449`. -/
def evNode449 : ℕ := precomputed% 2280 0xf0c4fb0f97ff2e75
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 449)
    (fun v ↦ evenKernel.profStage1 v 449) 449)

/-- At `β = 449π/3612`, the stored values `evNode449` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode449_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 449)
      (fun v ↦ evenKernel.profStage1 v 449) 449 evNode449 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
