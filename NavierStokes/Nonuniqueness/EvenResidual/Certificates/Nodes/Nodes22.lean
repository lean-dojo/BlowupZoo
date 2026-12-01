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
# The even residual pairings at the nodes 550 to 574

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

/-- The packed values at the node `550`. -/
def evNode550 : ℕ := precomputed% 2280 0x94979ea870d6b4b8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 550)
    (fun v ↦ evenKernel.profStage1 v 550) 550)

/-- At `β = 550π/3612`, the stored values `evNode550` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode550_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 550)
      (fun v ↦ evenKernel.profStage1 v 550) 550 evNode550 = true := by
  decide +kernel

/-- The packed values at the node `551`. -/
def evNode551 : ℕ := precomputed% 2280 0xa8bd3fc3e4d335f2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 551)
    (fun v ↦ evenKernel.profStage1 v 551) 551)

/-- At `β = 551π/3612`, the stored values `evNode551` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode551_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 551)
      (fun v ↦ evenKernel.profStage1 v 551) 551 evNode551 = true := by
  decide +kernel

/-- The packed values at the node `552`. -/
def evNode552 : ℕ := precomputed% 2280 0xc9b51ab1e7f9633f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 552)
    (fun v ↦ evenKernel.profStage1 v 552) 552)

/-- At `β = 552π/3612`, the stored values `evNode552` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode552_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 552)
      (fun v ↦ evenKernel.profStage1 v 552) 552 evNode552 = true := by
  decide +kernel

/-- The packed values at the node `553`. -/
def evNode553 : ℕ := precomputed% 2280 0x63297797af2c8fcd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 553)
    (fun v ↦ evenKernel.profStage1 v 553) 553)

/-- At `β = 553π/3612`, the stored values `evNode553` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode553_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 553)
      (fun v ↦ evenKernel.profStage1 v 553) 553 evNode553 = true := by
  decide +kernel

/-- The packed values at the node `554`. -/
def evNode554 : ℕ := precomputed% 2280 0xc6bf7775bac81076
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 554)
    (fun v ↦ evenKernel.profStage1 v 554) 554)

/-- At `β = 554π/3612`, the stored values `evNode554` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode554_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 554)
      (fun v ↦ evenKernel.profStage1 v 554) 554 evNode554 = true := by
  decide +kernel

/-- The packed values at the node `555`. -/
def evNode555 : ℕ := precomputed% 2280 0xf6c9cb22055a1b0f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 555)
    (fun v ↦ evenKernel.profStage1 v 555) 555)

/-- At `β = 555π/3612`, the stored values `evNode555` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode555_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 555)
      (fun v ↦ evenKernel.profStage1 v 555) 555 evNode555 = true := by
  decide +kernel

/-- The packed values at the node `556`. -/
def evNode556 : ℕ := precomputed% 2280 0x73d6c4c8bcfd0a9d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 556)
    (fun v ↦ evenKernel.profStage1 v 556) 556)

/-- At `β = 556π/3612`, the stored values `evNode556` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode556_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 556)
      (fun v ↦ evenKernel.profStage1 v 556) 556 evNode556 = true := by
  decide +kernel

/-- The packed values at the node `557`. -/
def evNode557 : ℕ := precomputed% 2280 0xcd41b2bf4c4b7050
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 557)
    (fun v ↦ evenKernel.profStage1 v 557) 557)

/-- At `β = 557π/3612`, the stored values `evNode557` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode557_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 557)
      (fun v ↦ evenKernel.profStage1 v 557) 557 evNode557 = true := by
  decide +kernel

/-- The packed values at the node `558`. -/
def evNode558 : ℕ := precomputed% 2280 0x72f52ad358d068fb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 558)
    (fun v ↦ evenKernel.profStage1 v 558) 558)

/-- At `β = 558π/3612`, the stored values `evNode558` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode558_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 558)
      (fun v ↦ evenKernel.profStage1 v 558) 558 evNode558 = true := by
  decide +kernel

/-- The packed values at the node `559`. -/
def evNode559 : ℕ := precomputed% 2280 0x0622d63d5b1d01dc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 559)
    (fun v ↦ evenKernel.profStage1 v 559) 559)

/-- At `β = 559π/3612`, the stored values `evNode559` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode559_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 559)
      (fun v ↦ evenKernel.profStage1 v 559) 559 evNode559 = true := by
  decide +kernel

/-- The packed values at the node `560`. -/
def evNode560 : ℕ := precomputed% 2280 0x5b1e197bad529ee6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 560)
    (fun v ↦ evenKernel.profStage1 v 560) 560)

/-- At `β = 560π/3612`, the stored values `evNode560` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode560_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 560)
      (fun v ↦ evenKernel.profStage1 v 560) 560 evNode560 = true := by
  decide +kernel

/-- The packed values at the node `561`. -/
def evNode561 : ℕ := precomputed% 2280 0x250901f8a045f010
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 561)
    (fun v ↦ evenKernel.profStage1 v 561) 561)

/-- At `β = 561π/3612`, the stored values `evNode561` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode561_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 561)
      (fun v ↦ evenKernel.profStage1 v 561) 561 evNode561 = true := by
  decide +kernel

/-- The packed values at the node `562`. -/
def evNode562 : ℕ := precomputed% 2280 0xebfd5354bb66076e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 562)
    (fun v ↦ evenKernel.profStage1 v 562) 562)

/-- At `β = 562π/3612`, the stored values `evNode562` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode562_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 562)
      (fun v ↦ evenKernel.profStage1 v 562) 562 evNode562 = true := by
  decide +kernel

/-- The packed values at the node `563`. -/
def evNode563 : ℕ := precomputed% 2280 0x5c0d421b06563e7f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 563)
    (fun v ↦ evenKernel.profStage1 v 563) 563)

/-- At `β = 563π/3612`, the stored values `evNode563` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode563_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 563)
      (fun v ↦ evenKernel.profStage1 v 563) 563 evNode563 = true := by
  decide +kernel

/-- The packed values at the node `564`. -/
def evNode564 : ℕ := precomputed% 2280 0xbfe63ed1405539fe
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 564)
    (fun v ↦ evenKernel.profStage1 v 564) 564)

/-- At `β = 564π/3612`, the stored values `evNode564` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode564_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 564)
      (fun v ↦ evenKernel.profStage1 v 564) 564 evNode564 = true := by
  decide +kernel

/-- The packed values at the node `565`. -/
def evNode565 : ℕ := precomputed% 2280 0x8eb8af7be595ca5e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 565)
    (fun v ↦ evenKernel.profStage1 v 565) 565)

/-- At `β = 565π/3612`, the stored values `evNode565` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode565_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 565)
      (fun v ↦ evenKernel.profStage1 v 565) 565 evNode565 = true := by
  decide +kernel

/-- The packed values at the node `566`. -/
def evNode566 : ℕ := precomputed% 2280 0x59caa8b20b09fcf2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 566)
    (fun v ↦ evenKernel.profStage1 v 566) 566)

/-- At `β = 566π/3612`, the stored values `evNode566` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode566_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 566)
      (fun v ↦ evenKernel.profStage1 v 566) 566 evNode566 = true := by
  decide +kernel

/-- The packed values at the node `567`. -/
def evNode567 : ℕ := precomputed% 2280 0x568675792a1898a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 567)
    (fun v ↦ evenKernel.profStage1 v 567) 567)

/-- At `β = 567π/3612`, the stored values `evNode567` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode567_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 567)
      (fun v ↦ evenKernel.profStage1 v 567) 567 evNode567 = true := by
  decide +kernel

/-- The packed values at the node `568`. -/
def evNode568 : ℕ := precomputed% 2280 0xef88b651b9d2f6ef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 568)
    (fun v ↦ evenKernel.profStage1 v 568) 568)

/-- At `β = 568π/3612`, the stored values `evNode568` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode568_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 568)
      (fun v ↦ evenKernel.profStage1 v 568) 568 evNode568 = true := by
  decide +kernel

/-- The packed values at the node `569`. -/
def evNode569 : ℕ := precomputed% 2280 0x4c70869325bf27ea
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 569)
    (fun v ↦ evenKernel.profStage1 v 569) 569)

/-- At `β = 569π/3612`, the stored values `evNode569` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode569_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 569)
      (fun v ↦ evenKernel.profStage1 v 569) 569 evNode569 = true := by
  decide +kernel

/-- The packed values at the node `570`. -/
def evNode570 : ℕ := precomputed% 2280 0x4c3018e6c40ec81c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 570)
    (fun v ↦ evenKernel.profStage1 v 570) 570)

/-- At `β = 570π/3612`, the stored values `evNode570` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode570_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 570)
      (fun v ↦ evenKernel.profStage1 v 570) 570 evNode570 = true := by
  decide +kernel

/-- The packed values at the node `571`. -/
def evNode571 : ℕ := precomputed% 2280 0x3eee9211cabfddfd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 571)
    (fun v ↦ evenKernel.profStage1 v 571) 571)

/-- At `β = 571π/3612`, the stored values `evNode571` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode571_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 571)
      (fun v ↦ evenKernel.profStage1 v 571) 571 evNode571 = true := by
  decide +kernel

/-- The packed values at the node `572`. -/
def evNode572 : ℕ := precomputed% 2280 0x5afe6bef9a2d862d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 572)
    (fun v ↦ evenKernel.profStage1 v 572) 572)

/-- At `β = 572π/3612`, the stored values `evNode572` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode572_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 572)
      (fun v ↦ evenKernel.profStage1 v 572) 572 evNode572 = true := by
  decide +kernel

/-- The packed values at the node `573`. -/
def evNode573 : ℕ := precomputed% 2280 0x249908a182b8c85c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 573)
    (fun v ↦ evenKernel.profStage1 v 573) 573)

/-- At `β = 573π/3612`, the stored values `evNode573` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode573_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 573)
      (fun v ↦ evenKernel.profStage1 v 573) 573 evNode573 = true := by
  decide +kernel

/-- The packed values at the node `574`. -/
def evNode574 : ℕ := precomputed% 2280 0x8cd7237db1607378
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 574)
    (fun v ↦ evenKernel.profStage1 v 574) 574)

/-- At `β = 574π/3612`, the stored values `evNode574` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode574_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 574)
      (fun v ↦ evenKernel.profStage1 v 574) 574 evNode574 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
