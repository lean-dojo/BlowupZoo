/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the upper family at the nodes 540 to 569

For every node `j` of this range, `nodeLit540` to `nodeLit569` store the packed pairings of the 25
shifted fields of the upper endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `540`. -/
def nodeLit540 : ℕ := precomputed% 26775 0x40ccb5ee6437c33e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 540)
    (fun v ↦ residualKernel.profStage1 v 540) 540)

/-- The check of the node `540`. -/
theorem nodeLit540_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 540)
      (fun v ↦ residualKernel.profStage1 v 540) 540 nodeLit540 = true := by
  decide +kernel

/-- The packed pairings at the node `541`. -/
def nodeLit541 : ℕ := precomputed% 26775 0xd8bdfd33bb28961b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 541)
    (fun v ↦ residualKernel.profStage1 v 541) 541)

/-- The check of the node `541`. -/
theorem nodeLit541_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 541)
      (fun v ↦ residualKernel.profStage1 v 541) 541 nodeLit541 = true := by
  decide +kernel

/-- The packed pairings at the node `542`. -/
def nodeLit542 : ℕ := precomputed% 26775 0x97daa1a700a1eef1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 542)
    (fun v ↦ residualKernel.profStage1 v 542) 542)

/-- The check of the node `542`. -/
theorem nodeLit542_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 542)
      (fun v ↦ residualKernel.profStage1 v 542) 542 nodeLit542 = true := by
  decide +kernel

/-- The packed pairings at the node `543`. -/
def nodeLit543 : ℕ := precomputed% 26775 0x568c45cd7243c218
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 543)
    (fun v ↦ residualKernel.profStage1 v 543) 543)

/-- The check of the node `543`. -/
theorem nodeLit543_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 543)
      (fun v ↦ residualKernel.profStage1 v 543) 543 nodeLit543 = true := by
  decide +kernel

/-- The packed pairings at the node `544`. -/
def nodeLit544 : ℕ := precomputed% 26775 0x95fb8bdf959c7887
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 544)
    (fun v ↦ residualKernel.profStage1 v 544) 544)

/-- The check of the node `544`. -/
theorem nodeLit544_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 544)
      (fun v ↦ residualKernel.profStage1 v 544) 544 nodeLit544 = true := by
  decide +kernel

/-- The packed pairings at the node `545`. -/
def nodeLit545 : ℕ := precomputed% 26775 0x5c4481ec9436f410
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 545)
    (fun v ↦ residualKernel.profStage1 v 545) 545)

/-- The check of the node `545`. -/
theorem nodeLit545_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 545)
      (fun v ↦ residualKernel.profStage1 v 545) 545 nodeLit545 = true := by
  decide +kernel

/-- The packed pairings at the node `546`. -/
def nodeLit546 : ℕ := precomputed% 26775 0xfc71d7b06d270bbe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 546)
    (fun v ↦ residualKernel.profStage1 v 546) 546)

/-- The check of the node `546`. -/
theorem nodeLit546_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 546)
      (fun v ↦ residualKernel.profStage1 v 546) 546 nodeLit546 = true := by
  decide +kernel

/-- The packed pairings at the node `547`. -/
def nodeLit547 : ℕ := precomputed% 26775 0xc02e0f0ac3bc8227
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 547)
    (fun v ↦ residualKernel.profStage1 v 547) 547)

/-- The check of the node `547`. -/
theorem nodeLit547_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 547)
      (fun v ↦ residualKernel.profStage1 v 547) 547 nodeLit547 = true := by
  decide +kernel

/-- The packed pairings at the node `548`. -/
def nodeLit548 : ℕ := precomputed% 26775 0xd2248db5caf44940
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 548)
    (fun v ↦ residualKernel.profStage1 v 548) 548)

/-- The check of the node `548`. -/
theorem nodeLit548_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 548)
      (fun v ↦ residualKernel.profStage1 v 548) 548 nodeLit548 = true := by
  decide +kernel

/-- The packed pairings at the node `549`. -/
def nodeLit549 : ℕ := precomputed% 26775 0x7487ae984849abfb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 549)
    (fun v ↦ residualKernel.profStage1 v 549) 549)

/-- The check of the node `549`. -/
theorem nodeLit549_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 549)
      (fun v ↦ residualKernel.profStage1 v 549) 549 nodeLit549 = true := by
  decide +kernel

/-- The packed pairings at the node `550`. -/
def nodeLit550 : ℕ := precomputed% 26775 0xa25b4b73ab9e8198
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 550)
    (fun v ↦ residualKernel.profStage1 v 550) 550)

/-- The check of the node `550`. -/
theorem nodeLit550_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 550)
      (fun v ↦ residualKernel.profStage1 v 550) 550 nodeLit550 = true := by
  decide +kernel

/-- The packed pairings at the node `551`. -/
def nodeLit551 : ℕ := precomputed% 26775 0xc01673b7183c8f46
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 551)
    (fun v ↦ residualKernel.profStage1 v 551) 551)

/-- The check of the node `551`. -/
theorem nodeLit551_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 551)
      (fun v ↦ residualKernel.profStage1 v 551) 551 nodeLit551 = true := by
  decide +kernel

/-- The packed pairings at the node `552`. -/
def nodeLit552 : ℕ := precomputed% 26775 0xe9b657a454aad18a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 552)
    (fun v ↦ residualKernel.profStage1 v 552) 552)

/-- The check of the node `552`. -/
theorem nodeLit552_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 552)
      (fun v ↦ residualKernel.profStage1 v 552) 552 nodeLit552 = true := by
  decide +kernel

/-- The packed pairings at the node `553`. -/
def nodeLit553 : ℕ := precomputed% 26775 0x8c46d47aa2b0620d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 553)
    (fun v ↦ residualKernel.profStage1 v 553) 553)

/-- The check of the node `553`. -/
theorem nodeLit553_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 553)
      (fun v ↦ residualKernel.profStage1 v 553) 553 nodeLit553 = true := by
  decide +kernel

/-- The packed pairings at the node `554`. -/
def nodeLit554 : ℕ := precomputed% 26775 0x4e5bd0cb5bbf1f0c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 554)
    (fun v ↦ residualKernel.profStage1 v 554) 554)

/-- The check of the node `554`. -/
theorem nodeLit554_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 554)
      (fun v ↦ residualKernel.profStage1 v 554) 554 nodeLit554 = true := by
  decide +kernel

/-- The packed pairings at the node `555`. -/
def nodeLit555 : ℕ := precomputed% 26775 0x45e385f31f106db4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 555)
    (fun v ↦ residualKernel.profStage1 v 555) 555)

/-- The check of the node `555`. -/
theorem nodeLit555_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 555)
      (fun v ↦ residualKernel.profStage1 v 555) 555 nodeLit555 = true := by
  decide +kernel

/-- The packed pairings at the node `556`. -/
def nodeLit556 : ℕ := precomputed% 26775 0xade5cd3cf1243817
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 556)
    (fun v ↦ residualKernel.profStage1 v 556) 556)

/-- The check of the node `556`. -/
theorem nodeLit556_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 556)
      (fun v ↦ residualKernel.profStage1 v 556) 556 nodeLit556 = true := by
  decide +kernel

/-- The packed pairings at the node `557`. -/
def nodeLit557 : ℕ := precomputed% 26775 0xdac612172b34893e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 557)
    (fun v ↦ residualKernel.profStage1 v 557) 557)

/-- The check of the node `557`. -/
theorem nodeLit557_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 557)
      (fun v ↦ residualKernel.profStage1 v 557) 557 nodeLit557 = true := by
  decide +kernel

/-- The packed pairings at the node `558`. -/
def nodeLit558 : ℕ := precomputed% 26775 0xded5739bdfb74b89
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 558)
    (fun v ↦ residualKernel.profStage1 v 558) 558)

/-- The check of the node `558`. -/
theorem nodeLit558_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 558)
      (fun v ↦ residualKernel.profStage1 v 558) 558 nodeLit558 = true := by
  decide +kernel

/-- The packed pairings at the node `559`. -/
def nodeLit559 : ℕ := precomputed% 26775 0xcf1fdf8a40a1831b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 559)
    (fun v ↦ residualKernel.profStage1 v 559) 559)

/-- The check of the node `559`. -/
theorem nodeLit559_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 559)
      (fun v ↦ residualKernel.profStage1 v 559) 559 nodeLit559 = true := by
  decide +kernel

/-- The packed pairings at the node `560`. -/
def nodeLit560 : ℕ := precomputed% 26775 0x7f5599cd54129d59
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 560)
    (fun v ↦ residualKernel.profStage1 v 560) 560)

/-- The check of the node `560`. -/
theorem nodeLit560_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 560)
      (fun v ↦ residualKernel.profStage1 v 560) 560 nodeLit560 = true := by
  decide +kernel

/-- The packed pairings at the node `561`. -/
def nodeLit561 : ℕ := precomputed% 26775 0x6fe3ad6ce2f0e998
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 561)
    (fun v ↦ residualKernel.profStage1 v 561) 561)

/-- The check of the node `561`. -/
theorem nodeLit561_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 561)
      (fun v ↦ residualKernel.profStage1 v 561) 561 nodeLit561 = true := by
  decide +kernel

/-- The packed pairings at the node `562`. -/
def nodeLit562 : ℕ := precomputed% 26775 0x4ac84ab1ce74a3f2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 562)
    (fun v ↦ residualKernel.profStage1 v 562) 562)

/-- The check of the node `562`. -/
theorem nodeLit562_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 562)
      (fun v ↦ residualKernel.profStage1 v 562) 562 nodeLit562 = true := by
  decide +kernel

/-- The packed pairings at the node `563`. -/
def nodeLit563 : ℕ := precomputed% 26775 0x44f2dfb8d695b954
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 563)
    (fun v ↦ residualKernel.profStage1 v 563) 563)

/-- The check of the node `563`. -/
theorem nodeLit563_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 563)
      (fun v ↦ residualKernel.profStage1 v 563) 563 nodeLit563 = true := by
  decide +kernel

/-- The packed pairings at the node `564`. -/
def nodeLit564 : ℕ := precomputed% 26775 0x7a3b39a27ff4c659
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 564)
    (fun v ↦ residualKernel.profStage1 v 564) 564)

/-- The check of the node `564`. -/
theorem nodeLit564_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 564)
      (fun v ↦ residualKernel.profStage1 v 564) 564 nodeLit564 = true := by
  decide +kernel

/-- The packed pairings at the node `565`. -/
def nodeLit565 : ℕ := precomputed% 26775 0x2e5e335fd5ef1793
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 565)
    (fun v ↦ residualKernel.profStage1 v 565) 565)

/-- The check of the node `565`. -/
theorem nodeLit565_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 565)
      (fun v ↦ residualKernel.profStage1 v 565) 565 nodeLit565 = true := by
  decide +kernel

/-- The packed pairings at the node `566`. -/
def nodeLit566 : ℕ := precomputed% 26775 0x6958e6a103f127d1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 566)
    (fun v ↦ residualKernel.profStage1 v 566) 566)

/-- The check of the node `566`. -/
theorem nodeLit566_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 566)
      (fun v ↦ residualKernel.profStage1 v 566) 566 nodeLit566 = true := by
  decide +kernel

/-- The packed pairings at the node `567`. -/
def nodeLit567 : ℕ := precomputed% 26775 0x60aacd96ea5e71e3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 567)
    (fun v ↦ residualKernel.profStage1 v 567) 567)

/-- The check of the node `567`. -/
theorem nodeLit567_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 567)
      (fun v ↦ residualKernel.profStage1 v 567) 567 nodeLit567 = true := by
  decide +kernel

/-- The packed pairings at the node `568`. -/
def nodeLit568 : ℕ := precomputed% 26775 0xc6f771f216b995b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 568)
    (fun v ↦ residualKernel.profStage1 v 568) 568)

/-- The check of the node `568`. -/
theorem nodeLit568_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 568)
      (fun v ↦ residualKernel.profStage1 v 568) 568 nodeLit568 = true := by
  decide +kernel

/-- The packed pairings at the node `569`. -/
def nodeLit569 : ℕ := precomputed% 26775 0x0a11f6bfc3115455
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 569)
    (fun v ↦ residualKernel.profStage1 v 569) 569)

/-- The check of the node `569`. -/
theorem nodeLit569_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 569)
      (fun v ↦ residualKernel.profStage1 v 569) 569 nodeLit569 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
