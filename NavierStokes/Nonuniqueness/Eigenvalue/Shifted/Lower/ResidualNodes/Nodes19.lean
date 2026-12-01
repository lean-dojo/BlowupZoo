/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the lower family at the nodes 570 to 599

For every node `j` of this range, `nodeLit570` to `nodeLit599` store the packed pairings of the 25
shifted fields of the lower endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `570`. -/
def nodeLit570 : ℕ := precomputed% 26775 0x0602263e5f662331
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 570)
    (fun v ↦ residualKernel.profStage1 v 570) 570)

/-- The check of the node `570`. -/
theorem nodeLit570_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 570)
      (fun v ↦ residualKernel.profStage1 v 570) 570 nodeLit570 = true := by
  decide +kernel

/-- The packed pairings at the node `571`. -/
def nodeLit571 : ℕ := precomputed% 26775 0x00c10e1a7cb151e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 571)
    (fun v ↦ residualKernel.profStage1 v 571) 571)

/-- The check of the node `571`. -/
theorem nodeLit571_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 571)
      (fun v ↦ residualKernel.profStage1 v 571) 571 nodeLit571 = true := by
  decide +kernel

/-- The packed pairings at the node `572`. -/
def nodeLit572 : ℕ := precomputed% 26775 0xcad9e8eb0e7833e0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 572)
    (fun v ↦ residualKernel.profStage1 v 572) 572)

/-- The check of the node `572`. -/
theorem nodeLit572_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 572)
      (fun v ↦ residualKernel.profStage1 v 572) 572 nodeLit572 = true := by
  decide +kernel

/-- The packed pairings at the node `573`. -/
def nodeLit573 : ℕ := precomputed% 26775 0x28299c419b443902
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 573)
    (fun v ↦ residualKernel.profStage1 v 573) 573)

/-- The check of the node `573`. -/
theorem nodeLit573_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 573)
      (fun v ↦ residualKernel.profStage1 v 573) 573 nodeLit573 = true := by
  decide +kernel

/-- The packed pairings at the node `574`. -/
def nodeLit574 : ℕ := precomputed% 26775 0xf53f3ecaa9a8a313
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 574)
    (fun v ↦ residualKernel.profStage1 v 574) 574)

/-- The check of the node `574`. -/
theorem nodeLit574_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 574)
      (fun v ↦ residualKernel.profStage1 v 574) 574 nodeLit574 = true := by
  decide +kernel

/-- The packed pairings at the node `575`. -/
def nodeLit575 : ℕ := precomputed% 26775 0xb2be0d219a7f01db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 575)
    (fun v ↦ residualKernel.profStage1 v 575) 575)

/-- The check of the node `575`. -/
theorem nodeLit575_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 575)
      (fun v ↦ residualKernel.profStage1 v 575) 575 nodeLit575 = true := by
  decide +kernel

/-- The packed pairings at the node `576`. -/
def nodeLit576 : ℕ := precomputed% 26775 0x88e5823cd563bce5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 576)
    (fun v ↦ residualKernel.profStage1 v 576) 576)

/-- The check of the node `576`. -/
theorem nodeLit576_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 576)
      (fun v ↦ residualKernel.profStage1 v 576) 576 nodeLit576 = true := by
  decide +kernel

/-- The packed pairings at the node `577`. -/
def nodeLit577 : ℕ := precomputed% 26775 0x0f500fa8473bdf5b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 577)
    (fun v ↦ residualKernel.profStage1 v 577) 577)

/-- The check of the node `577`. -/
theorem nodeLit577_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 577)
      (fun v ↦ residualKernel.profStage1 v 577) 577 nodeLit577 = true := by
  decide +kernel

/-- The packed pairings at the node `578`. -/
def nodeLit578 : ℕ := precomputed% 26775 0x9136a1aac782d63b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 578)
    (fun v ↦ residualKernel.profStage1 v 578) 578)

/-- The check of the node `578`. -/
theorem nodeLit578_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 578)
      (fun v ↦ residualKernel.profStage1 v 578) 578 nodeLit578 = true := by
  decide +kernel

/-- The packed pairings at the node `579`. -/
def nodeLit579 : ℕ := precomputed% 26775 0xccc6e9c7d1ad00ab
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 579)
    (fun v ↦ residualKernel.profStage1 v 579) 579)

/-- The check of the node `579`. -/
theorem nodeLit579_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 579)
      (fun v ↦ residualKernel.profStage1 v 579) 579 nodeLit579 = true := by
  decide +kernel

/-- The packed pairings at the node `580`. -/
def nodeLit580 : ℕ := precomputed% 26775 0xb87e495fcdb8c4d5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 580)
    (fun v ↦ residualKernel.profStage1 v 580) 580)

/-- The check of the node `580`. -/
theorem nodeLit580_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 580)
      (fun v ↦ residualKernel.profStage1 v 580) 580 nodeLit580 = true := by
  decide +kernel

/-- The packed pairings at the node `581`. -/
def nodeLit581 : ℕ := precomputed% 26775 0x202c34bf33cb62ed
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 581)
    (fun v ↦ residualKernel.profStage1 v 581) 581)

/-- The check of the node `581`. -/
theorem nodeLit581_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 581)
      (fun v ↦ residualKernel.profStage1 v 581) 581 nodeLit581 = true := by
  decide +kernel

/-- The packed pairings at the node `582`. -/
def nodeLit582 : ℕ := precomputed% 26775 0x165d9ddb8d1fd88b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 582)
    (fun v ↦ residualKernel.profStage1 v 582) 582)

/-- The check of the node `582`. -/
theorem nodeLit582_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 582)
      (fun v ↦ residualKernel.profStage1 v 582) 582 nodeLit582 = true := by
  decide +kernel

/-- The packed pairings at the node `583`. -/
def nodeLit583 : ℕ := precomputed% 26775 0x2e3e2415f6f382c1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 583)
    (fun v ↦ residualKernel.profStage1 v 583) 583)

/-- The check of the node `583`. -/
theorem nodeLit583_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 583)
      (fun v ↦ residualKernel.profStage1 v 583) 583 nodeLit583 = true := by
  decide +kernel

/-- The packed pairings at the node `584`. -/
def nodeLit584 : ℕ := precomputed% 26775 0x2e07539e9d940fd1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 584)
    (fun v ↦ residualKernel.profStage1 v 584) 584)

/-- The check of the node `584`. -/
theorem nodeLit584_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 584)
      (fun v ↦ residualKernel.profStage1 v 584) 584 nodeLit584 = true := by
  decide +kernel

/-- The packed pairings at the node `585`. -/
def nodeLit585 : ℕ := precomputed% 26775 0xd3ffec63581ff7fd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 585)
    (fun v ↦ residualKernel.profStage1 v 585) 585)

/-- The check of the node `585`. -/
theorem nodeLit585_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 585)
      (fun v ↦ residualKernel.profStage1 v 585) 585 nodeLit585 = true := by
  decide +kernel

/-- The packed pairings at the node `586`. -/
def nodeLit586 : ℕ := precomputed% 26775 0x92ad3c88ca0775d8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 586)
    (fun v ↦ residualKernel.profStage1 v 586) 586)

/-- The check of the node `586`. -/
theorem nodeLit586_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 586)
      (fun v ↦ residualKernel.profStage1 v 586) 586 nodeLit586 = true := by
  decide +kernel

/-- The packed pairings at the node `587`. -/
def nodeLit587 : ℕ := precomputed% 26775 0x7ead96e1138ed113
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 587)
    (fun v ↦ residualKernel.profStage1 v 587) 587)

/-- The check of the node `587`. -/
theorem nodeLit587_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 587)
      (fun v ↦ residualKernel.profStage1 v 587) 587 nodeLit587 = true := by
  decide +kernel

/-- The packed pairings at the node `588`. -/
def nodeLit588 : ℕ := precomputed% 26775 0xde08585dcc2c36e8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 588)
    (fun v ↦ residualKernel.profStage1 v 588) 588)

/-- The check of the node `588`. -/
theorem nodeLit588_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 588)
      (fun v ↦ residualKernel.profStage1 v 588) 588 nodeLit588 = true := by
  decide +kernel

/-- The packed pairings at the node `589`. -/
def nodeLit589 : ℕ := precomputed% 26775 0x04d06c8733148a17
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 589)
    (fun v ↦ residualKernel.profStage1 v 589) 589)

/-- The check of the node `589`. -/
theorem nodeLit589_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 589)
      (fun v ↦ residualKernel.profStage1 v 589) 589 nodeLit589 = true := by
  decide +kernel

/-- The packed pairings at the node `590`. -/
def nodeLit590 : ℕ := precomputed% 26775 0x19b7149536649729
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 590)
    (fun v ↦ residualKernel.profStage1 v 590) 590)

/-- The check of the node `590`. -/
theorem nodeLit590_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 590)
      (fun v ↦ residualKernel.profStage1 v 590) 590 nodeLit590 = true := by
  decide +kernel

/-- The packed pairings at the node `591`. -/
def nodeLit591 : ℕ := precomputed% 26775 0xdfea976261a53e70
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 591)
    (fun v ↦ residualKernel.profStage1 v 591) 591)

/-- The check of the node `591`. -/
theorem nodeLit591_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 591)
      (fun v ↦ residualKernel.profStage1 v 591) 591 nodeLit591 = true := by
  decide +kernel

/-- The packed pairings at the node `592`. -/
def nodeLit592 : ℕ := precomputed% 26775 0x9144b9fe5a6964ce
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 592)
    (fun v ↦ residualKernel.profStage1 v 592) 592)

/-- The check of the node `592`. -/
theorem nodeLit592_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 592)
      (fun v ↦ residualKernel.profStage1 v 592) 592 nodeLit592 = true := by
  decide +kernel

/-- The packed pairings at the node `593`. -/
def nodeLit593 : ℕ := precomputed% 26775 0x2bea8497d23f7d01
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 593)
    (fun v ↦ residualKernel.profStage1 v 593) 593)

/-- The check of the node `593`. -/
theorem nodeLit593_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 593)
      (fun v ↦ residualKernel.profStage1 v 593) 593 nodeLit593 = true := by
  decide +kernel

/-- The packed pairings at the node `594`. -/
def nodeLit594 : ℕ := precomputed% 26775 0xdf81277431db176d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 594)
    (fun v ↦ residualKernel.profStage1 v 594) 594)

/-- The check of the node `594`. -/
theorem nodeLit594_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 594)
      (fun v ↦ residualKernel.profStage1 v 594) 594 nodeLit594 = true := by
  decide +kernel

/-- The packed pairings at the node `595`. -/
def nodeLit595 : ℕ := precomputed% 26775 0x2fadb25f4c7557ea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 595)
    (fun v ↦ residualKernel.profStage1 v 595) 595)

/-- The check of the node `595`. -/
theorem nodeLit595_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 595)
      (fun v ↦ residualKernel.profStage1 v 595) 595 nodeLit595 = true := by
  decide +kernel

/-- The packed pairings at the node `596`. -/
def nodeLit596 : ℕ := precomputed% 26775 0xdec24871408eeb6a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 596)
    (fun v ↦ residualKernel.profStage1 v 596) 596)

/-- The check of the node `596`. -/
theorem nodeLit596_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 596)
      (fun v ↦ residualKernel.profStage1 v 596) 596 nodeLit596 = true := by
  decide +kernel

/-- The packed pairings at the node `597`. -/
def nodeLit597 : ℕ := precomputed% 26775 0x0e1aca3a57972a2f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 597)
    (fun v ↦ residualKernel.profStage1 v 597) 597)

/-- The check of the node `597`. -/
theorem nodeLit597_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 597)
      (fun v ↦ residualKernel.profStage1 v 597) 597 nodeLit597 = true := by
  decide +kernel

/-- The packed pairings at the node `598`. -/
def nodeLit598 : ℕ := precomputed% 26775 0x25e3cc6bb2db5811
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 598)
    (fun v ↦ residualKernel.profStage1 v 598) 598)

/-- The check of the node `598`. -/
theorem nodeLit598_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 598)
      (fun v ↦ residualKernel.profStage1 v 598) 598 nodeLit598 = true := by
  decide +kernel

/-- The packed pairings at the node `599`. -/
def nodeLit599 : ℕ := precomputed% 26775 0x0ed24c639fdab0c5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 599)
    (fun v ↦ residualKernel.profStage1 v 599) 599)

/-- The check of the node `599`. -/
theorem nodeLit599_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 599)
      (fun v ↦ residualKernel.profStage1 v 599) 599 nodeLit599 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
