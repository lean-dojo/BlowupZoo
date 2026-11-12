/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The residual pairings of the lower family at the nodes 585 to 599

For every node `j` of this range, `nodeLit585` to `nodeLit599` store the packed pairings of the 25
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
