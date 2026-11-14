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
# The residual pairings of the lower family at the nodes 810 to 824

For every node `j` of this range, `nodeLit810` to `nodeLit824` store the packed pairings of the 25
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

/-- The packed pairings at the node `810`. -/
def nodeLit810 : ℕ := precomputed% 26775 0xee6e46121a6818c7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 810)
    (fun v ↦ residualKernel.profStage1 v 810) 810)

/-- The check of the node `810`. -/
theorem nodeLit810_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 810)
      (fun v ↦ residualKernel.profStage1 v 810) 810 nodeLit810 = true := by
  decide +kernel

/-- The packed pairings at the node `811`. -/
def nodeLit811 : ℕ := precomputed% 26775 0x159d1b4c14d84568
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 811)
    (fun v ↦ residualKernel.profStage1 v 811) 811)

/-- The check of the node `811`. -/
theorem nodeLit811_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 811)
      (fun v ↦ residualKernel.profStage1 v 811) 811 nodeLit811 = true := by
  decide +kernel

/-- The packed pairings at the node `812`. -/
def nodeLit812 : ℕ := precomputed% 26775 0x313ef755d0433a16
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 812)
    (fun v ↦ residualKernel.profStage1 v 812) 812)

/-- The check of the node `812`. -/
theorem nodeLit812_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 812)
      (fun v ↦ residualKernel.profStage1 v 812) 812 nodeLit812 = true := by
  decide +kernel

/-- The packed pairings at the node `813`. -/
def nodeLit813 : ℕ := precomputed% 26775 0x3fb6a2384033137b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 813)
    (fun v ↦ residualKernel.profStage1 v 813) 813)

/-- The check of the node `813`. -/
theorem nodeLit813_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 813)
      (fun v ↦ residualKernel.profStage1 v 813) 813 nodeLit813 = true := by
  decide +kernel

/-- The packed pairings at the node `814`. -/
def nodeLit814 : ℕ := precomputed% 26775 0x6c0b91c9a3edfcbc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 814)
    (fun v ↦ residualKernel.profStage1 v 814) 814)

/-- The check of the node `814`. -/
theorem nodeLit814_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 814)
      (fun v ↦ residualKernel.profStage1 v 814) 814 nodeLit814 = true := by
  decide +kernel

/-- The packed pairings at the node `815`. -/
def nodeLit815 : ℕ := precomputed% 26775 0x40325f2fa9a2da25
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 815)
    (fun v ↦ residualKernel.profStage1 v 815) 815)

/-- The check of the node `815`. -/
theorem nodeLit815_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 815)
      (fun v ↦ residualKernel.profStage1 v 815) 815 nodeLit815 = true := by
  decide +kernel

/-- The packed pairings at the node `816`. -/
def nodeLit816 : ℕ := precomputed% 26775 0x1ba8257a0b1d1bf3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 816)
    (fun v ↦ residualKernel.profStage1 v 816) 816)

/-- The check of the node `816`. -/
theorem nodeLit816_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 816)
      (fun v ↦ residualKernel.profStage1 v 816) 816 nodeLit816 = true := by
  decide +kernel

/-- The packed pairings at the node `817`. -/
def nodeLit817 : ℕ := precomputed% 26775 0x28adf736c89cad77
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 817)
    (fun v ↦ residualKernel.profStage1 v 817) 817)

/-- The check of the node `817`. -/
theorem nodeLit817_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 817)
      (fun v ↦ residualKernel.profStage1 v 817) 817 nodeLit817 = true := by
  decide +kernel

/-- The packed pairings at the node `818`. -/
def nodeLit818 : ℕ := precomputed% 26775 0xbf3ede2eb03b7112
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 818)
    (fun v ↦ residualKernel.profStage1 v 818) 818)

/-- The check of the node `818`. -/
theorem nodeLit818_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 818)
      (fun v ↦ residualKernel.profStage1 v 818) 818 nodeLit818 = true := by
  decide +kernel

/-- The packed pairings at the node `819`. -/
def nodeLit819 : ℕ := precomputed% 26775 0xde6fd0bc613b41b5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 819)
    (fun v ↦ residualKernel.profStage1 v 819) 819)

/-- The check of the node `819`. -/
theorem nodeLit819_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 819)
      (fun v ↦ residualKernel.profStage1 v 819) 819 nodeLit819 = true := by
  decide +kernel

/-- The packed pairings at the node `820`. -/
def nodeLit820 : ℕ := precomputed% 26775 0x90c5b899a8fbfe6a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 820)
    (fun v ↦ residualKernel.profStage1 v 820) 820)

/-- The check of the node `820`. -/
theorem nodeLit820_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 820)
      (fun v ↦ residualKernel.profStage1 v 820) 820 nodeLit820 = true := by
  decide +kernel

/-- The packed pairings at the node `821`. -/
def nodeLit821 : ℕ := precomputed% 26775 0x9f996a9d14489646
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 821)
    (fun v ↦ residualKernel.profStage1 v 821) 821)

/-- The check of the node `821`. -/
theorem nodeLit821_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 821)
      (fun v ↦ residualKernel.profStage1 v 821) 821 nodeLit821 = true := by
  decide +kernel

/-- The packed pairings at the node `822`. -/
def nodeLit822 : ℕ := precomputed% 26775 0xcac6b1647c898cd7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 822)
    (fun v ↦ residualKernel.profStage1 v 822) 822)

/-- The check of the node `822`. -/
theorem nodeLit822_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 822)
      (fun v ↦ residualKernel.profStage1 v 822) 822 nodeLit822 = true := by
  decide +kernel

/-- The packed pairings at the node `823`. -/
def nodeLit823 : ℕ := precomputed% 26775 0x6572b636232f4d59
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 823)
    (fun v ↦ residualKernel.profStage1 v 823) 823)

/-- The check of the node `823`. -/
theorem nodeLit823_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 823)
      (fun v ↦ residualKernel.profStage1 v 823) 823 nodeLit823 = true := by
  decide +kernel

/-- The packed pairings at the node `824`. -/
def nodeLit824 : ℕ := precomputed% 26775 0x0bc9a52ef02e93b2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 824)
    (fun v ↦ residualKernel.profStage1 v 824) 824)

/-- The check of the node `824`. -/
theorem nodeLit824_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 824)
      (fun v ↦ residualKernel.profStage1 v 824) 824 nodeLit824 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
