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
# The residual pairings of the lower family at the nodes 885 to 899

For every node `j` of this range, `nodeLit885` to `nodeLit899` store the packed pairings of the 25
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

/-- The packed pairings at the node `885`. -/
def nodeLit885 : ℕ := precomputed% 26775 0x1f45eb4b6697964c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 885)
    (fun v ↦ residualKernel.profStage1 v 885) 885)

/-- The check of the node `885`. -/
theorem nodeLit885_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 885)
      (fun v ↦ residualKernel.profStage1 v 885) 885 nodeLit885 = true := by
  decide +kernel

/-- The packed pairings at the node `886`. -/
def nodeLit886 : ℕ := precomputed% 26775 0x9dc064cf1997616b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 886)
    (fun v ↦ residualKernel.profStage1 v 886) 886)

/-- The check of the node `886`. -/
theorem nodeLit886_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 886)
      (fun v ↦ residualKernel.profStage1 v 886) 886 nodeLit886 = true := by
  decide +kernel

/-- The packed pairings at the node `887`. -/
def nodeLit887 : ℕ := precomputed% 26775 0x75ca9445fabdc64c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 887)
    (fun v ↦ residualKernel.profStage1 v 887) 887)

/-- The check of the node `887`. -/
theorem nodeLit887_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 887)
      (fun v ↦ residualKernel.profStage1 v 887) 887 nodeLit887 = true := by
  decide +kernel

/-- The packed pairings at the node `888`. -/
def nodeLit888 : ℕ := precomputed% 26775 0x53ccb40e9ed58859
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 888)
    (fun v ↦ residualKernel.profStage1 v 888) 888)

/-- The check of the node `888`. -/
theorem nodeLit888_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 888)
      (fun v ↦ residualKernel.profStage1 v 888) 888 nodeLit888 = true := by
  decide +kernel

/-- The packed pairings at the node `889`. -/
def nodeLit889 : ℕ := precomputed% 26775 0x92c8e35605fc546a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 889)
    (fun v ↦ residualKernel.profStage1 v 889) 889)

/-- The check of the node `889`. -/
theorem nodeLit889_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 889)
      (fun v ↦ residualKernel.profStage1 v 889) 889 nodeLit889 = true := by
  decide +kernel

/-- The packed pairings at the node `890`. -/
def nodeLit890 : ℕ := precomputed% 26775 0x1aec61d9b13ff9f4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 890)
    (fun v ↦ residualKernel.profStage1 v 890) 890)

/-- The check of the node `890`. -/
theorem nodeLit890_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 890)
      (fun v ↦ residualKernel.profStage1 v 890) 890 nodeLit890 = true := by
  decide +kernel

/-- The packed pairings at the node `891`. -/
def nodeLit891 : ℕ := precomputed% 26775 0x225312355b94d838
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 891)
    (fun v ↦ residualKernel.profStage1 v 891) 891)

/-- The check of the node `891`. -/
theorem nodeLit891_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 891)
      (fun v ↦ residualKernel.profStage1 v 891) 891 nodeLit891 = true := by
  decide +kernel

/-- The packed pairings at the node `892`. -/
def nodeLit892 : ℕ := precomputed% 26775 0x31376b67e1301637
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 892)
    (fun v ↦ residualKernel.profStage1 v 892) 892)

/-- The check of the node `892`. -/
theorem nodeLit892_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 892)
      (fun v ↦ residualKernel.profStage1 v 892) 892 nodeLit892 = true := by
  decide +kernel

/-- The packed pairings at the node `893`. -/
def nodeLit893 : ℕ := precomputed% 26775 0xccdb1dc9497f9663
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 893)
    (fun v ↦ residualKernel.profStage1 v 893) 893)

/-- The check of the node `893`. -/
theorem nodeLit893_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 893)
      (fun v ↦ residualKernel.profStage1 v 893) 893 nodeLit893 = true := by
  decide +kernel

/-- The packed pairings at the node `894`. -/
def nodeLit894 : ℕ := precomputed% 26775 0x1cba39246108f6fa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 894)
    (fun v ↦ residualKernel.profStage1 v 894) 894)

/-- The check of the node `894`. -/
theorem nodeLit894_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 894)
      (fun v ↦ residualKernel.profStage1 v 894) 894 nodeLit894 = true := by
  decide +kernel

/-- The packed pairings at the node `895`. -/
def nodeLit895 : ℕ := precomputed% 26775 0xd8fa6358cec8e1c7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 895)
    (fun v ↦ residualKernel.profStage1 v 895) 895)

/-- The check of the node `895`. -/
theorem nodeLit895_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 895)
      (fun v ↦ residualKernel.profStage1 v 895) 895 nodeLit895 = true := by
  decide +kernel

/-- The packed pairings at the node `896`. -/
def nodeLit896 : ℕ := precomputed% 26775 0xa0e5c46e423130f1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 896)
    (fun v ↦ residualKernel.profStage1 v 896) 896)

/-- The check of the node `896`. -/
theorem nodeLit896_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 896)
      (fun v ↦ residualKernel.profStage1 v 896) 896 nodeLit896 = true := by
  decide +kernel

/-- The packed pairings at the node `897`. -/
def nodeLit897 : ℕ := precomputed% 26775 0xb925b1c748c230ca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 897)
    (fun v ↦ residualKernel.profStage1 v 897) 897)

/-- The check of the node `897`. -/
theorem nodeLit897_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 897)
      (fun v ↦ residualKernel.profStage1 v 897) 897 nodeLit897 = true := by
  decide +kernel

/-- The packed pairings at the node `898`. -/
def nodeLit898 : ℕ := precomputed% 26775 0x7436d5e92089f00d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 898)
    (fun v ↦ residualKernel.profStage1 v 898) 898)

/-- The check of the node `898`. -/
theorem nodeLit898_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 898)
      (fun v ↦ residualKernel.profStage1 v 898) 898 nodeLit898 = true := by
  decide +kernel

/-- The packed pairings at the node `899`. -/
def nodeLit899 : ℕ := precomputed% 26775 0x3fa15f4ddd3bb502
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 899)
    (fun v ↦ residualKernel.profStage1 v 899) 899)

/-- The check of the node `899`. -/
theorem nodeLit899_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 899)
      (fun v ↦ residualKernel.profStage1 v 899) 899 nodeLit899 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
