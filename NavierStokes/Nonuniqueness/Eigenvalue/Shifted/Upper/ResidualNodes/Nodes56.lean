/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The residual pairings of the upper family at the nodes 840 to 854

For every node `j` of this range, `nodeLit840` to `nodeLit854` store the packed pairings of the 25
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

/-- The packed pairings at the node `840`. -/
def nodeLit840 : ℕ := precomputed% 26775 0x1cdeed9dc149a551
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 840)
    (fun v ↦ residualKernel.profStage1 v 840) 840)

/-- The check of the node `840`. -/
theorem nodeLit840_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 840)
      (fun v ↦ residualKernel.profStage1 v 840) 840 nodeLit840 = true := by
  decide +kernel

/-- The packed pairings at the node `841`. -/
def nodeLit841 : ℕ := precomputed% 26775 0x84b7ad631f497c18
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 841)
    (fun v ↦ residualKernel.profStage1 v 841) 841)

/-- The check of the node `841`. -/
theorem nodeLit841_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 841)
      (fun v ↦ residualKernel.profStage1 v 841) 841 nodeLit841 = true := by
  decide +kernel

/-- The packed pairings at the node `842`. -/
def nodeLit842 : ℕ := precomputed% 26775 0x7f30029bd3b11ae3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 842)
    (fun v ↦ residualKernel.profStage1 v 842) 842)

/-- The check of the node `842`. -/
theorem nodeLit842_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 842)
      (fun v ↦ residualKernel.profStage1 v 842) 842 nodeLit842 = true := by
  decide +kernel

/-- The packed pairings at the node `843`. -/
def nodeLit843 : ℕ := precomputed% 26775 0xabec46c1bc51dfdd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 843)
    (fun v ↦ residualKernel.profStage1 v 843) 843)

/-- The check of the node `843`. -/
theorem nodeLit843_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 843)
      (fun v ↦ residualKernel.profStage1 v 843) 843 nodeLit843 = true := by
  decide +kernel

/-- The packed pairings at the node `844`. -/
def nodeLit844 : ℕ := precomputed% 26775 0xe7ab7b75a94405ca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 844)
    (fun v ↦ residualKernel.profStage1 v 844) 844)

/-- The check of the node `844`. -/
theorem nodeLit844_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 844)
      (fun v ↦ residualKernel.profStage1 v 844) 844 nodeLit844 = true := by
  decide +kernel

/-- The packed pairings at the node `845`. -/
def nodeLit845 : ℕ := precomputed% 26775 0x7d2ed5527128a425
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 845)
    (fun v ↦ residualKernel.profStage1 v 845) 845)

/-- The check of the node `845`. -/
theorem nodeLit845_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 845)
      (fun v ↦ residualKernel.profStage1 v 845) 845 nodeLit845 = true := by
  decide +kernel

/-- The packed pairings at the node `846`. -/
def nodeLit846 : ℕ := precomputed% 26775 0x0923ad5c886119e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 846)
    (fun v ↦ residualKernel.profStage1 v 846) 846)

/-- The check of the node `846`. -/
theorem nodeLit846_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 846)
      (fun v ↦ residualKernel.profStage1 v 846) 846 nodeLit846 = true := by
  decide +kernel

/-- The packed pairings at the node `847`. -/
def nodeLit847 : ℕ := precomputed% 26775 0x7385f3aefe045f61
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 847)
    (fun v ↦ residualKernel.profStage1 v 847) 847)

/-- The check of the node `847`. -/
theorem nodeLit847_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 847)
      (fun v ↦ residualKernel.profStage1 v 847) 847 nodeLit847 = true := by
  decide +kernel

/-- The packed pairings at the node `848`. -/
def nodeLit848 : ℕ := precomputed% 26775 0x5896a3fbaadb009f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 848)
    (fun v ↦ residualKernel.profStage1 v 848) 848)

/-- The check of the node `848`. -/
theorem nodeLit848_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 848)
      (fun v ↦ residualKernel.profStage1 v 848) 848 nodeLit848 = true := by
  decide +kernel

/-- The packed pairings at the node `849`. -/
def nodeLit849 : ℕ := precomputed% 26775 0x99e35d7c11d9e842
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 849)
    (fun v ↦ residualKernel.profStage1 v 849) 849)

/-- The check of the node `849`. -/
theorem nodeLit849_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 849)
      (fun v ↦ residualKernel.profStage1 v 849) 849 nodeLit849 = true := by
  decide +kernel

/-- The packed pairings at the node `850`. -/
def nodeLit850 : ℕ := precomputed% 26775 0xabb320ba25e2284a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 850)
    (fun v ↦ residualKernel.profStage1 v 850) 850)

/-- The check of the node `850`. -/
theorem nodeLit850_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 850)
      (fun v ↦ residualKernel.profStage1 v 850) 850 nodeLit850 = true := by
  decide +kernel

/-- The packed pairings at the node `851`. -/
def nodeLit851 : ℕ := precomputed% 26775 0x56ac40a9c27d386d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 851)
    (fun v ↦ residualKernel.profStage1 v 851) 851)

/-- The check of the node `851`. -/
theorem nodeLit851_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 851)
      (fun v ↦ residualKernel.profStage1 v 851) 851 nodeLit851 = true := by
  decide +kernel

/-- The packed pairings at the node `852`. -/
def nodeLit852 : ℕ := precomputed% 26775 0x0534b930bcd90116
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 852)
    (fun v ↦ residualKernel.profStage1 v 852) 852)

/-- The check of the node `852`. -/
theorem nodeLit852_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 852)
      (fun v ↦ residualKernel.profStage1 v 852) 852 nodeLit852 = true := by
  decide +kernel

/-- The packed pairings at the node `853`. -/
def nodeLit853 : ℕ := precomputed% 26775 0x7d254b3c912ade1a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 853)
    (fun v ↦ residualKernel.profStage1 v 853) 853)

/-- The check of the node `853`. -/
theorem nodeLit853_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 853)
      (fun v ↦ residualKernel.profStage1 v 853) 853 nodeLit853 = true := by
  decide +kernel

/-- The packed pairings at the node `854`. -/
def nodeLit854 : ℕ := precomputed% 26775 0xbfab885ba86d2e16
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 854)
    (fun v ↦ residualKernel.profStage1 v 854) 854)

/-- The check of the node `854`. -/
theorem nodeLit854_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 854)
      (fun v ↦ residualKernel.profStage1 v 854) 854 nodeLit854 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
