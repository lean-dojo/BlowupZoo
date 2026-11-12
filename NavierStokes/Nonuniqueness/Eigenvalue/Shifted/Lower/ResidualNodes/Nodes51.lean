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
# The residual pairings of the lower family at the nodes 765 to 779

For every node `j` of this range, `nodeLit765` to `nodeLit779` store the packed pairings of the 25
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

/-- The packed pairings at the node `765`. -/
def nodeLit765 : ℕ := precomputed% 26775 0xb1901ded98bee68c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 765)
    (fun v ↦ residualKernel.profStage1 v 765) 765)

/-- The check of the node `765`. -/
theorem nodeLit765_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 765)
      (fun v ↦ residualKernel.profStage1 v 765) 765 nodeLit765 = true := by
  decide +kernel

/-- The packed pairings at the node `766`. -/
def nodeLit766 : ℕ := precomputed% 26775 0x71e3eccf0531903b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 766)
    (fun v ↦ residualKernel.profStage1 v 766) 766)

/-- The check of the node `766`. -/
theorem nodeLit766_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 766)
      (fun v ↦ residualKernel.profStage1 v 766) 766 nodeLit766 = true := by
  decide +kernel

/-- The packed pairings at the node `767`. -/
def nodeLit767 : ℕ := precomputed% 26775 0x36b436a50c7c817e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 767)
    (fun v ↦ residualKernel.profStage1 v 767) 767)

/-- The check of the node `767`. -/
theorem nodeLit767_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 767)
      (fun v ↦ residualKernel.profStage1 v 767) 767 nodeLit767 = true := by
  decide +kernel

/-- The packed pairings at the node `768`. -/
def nodeLit768 : ℕ := precomputed% 26775 0x19aedac0f49fbb88
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 768)
    (fun v ↦ residualKernel.profStage1 v 768) 768)

/-- The check of the node `768`. -/
theorem nodeLit768_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 768)
      (fun v ↦ residualKernel.profStage1 v 768) 768 nodeLit768 = true := by
  decide +kernel

/-- The packed pairings at the node `769`. -/
def nodeLit769 : ℕ := precomputed% 26775 0x6e9c7e182a68fc09
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 769)
    (fun v ↦ residualKernel.profStage1 v 769) 769)

/-- The check of the node `769`. -/
theorem nodeLit769_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 769)
      (fun v ↦ residualKernel.profStage1 v 769) 769 nodeLit769 = true := by
  decide +kernel

/-- The packed pairings at the node `770`. -/
def nodeLit770 : ℕ := precomputed% 26775 0xdba7355ca1184c56
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 770)
    (fun v ↦ residualKernel.profStage1 v 770) 770)

/-- The check of the node `770`. -/
theorem nodeLit770_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 770)
      (fun v ↦ residualKernel.profStage1 v 770) 770 nodeLit770 = true := by
  decide +kernel

/-- The packed pairings at the node `771`. -/
def nodeLit771 : ℕ := precomputed% 26775 0xb4b7d90468c04e77
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 771)
    (fun v ↦ residualKernel.profStage1 v 771) 771)

/-- The check of the node `771`. -/
theorem nodeLit771_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 771)
      (fun v ↦ residualKernel.profStage1 v 771) 771 nodeLit771 = true := by
  decide +kernel

/-- The packed pairings at the node `772`. -/
def nodeLit772 : ℕ := precomputed% 26775 0x61892883bdc42107
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 772)
    (fun v ↦ residualKernel.profStage1 v 772) 772)

/-- The check of the node `772`. -/
theorem nodeLit772_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 772)
      (fun v ↦ residualKernel.profStage1 v 772) 772 nodeLit772 = true := by
  decide +kernel

/-- The packed pairings at the node `773`. -/
def nodeLit773 : ℕ := precomputed% 26775 0x78d560cbd5167198
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 773)
    (fun v ↦ residualKernel.profStage1 v 773) 773)

/-- The check of the node `773`. -/
theorem nodeLit773_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 773)
      (fun v ↦ residualKernel.profStage1 v 773) 773 nodeLit773 = true := by
  decide +kernel

/-- The packed pairings at the node `774`. -/
def nodeLit774 : ℕ := precomputed% 26775 0xe8bfe252f70fd2f5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 774)
    (fun v ↦ residualKernel.profStage1 v 774) 774)

/-- The check of the node `774`. -/
theorem nodeLit774_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 774)
      (fun v ↦ residualKernel.profStage1 v 774) 774 nodeLit774 = true := by
  decide +kernel

/-- The packed pairings at the node `775`. -/
def nodeLit775 : ℕ := precomputed% 26775 0xde605282f045d808
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 775)
    (fun v ↦ residualKernel.profStage1 v 775) 775)

/-- The check of the node `775`. -/
theorem nodeLit775_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 775)
      (fun v ↦ residualKernel.profStage1 v 775) 775 nodeLit775 = true := by
  decide +kernel

/-- The packed pairings at the node `776`. -/
def nodeLit776 : ℕ := precomputed% 26775 0x880057fb890342da
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 776)
    (fun v ↦ residualKernel.profStage1 v 776) 776)

/-- The check of the node `776`. -/
theorem nodeLit776_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 776)
      (fun v ↦ residualKernel.profStage1 v 776) 776 nodeLit776 = true := by
  decide +kernel

/-- The packed pairings at the node `777`. -/
def nodeLit777 : ℕ := precomputed% 26775 0x7d8d18e45d72e851
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 777)
    (fun v ↦ residualKernel.profStage1 v 777) 777)

/-- The check of the node `777`. -/
theorem nodeLit777_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 777)
      (fun v ↦ residualKernel.profStage1 v 777) 777 nodeLit777 = true := by
  decide +kernel

/-- The packed pairings at the node `778`. -/
def nodeLit778 : ℕ := precomputed% 26775 0x35f72fc6cc4f943c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 778)
    (fun v ↦ residualKernel.profStage1 v 778) 778)

/-- The check of the node `778`. -/
theorem nodeLit778_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 778)
      (fun v ↦ residualKernel.profStage1 v 778) 778 nodeLit778 = true := by
  decide +kernel

/-- The packed pairings at the node `779`. -/
def nodeLit779 : ℕ := precomputed% 26775 0x86acc9b057fd28dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 779)
    (fun v ↦ residualKernel.profStage1 v 779) 779)

/-- The check of the node `779`. -/
theorem nodeLit779_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 779)
      (fun v ↦ residualKernel.profStage1 v 779) 779 nodeLit779 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
