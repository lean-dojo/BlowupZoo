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
# The residual pairings of the lower family at the nodes 780 to 809

For every node `j` of this range, `nodeLit780` to `nodeLit809` store the packed pairings of the 25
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

/-- The packed pairings at the node `780`. -/
def nodeLit780 : ℕ := precomputed% 26775 0xf41dc236408cab62
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 780)
    (fun v ↦ residualKernel.profStage1 v 780) 780)

/-- The check of the node `780`. -/
theorem nodeLit780_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 780)
      (fun v ↦ residualKernel.profStage1 v 780) 780 nodeLit780 = true := by
  decide +kernel

/-- The packed pairings at the node `781`. -/
def nodeLit781 : ℕ := precomputed% 26775 0x90126e761c56df5a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 781)
    (fun v ↦ residualKernel.profStage1 v 781) 781)

/-- The check of the node `781`. -/
theorem nodeLit781_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 781)
      (fun v ↦ residualKernel.profStage1 v 781) 781 nodeLit781 = true := by
  decide +kernel

/-- The packed pairings at the node `782`. -/
def nodeLit782 : ℕ := precomputed% 26775 0x97684957f8e239a3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 782)
    (fun v ↦ residualKernel.profStage1 v 782) 782)

/-- The check of the node `782`. -/
theorem nodeLit782_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 782)
      (fun v ↦ residualKernel.profStage1 v 782) 782 nodeLit782 = true := by
  decide +kernel

/-- The packed pairings at the node `783`. -/
def nodeLit783 : ℕ := precomputed% 26775 0xde5dcde0ca4f3f3a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 783)
    (fun v ↦ residualKernel.profStage1 v 783) 783)

/-- The check of the node `783`. -/
theorem nodeLit783_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 783)
      (fun v ↦ residualKernel.profStage1 v 783) 783 nodeLit783 = true := by
  decide +kernel

/-- The packed pairings at the node `784`. -/
def nodeLit784 : ℕ := precomputed% 26775 0x1a61ca27149e76b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 784)
    (fun v ↦ residualKernel.profStage1 v 784) 784)

/-- The check of the node `784`. -/
theorem nodeLit784_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 784)
      (fun v ↦ residualKernel.profStage1 v 784) 784 nodeLit784 = true := by
  decide +kernel

/-- The packed pairings at the node `785`. -/
def nodeLit785 : ℕ := precomputed% 26775 0xec0df10053f3eeec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 785)
    (fun v ↦ residualKernel.profStage1 v 785) 785)

/-- The check of the node `785`. -/
theorem nodeLit785_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 785)
      (fun v ↦ residualKernel.profStage1 v 785) 785 nodeLit785 = true := by
  decide +kernel

/-- The packed pairings at the node `786`. -/
def nodeLit786 : ℕ := precomputed% 26775 0x13e79ca0fd026146
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 786)
    (fun v ↦ residualKernel.profStage1 v 786) 786)

/-- The check of the node `786`. -/
theorem nodeLit786_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 786)
      (fun v ↦ residualKernel.profStage1 v 786) 786 nodeLit786 = true := by
  decide +kernel

/-- The packed pairings at the node `787`. -/
def nodeLit787 : ℕ := precomputed% 26775 0x54bb9f832845b110
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 787)
    (fun v ↦ residualKernel.profStage1 v 787) 787)

/-- The check of the node `787`. -/
theorem nodeLit787_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 787)
      (fun v ↦ residualKernel.profStage1 v 787) 787 nodeLit787 = true := by
  decide +kernel

/-- The packed pairings at the node `788`. -/
def nodeLit788 : ℕ := precomputed% 26775 0xae170f1e1a29aca2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 788)
    (fun v ↦ residualKernel.profStage1 v 788) 788)

/-- The check of the node `788`. -/
theorem nodeLit788_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 788)
      (fun v ↦ residualKernel.profStage1 v 788) 788 nodeLit788 = true := by
  decide +kernel

/-- The packed pairings at the node `789`. -/
def nodeLit789 : ℕ := precomputed% 26775 0x6b2fc16882dd564d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 789)
    (fun v ↦ residualKernel.profStage1 v 789) 789)

/-- The check of the node `789`. -/
theorem nodeLit789_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 789)
      (fun v ↦ residualKernel.profStage1 v 789) 789 nodeLit789 = true := by
  decide +kernel

/-- The packed pairings at the node `790`. -/
def nodeLit790 : ℕ := precomputed% 26775 0x2dfa312b643098c1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 790)
    (fun v ↦ residualKernel.profStage1 v 790) 790)

/-- The check of the node `790`. -/
theorem nodeLit790_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 790)
      (fun v ↦ residualKernel.profStage1 v 790) 790 nodeLit790 = true := by
  decide +kernel

/-- The packed pairings at the node `791`. -/
def nodeLit791 : ℕ := precomputed% 26775 0x97bc53f75a6aa809
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 791)
    (fun v ↦ residualKernel.profStage1 v 791) 791)

/-- The check of the node `791`. -/
theorem nodeLit791_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 791)
      (fun v ↦ residualKernel.profStage1 v 791) 791 nodeLit791 = true := by
  decide +kernel

/-- The packed pairings at the node `792`. -/
def nodeLit792 : ℕ := precomputed% 26775 0x8211c2484a61137a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 792)
    (fun v ↦ residualKernel.profStage1 v 792) 792)

/-- The check of the node `792`. -/
theorem nodeLit792_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 792)
      (fun v ↦ residualKernel.profStage1 v 792) 792 nodeLit792 = true := by
  decide +kernel

/-- The packed pairings at the node `793`. -/
def nodeLit793 : ℕ := precomputed% 26775 0x99eedb7f0478c0ae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 793)
    (fun v ↦ residualKernel.profStage1 v 793) 793)

/-- The check of the node `793`. -/
theorem nodeLit793_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 793)
      (fun v ↦ residualKernel.profStage1 v 793) 793 nodeLit793 = true := by
  decide +kernel

/-- The packed pairings at the node `794`. -/
def nodeLit794 : ℕ := precomputed% 26775 0x2fe99257f7e2a3fb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 794)
    (fun v ↦ residualKernel.profStage1 v 794) 794)

/-- The check of the node `794`. -/
theorem nodeLit794_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 794)
      (fun v ↦ residualKernel.profStage1 v 794) 794 nodeLit794 = true := by
  decide +kernel

/-- The packed pairings at the node `795`. -/
def nodeLit795 : ℕ := precomputed% 26775 0xf5d4a41953d2edac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 795)
    (fun v ↦ residualKernel.profStage1 v 795) 795)

/-- The check of the node `795`. -/
theorem nodeLit795_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 795)
      (fun v ↦ residualKernel.profStage1 v 795) 795 nodeLit795 = true := by
  decide +kernel

/-- The packed pairings at the node `796`. -/
def nodeLit796 : ℕ := precomputed% 26775 0xffd41a9f998d8824
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 796)
    (fun v ↦ residualKernel.profStage1 v 796) 796)

/-- The check of the node `796`. -/
theorem nodeLit796_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 796)
      (fun v ↦ residualKernel.profStage1 v 796) 796 nodeLit796 = true := by
  decide +kernel

/-- The packed pairings at the node `797`. -/
def nodeLit797 : ℕ := precomputed% 26775 0x6665fd810805c915
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 797)
    (fun v ↦ residualKernel.profStage1 v 797) 797)

/-- The check of the node `797`. -/
theorem nodeLit797_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 797)
      (fun v ↦ residualKernel.profStage1 v 797) 797 nodeLit797 = true := by
  decide +kernel

/-- The packed pairings at the node `798`. -/
def nodeLit798 : ℕ := precomputed% 26775 0x21ebf12aafb59ea4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 798)
    (fun v ↦ residualKernel.profStage1 v 798) 798)

/-- The check of the node `798`. -/
theorem nodeLit798_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 798)
      (fun v ↦ residualKernel.profStage1 v 798) 798 nodeLit798 = true := by
  decide +kernel

/-- The packed pairings at the node `799`. -/
def nodeLit799 : ℕ := precomputed% 26775 0xe124da940c6ef119
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 799)
    (fun v ↦ residualKernel.profStage1 v 799) 799)

/-- The check of the node `799`. -/
theorem nodeLit799_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 799)
      (fun v ↦ residualKernel.profStage1 v 799) 799 nodeLit799 = true := by
  decide +kernel

/-- The packed pairings at the node `800`. -/
def nodeLit800 : ℕ := precomputed% 26775 0xcf4b130df1c2aa14
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 800)
    (fun v ↦ residualKernel.profStage1 v 800) 800)

/-- The check of the node `800`. -/
theorem nodeLit800_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 800)
      (fun v ↦ residualKernel.profStage1 v 800) 800 nodeLit800 = true := by
  decide +kernel

/-- The packed pairings at the node `801`. -/
def nodeLit801 : ℕ := precomputed% 26775 0x75647c6cadbb394d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 801)
    (fun v ↦ residualKernel.profStage1 v 801) 801)

/-- The check of the node `801`. -/
theorem nodeLit801_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 801)
      (fun v ↦ residualKernel.profStage1 v 801) 801 nodeLit801 = true := by
  decide +kernel

/-- The packed pairings at the node `802`. -/
def nodeLit802 : ℕ := precomputed% 26775 0x7e0be93be2b11022
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 802)
    (fun v ↦ residualKernel.profStage1 v 802) 802)

/-- The check of the node `802`. -/
theorem nodeLit802_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 802)
      (fun v ↦ residualKernel.profStage1 v 802) 802 nodeLit802 = true := by
  decide +kernel

/-- The packed pairings at the node `803`. -/
def nodeLit803 : ℕ := precomputed% 26775 0x5942ad24376a00ea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 803)
    (fun v ↦ residualKernel.profStage1 v 803) 803)

/-- The check of the node `803`. -/
theorem nodeLit803_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 803)
      (fun v ↦ residualKernel.profStage1 v 803) 803 nodeLit803 = true := by
  decide +kernel

/-- The packed pairings at the node `804`. -/
def nodeLit804 : ℕ := precomputed% 26775 0x0d2b389c1c2534a3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 804)
    (fun v ↦ residualKernel.profStage1 v 804) 804)

/-- The check of the node `804`. -/
theorem nodeLit804_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 804)
      (fun v ↦ residualKernel.profStage1 v 804) 804 nodeLit804 = true := by
  decide +kernel

/-- The packed pairings at the node `805`. -/
def nodeLit805 : ℕ := precomputed% 26775 0xec30d75e73aff473
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 805)
    (fun v ↦ residualKernel.profStage1 v 805) 805)

/-- The check of the node `805`. -/
theorem nodeLit805_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 805)
      (fun v ↦ residualKernel.profStage1 v 805) 805 nodeLit805 = true := by
  decide +kernel

/-- The packed pairings at the node `806`. -/
def nodeLit806 : ℕ := precomputed% 26775 0x812a8bdbe7e5d5bd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 806)
    (fun v ↦ residualKernel.profStage1 v 806) 806)

/-- The check of the node `806`. -/
theorem nodeLit806_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 806)
      (fun v ↦ residualKernel.profStage1 v 806) 806 nodeLit806 = true := by
  decide +kernel

/-- The packed pairings at the node `807`. -/
def nodeLit807 : ℕ := precomputed% 26775 0x80dfd6010907e871
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 807)
    (fun v ↦ residualKernel.profStage1 v 807) 807)

/-- The check of the node `807`. -/
theorem nodeLit807_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 807)
      (fun v ↦ residualKernel.profStage1 v 807) 807 nodeLit807 = true := by
  decide +kernel

/-- The packed pairings at the node `808`. -/
def nodeLit808 : ℕ := precomputed% 26775 0x0276fc1eea726d89
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 808)
    (fun v ↦ residualKernel.profStage1 v 808) 808)

/-- The check of the node `808`. -/
theorem nodeLit808_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 808)
      (fun v ↦ residualKernel.profStage1 v 808) 808 nodeLit808 = true := by
  decide +kernel

/-- The packed pairings at the node `809`. -/
def nodeLit809 : ℕ := precomputed% 26775 0xb28833796b81b8e5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 809)
    (fun v ↦ residualKernel.profStage1 v 809) 809)

/-- The check of the node `809`. -/
theorem nodeLit809_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 809)
      (fun v ↦ residualKernel.profStage1 v 809) 809 nodeLit809 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
