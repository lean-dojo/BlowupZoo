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
# The residual pairings of the lower family at the nodes 810 to 839

For every node `j` of this range, `nodeLit810` to `nodeLit839` store the packed pairings of the 25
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

/-- The packed pairings at the node `825`. -/
def nodeLit825 : ℕ := precomputed% 26775 0x59407ad0d0e75900
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 825)
    (fun v ↦ residualKernel.profStage1 v 825) 825)

/-- The check of the node `825`. -/
theorem nodeLit825_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 825)
      (fun v ↦ residualKernel.profStage1 v 825) 825 nodeLit825 = true := by
  decide +kernel

/-- The packed pairings at the node `826`. -/
def nodeLit826 : ℕ := precomputed% 26775 0x91f60a7335658bcb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 826)
    (fun v ↦ residualKernel.profStage1 v 826) 826)

/-- The check of the node `826`. -/
theorem nodeLit826_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 826)
      (fun v ↦ residualKernel.profStage1 v 826) 826 nodeLit826 = true := by
  decide +kernel

/-- The packed pairings at the node `827`. -/
def nodeLit827 : ℕ := precomputed% 26775 0x9f5b3c9e67033270
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 827)
    (fun v ↦ residualKernel.profStage1 v 827) 827)

/-- The check of the node `827`. -/
theorem nodeLit827_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 827)
      (fun v ↦ residualKernel.profStage1 v 827) 827 nodeLit827 = true := by
  decide +kernel

/-- The packed pairings at the node `828`. -/
def nodeLit828 : ℕ := precomputed% 26775 0x3c2bbabb727263a7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 828)
    (fun v ↦ residualKernel.profStage1 v 828) 828)

/-- The check of the node `828`. -/
theorem nodeLit828_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 828)
      (fun v ↦ residualKernel.profStage1 v 828) 828 nodeLit828 = true := by
  decide +kernel

/-- The packed pairings at the node `829`. -/
def nodeLit829 : ℕ := precomputed% 26775 0x15bb2db3fb79ab2a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 829)
    (fun v ↦ residualKernel.profStage1 v 829) 829)

/-- The check of the node `829`. -/
theorem nodeLit829_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 829)
      (fun v ↦ residualKernel.profStage1 v 829) 829 nodeLit829 = true := by
  decide +kernel

/-- The packed pairings at the node `830`. -/
def nodeLit830 : ℕ := precomputed% 26775 0xbaf129a01ec20bca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 830)
    (fun v ↦ residualKernel.profStage1 v 830) 830)

/-- The check of the node `830`. -/
theorem nodeLit830_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 830)
      (fun v ↦ residualKernel.profStage1 v 830) 830 nodeLit830 = true := by
  decide +kernel

/-- The packed pairings at the node `831`. -/
def nodeLit831 : ℕ := precomputed% 26775 0x7b668595bc20dcbd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 831)
    (fun v ↦ residualKernel.profStage1 v 831) 831)

/-- The check of the node `831`. -/
theorem nodeLit831_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 831)
      (fun v ↦ residualKernel.profStage1 v 831) 831 nodeLit831 = true := by
  decide +kernel

/-- The packed pairings at the node `832`. -/
def nodeLit832 : ℕ := precomputed% 26775 0xe04c48ef3486a841
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 832)
    (fun v ↦ residualKernel.profStage1 v 832) 832)

/-- The check of the node `832`. -/
theorem nodeLit832_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 832)
      (fun v ↦ residualKernel.profStage1 v 832) 832 nodeLit832 = true := by
  decide +kernel

/-- The packed pairings at the node `833`. -/
def nodeLit833 : ℕ := precomputed% 26775 0x05ecd0bacccc6b97
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 833)
    (fun v ↦ residualKernel.profStage1 v 833) 833)

/-- The check of the node `833`. -/
theorem nodeLit833_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 833)
      (fun v ↦ residualKernel.profStage1 v 833) 833 nodeLit833 = true := by
  decide +kernel

/-- The packed pairings at the node `834`. -/
def nodeLit834 : ℕ := precomputed% 26775 0xd88b8815f3469787
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 834)
    (fun v ↦ residualKernel.profStage1 v 834) 834)

/-- The check of the node `834`. -/
theorem nodeLit834_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 834)
      (fun v ↦ residualKernel.profStage1 v 834) 834 nodeLit834 = true := by
  decide +kernel

/-- The packed pairings at the node `835`. -/
def nodeLit835 : ℕ := precomputed% 26775 0x8e0dacba98e0e23e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 835)
    (fun v ↦ residualKernel.profStage1 v 835) 835)

/-- The check of the node `835`. -/
theorem nodeLit835_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 835)
      (fun v ↦ residualKernel.profStage1 v 835) 835 nodeLit835 = true := by
  decide +kernel

/-- The packed pairings at the node `836`. -/
def nodeLit836 : ℕ := precomputed% 26775 0xccc05bced56b0bb4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 836)
    (fun v ↦ residualKernel.profStage1 v 836) 836)

/-- The check of the node `836`. -/
theorem nodeLit836_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 836)
      (fun v ↦ residualKernel.profStage1 v 836) 836 nodeLit836 = true := by
  decide +kernel

/-- The packed pairings at the node `837`. -/
def nodeLit837 : ℕ := precomputed% 26775 0x188260f3ed714209
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 837)
    (fun v ↦ residualKernel.profStage1 v 837) 837)

/-- The check of the node `837`. -/
theorem nodeLit837_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 837)
      (fun v ↦ residualKernel.profStage1 v 837) 837 nodeLit837 = true := by
  decide +kernel

/-- The packed pairings at the node `838`. -/
def nodeLit838 : ℕ := precomputed% 26775 0x30553792f22a8a77
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 838)
    (fun v ↦ residualKernel.profStage1 v 838) 838)

/-- The check of the node `838`. -/
theorem nodeLit838_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 838)
      (fun v ↦ residualKernel.profStage1 v 838) 838 nodeLit838 = true := by
  decide +kernel

/-- The packed pairings at the node `839`. -/
def nodeLit839 : ℕ := precomputed% 26775 0x3e7207f5477f803b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 839)
    (fun v ↦ residualKernel.profStage1 v 839) 839)

/-- The check of the node `839`. -/
theorem nodeLit839_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 839)
      (fun v ↦ residualKernel.profStage1 v 839) 839 nodeLit839 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
