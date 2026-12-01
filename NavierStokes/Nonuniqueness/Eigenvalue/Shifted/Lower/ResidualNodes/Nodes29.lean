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
# The residual pairings of the lower family at the nodes 870 to 899

For every node `j` of this range, `nodeLit870` to `nodeLit899` store the packed pairings of the 25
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

/-- The packed pairings at the node `870`. -/
def nodeLit870 : ℕ := precomputed% 26775 0x57112eda27f2180b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 870)
    (fun v ↦ residualKernel.profStage1 v 870) 870)

/-- The check of the node `870`. -/
theorem nodeLit870_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 870)
      (fun v ↦ residualKernel.profStage1 v 870) 870 nodeLit870 = true := by
  decide +kernel

/-- The packed pairings at the node `871`. -/
def nodeLit871 : ℕ := precomputed% 26775 0x7e8596d7df44397e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 871)
    (fun v ↦ residualKernel.profStage1 v 871) 871)

/-- The check of the node `871`. -/
theorem nodeLit871_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 871)
      (fun v ↦ residualKernel.profStage1 v 871) 871 nodeLit871 = true := by
  decide +kernel

/-- The packed pairings at the node `872`. -/
def nodeLit872 : ℕ := precomputed% 26775 0xc2573582814f0a8b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 872)
    (fun v ↦ residualKernel.profStage1 v 872) 872)

/-- The check of the node `872`. -/
theorem nodeLit872_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 872)
      (fun v ↦ residualKernel.profStage1 v 872) 872 nodeLit872 = true := by
  decide +kernel

/-- The packed pairings at the node `873`. -/
def nodeLit873 : ℕ := precomputed% 26775 0x73fa97b1012c836c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 873)
    (fun v ↦ residualKernel.profStage1 v 873) 873)

/-- The check of the node `873`. -/
theorem nodeLit873_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 873)
      (fun v ↦ residualKernel.profStage1 v 873) 873 nodeLit873 = true := by
  decide +kernel

/-- The packed pairings at the node `874`. -/
def nodeLit874 : ℕ := precomputed% 26775 0xe99ad11eb544e200
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 874)
    (fun v ↦ residualKernel.profStage1 v 874) 874)

/-- The check of the node `874`. -/
theorem nodeLit874_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 874)
      (fun v ↦ residualKernel.profStage1 v 874) 874 nodeLit874 = true := by
  decide +kernel

/-- The packed pairings at the node `875`. -/
def nodeLit875 : ℕ := precomputed% 26775 0x8d7c137da7364343
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 875)
    (fun v ↦ residualKernel.profStage1 v 875) 875)

/-- The check of the node `875`. -/
theorem nodeLit875_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 875)
      (fun v ↦ residualKernel.profStage1 v 875) 875 nodeLit875 = true := by
  decide +kernel

/-- The packed pairings at the node `876`. -/
def nodeLit876 : ℕ := precomputed% 26775 0x2b96b06f36d7b71a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 876)
    (fun v ↦ residualKernel.profStage1 v 876) 876)

/-- The check of the node `876`. -/
theorem nodeLit876_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 876)
      (fun v ↦ residualKernel.profStage1 v 876) 876 nodeLit876 = true := by
  decide +kernel

/-- The packed pairings at the node `877`. -/
def nodeLit877 : ℕ := precomputed% 26775 0x1515a87d4951bddb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 877)
    (fun v ↦ residualKernel.profStage1 v 877) 877)

/-- The check of the node `877`. -/
theorem nodeLit877_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 877)
      (fun v ↦ residualKernel.profStage1 v 877) 877 nodeLit877 = true := by
  decide +kernel

/-- The packed pairings at the node `878`. -/
def nodeLit878 : ℕ := precomputed% 26775 0xeff9c3328c6e8a41
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 878)
    (fun v ↦ residualKernel.profStage1 v 878) 878)

/-- The check of the node `878`. -/
theorem nodeLit878_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 878)
      (fun v ↦ residualKernel.profStage1 v 878) 878 nodeLit878 = true := by
  decide +kernel

/-- The packed pairings at the node `879`. -/
def nodeLit879 : ℕ := precomputed% 26775 0x21a6b604f65ecc35
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 879)
    (fun v ↦ residualKernel.profStage1 v 879) 879)

/-- The check of the node `879`. -/
theorem nodeLit879_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 879)
      (fun v ↦ residualKernel.profStage1 v 879) 879 nodeLit879 = true := by
  decide +kernel

/-- The packed pairings at the node `880`. -/
def nodeLit880 : ℕ := precomputed% 26775 0x48509e0020e6ef04
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 880)
    (fun v ↦ residualKernel.profStage1 v 880) 880)

/-- The check of the node `880`. -/
theorem nodeLit880_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 880)
      (fun v ↦ residualKernel.profStage1 v 880) 880 nodeLit880 = true := by
  decide +kernel

/-- The packed pairings at the node `881`. -/
def nodeLit881 : ℕ := precomputed% 26775 0x1a8f69eb8bd3a45c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 881)
    (fun v ↦ residualKernel.profStage1 v 881) 881)

/-- The check of the node `881`. -/
theorem nodeLit881_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 881)
      (fun v ↦ residualKernel.profStage1 v 881) 881 nodeLit881 = true := by
  decide +kernel

/-- The packed pairings at the node `882`. -/
def nodeLit882 : ℕ := precomputed% 26775 0x1acdc34edd102eb7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 882)
    (fun v ↦ residualKernel.profStage1 v 882) 882)

/-- The check of the node `882`. -/
theorem nodeLit882_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 882)
      (fun v ↦ residualKernel.profStage1 v 882) 882 nodeLit882 = true := by
  decide +kernel

/-- The packed pairings at the node `883`. -/
def nodeLit883 : ℕ := precomputed% 26775 0x1f8a6bc3307eeb97
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 883)
    (fun v ↦ residualKernel.profStage1 v 883) 883)

/-- The check of the node `883`. -/
theorem nodeLit883_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 883)
      (fun v ↦ residualKernel.profStage1 v 883) 883 nodeLit883 = true := by
  decide +kernel

/-- The packed pairings at the node `884`. -/
def nodeLit884 : ℕ := precomputed% 26775 0xb430259013bd9c77
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 884)
    (fun v ↦ residualKernel.profStage1 v 884) 884)

/-- The check of the node `884`. -/
theorem nodeLit884_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 884)
      (fun v ↦ residualKernel.profStage1 v 884) 884 nodeLit884 = true := by
  decide +kernel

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
